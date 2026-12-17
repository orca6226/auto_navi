/**
 * app.js
 * アプリ全体の状態管理、画面①〜④制御、Leaflet描画、手書きキャンバス、既存手書き線の自動分断・差し替え修正、LocalStorage保存
 */
window.App = (() => {
  const DEFAULT_CENTER = [36.935, 137.502];
  const LAST_KEY = 'auto_navi_v3_last';
  const MEM_PREFIX = 'auto_navi_v3_mem_';

  let state = {
    start: {
      id: 'start',
      type: 'start',
      name: '現在地（GPS取得中...）',
      resolvedName: '',
      lat: 36.9355,
      lng: 137.5025,
      radius: 1000,
      connected: true,
      nearestMajorPoint: null
    },
    waypoints: [],
    dest: {
      id: 'dest',
      type: 'dest',
      name: '魚津・海の駅周辺',
      resolvedName: '魚津・海の駅周辺',
      lat: 36.8265,
      lng: 137.3982,
      radius: 1000,
      connected: true,
      nearestMajorPoint: null
    },
    handRoutes: [],
    autoRouteLatLngs: [],
    routeMeta: [],
    routeSteps: [],
    distanceKm: 0,
    durationMin: 0,
    engineLabel: '待機中',
    options: {
      useHighways: false
    }
  };

  let currentScreen = 1;
  let addWpOnMapClick = false;
  let navAddWpOnMapClick = false;

  let pickMapTarget = null; // 'start' | 'dest' | wpId | null
  let selectedCirclePointId = null;
  let trafficLayerOn = false;
  let trafficOverlayLayer = null;
  let activeMemorySlot = 1;
  let sliderDebounceTimer = null;
  let shouldFitBoundsNextRender = true;
  let isComputingRoute = false;
  let isResolvingScreen1 = false;

  // --- 手書きモード状態 ---
  let drawOriginScreen = 'screen2';
  let drawMode = null;
  let isDrawing = false;
  let rawPixelPoints = [];

  // --- Leaflet 初期化（手書き線を自動ルートより常に前面へ固定する専用ペイン構成） ---
  const map = L.map('map', { zoomControl: false, tap: true }).setView(DEFAULT_CENTER, 12);
  map.createPane('autoRoutePane');
  map.getPane('autoRoutePane').style.zIndex = '410';
  map.createPane('handRoutePane');
  map.getPane('handRoutePane').style.zIndex = '430';

  L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png', {
    attribution: '&copy; OpenStreetMap contributors',
    maxZoom: 19,
    className: 'monochrome-tiles'
  }).addTo(map);

  const circleLayerGroup = L.layerGroup().addTo(map);
  const markerLayerGroup = L.layerGroup().addTo(map);
  const autoRouteLayerGroup = L.layerGroup().addTo(map);
  const handRouteLayerGroup = L.layerGroup().addTo(map);
  const carLayerGroup = L.layerGroup().addTo(map);

  function normalizeMode(rawMode) {
    return Routing.normalizeHandMode ? Routing.normalizeHandMode(rawMode) : (
      rawMode === 'major_hwy' ? 'major_hwy' : (rawMode === 'unlock' || rawMode === 'free' ? 'unlock' : 'major_no_hwy')
    );
  }

  function getHandModeLabel(mode) {
    const m = normalizeMode(mode);
    if (m === 'major_hwy') return '主要道路・高速優先';
    if (m === 'unlock') return '解禁モード';
    return '主要道路・高速禁止';
  }

  function cleanPolylineCoords(latlngs, minStepM = 1.5) {
    if (!Array.isArray(latlngs)) return [];
    const out = [];
    for (const p of latlngs) {
      if (!Array.isArray(p) || p.length < 2) continue;
      const lat = Number(p[0]);
      const lng = Number(p[1]);
      if (!Number.isFinite(lat) || !Number.isFinite(lng)) continue;
      const pt = [Number(lat.toFixed(6)), Number(lng.toFixed(6))];
      if (out.length === 0 || Routing.haversineMeters(out[out.length - 1][0], out[out.length - 1][1], pt[0], pt[1]) >= minStepM) {
        out.push(pt);
      }
    }
    if (latlngs.length >= 2 && out.length === 1) {
      const last = latlngs[latlngs.length - 1];
      const lat = Number(last[0]);
      const lng = Number(last[1]);
      if (Number.isFinite(lat) && Number.isFinite(lng)) {
        const endPt = [Number(lat.toFixed(6)), Number(lng.toFixed(6))];
        if (Routing.haversineMeters(out[0][0], out[0][1], endPt[0], endPt[1]) > 0.2) {
          out.push(endPt);
        }
      }
    }
    return out;
  }

  // 手書きルートオブジェクトの正規化（旧 mode:'major'/'free' 互換 ＆ 区間別 segments 構造の維持）
  function rebuildHandRouteFlattened(hr) {
    if (!hr) return null;
    const rawSegs = Array.isArray(hr.segments) && hr.segments.length > 0
      ? hr.segments
      : (Array.isArray(hr.latlngs) && hr.latlngs.length >= 2
          ? [{ id: (hr.id || 'hr') + '_s0', mode: hr.mode, latlngs: hr.latlngs }]
          : []);

    const cleanedSegs = [];
    for (let i = 0; i < rawSegs.length; i++) {
      const s = rawSegs[i];
      if (!s) continue;
      const mode = normalizeMode(s.mode);
      const pts = cleanPolylineCoords(s.latlngs, 1.5);
      if (pts.length < 2) continue;

      // 隣接区間との端点座標を完全一致させて見た目の隙間をゼロにする
      if (cleanedSegs.length > 0) {
        const prevSeg = cleanedSegs[cleanedSegs.length - 1];
        const prevEnd = prevSeg.latlngs[prevSeg.latlngs.length - 1];
        if (Routing.haversineMeters(prevEnd[0], prevEnd[1], pts[0][0], pts[0][1]) <= 25) {
          pts[0] = [prevEnd[0], prevEnd[1]];
        }
        // 同一モードが連続する場合は1つのセグメントへ綺麗に統合
        if (prevSeg.mode === mode && Routing.haversineMeters(prevEnd[0], prevEnd[1], pts[0][0], pts[0][1]) <= 25) {
          prevSeg.latlngs = cleanPolylineCoords([...prevSeg.latlngs, ...pts.slice(1)], 1.5);
          continue;
        }
      }

      cleanedSegs.push({
        id: s.id || `seg_${Date.now()}_${i}`,
        mode,
        latlngs: pts
      });
    }

    if (cleanedSegs.length === 0) return null;

    const flat = [];
    cleanedSegs.forEach((seg, idx) => {
      if (idx === 0) flat.push(...seg.latlngs);
      else flat.push(...seg.latlngs.slice(1));
    });

    hr.id = hr.id || ('hr_' + Date.now());
    hr.segments = cleanedSegs;
    hr.latlngs = flat;
    hr.mode = cleanedSegs[0].mode;
    return hr;
  }

  function normalizeAllHandRoutes() {
    if (!Array.isArray(state.handRoutes)) {
      state.handRoutes = [];
      return;
    }
    state.handRoutes = state.handRoutes
      .map(hr => rebuildHandRouteFlattened(hr))
      .filter(Boolean);
  }

  function escapeHtml(str) {
    return String(str || '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }

  function formatCoordLabel(lat, lng) {
    return `地図指定 (${Number(lat).toFixed(3)}, ${Number(lng).toFixed(3)})`;
  }

  function openExternalUrl(url, fallbackToLocation = false) {
    let didBackground = false;
    const onLeave = () => {
      didBackground = true;
    };
    if (fallbackToLocation) {
      window.addEventListener('pagehide', onLeave, { once: true });
      window.addEventListener('blur', onLeave, { once: true });
      document.addEventListener('visibilitychange', onLeave, { once: true });
    }

    try {
      const a = document.createElement('a');
      a.href = url;
      a.target = '_blank';
      a.rel = 'noopener';
      a.style.display = 'none';
      document.body.appendChild(a);
      a.click();
      document.body.removeChild(a);

      if (fallbackToLocation) {
        setTimeout(() => {
          window.removeEventListener('pagehide', onLeave);
          window.removeEventListener('blur', onLeave);
          document.removeEventListener('visibilitychange', onLeave);
          const isStandalone = window.navigator.standalone === true ||
            (window.matchMedia && window.matchMedia('(display-mode: standalone)').matches);
          if (isStandalone && !didBackground && document.visibilityState === 'visible') {
            window.location.href = url;
          }
        }, 700);
      }
    } catch (e) {
      if (fallbackToLocation) {
        window.location.href = url;
      }
    }
  }

  // --- 画面遷移 ---
  function goToScreen(num, skipAutoRender = false) {
    currentScreen = num;
    const app = document.getElementById('app');
    app.classList.remove('mode-screen-1', 'mode-screen-2', 'mode-screen-3', 'mode-screen-4', 'nav-yellow', 'heading-up');
    app.classList.add(`mode-screen-${num}`);

    const wrap = document.getElementById('map-rotate-wrap');
    if (wrap && num !== 3) {
      wrap.style.transform = 'rotate(0deg)';
    }

    // ナビ画面（③・④）では解禁エリア円とスライダーを確実に非表示にする
    if (num !== 2) {
      circleLayerGroup.clearLayers();
      closeRadiusPopup();
    }

    if (num === 1) {
      cancelInteractiveMode();
      renderScreen1Lists();
    } else {
      const allPoints = [state.start, ...state.waypoints, state.dest].filter(Boolean);
      drawCirclesAndMarkersOnly(allPoints);

      setTimeout(() => {
        map.invalidateSize();
        if (num === 2 && !skipAutoRender) {
          shouldFitBoundsNextRender = true;
          renderAllMapElements();
        }
      }, 60);
    }
  }

  // --- 画面① スリムリスト＆裏側自動ジオコーディング ---
  function renderScreen1Lists() {
    document.getElementById('input-start-name').value = state.start.name;
    document.getElementById('input-dest-name').value = state.dest.name;

    const chkHwy = document.getElementById('chk-use-highways');
    if (chkHwy) chkHwy.checked = Boolean(state.options && state.options.useHighways === true);

    const wpContainer = document.getElementById('s1-waypoints-container');
    wpContainer.innerHTML = '';
    state.waypoints.forEach((wp, idx) => {
      const card = document.createElement('div');
      card.className = 'field-card';
      card.innerHTML = `
        <div class="field-label-row">
          <span><span class="dot-badge" style="background:#2563eb;">経</span>経由地 ${idx + 1}</span>
          <div class="mini-btn-group">
            <button class="mini-action-btn compact" type="button" onclick="App.pickPointOnMap('${wp.id}')">🗺️ 地図指定</button>
            <button class="mini-action-btn compact danger" type="button" onclick="App.removeWaypoint('${wp.id}')">削除</button>
          </div>
        </div>
        <div class="input-row">
          <input id="input-wp-${wp.id}" class="text-input" type="text" value="${escapeHtml(wp.name)}" placeholder="経由地名・住所を入力" />
        </div>
      `;
      wpContainer.appendChild(card);

      const inputEl = card.querySelector(`#input-wp-${wp.id}`);
      inputEl.addEventListener('input', (e) => {
        wp.name = e.target.value;
      });
      inputEl.addEventListener('change', (e) => updateWaypointName(wp.id, e.target.value));
    });

    updateMemoryBadges();
  }

  function findPointById(targetId) {
    if (targetId === 'start') return state.start;
    if (targetId === 'dest') return state.dest;
    return state.waypoints.find(w => w.id === targetId) || null;
  }

  async function resolveUnconfirmedPointsFromInputs() {
    const startVal = document.getElementById('input-start-name').value.trim();
    const destVal = document.getElementById('input-dest-name').value.trim();
    state.start.name = startVal;
    state.dest.name = destVal;

    const targets = [
      { label: '出発地', pt: state.start, text: startVal },
      ...state.waypoints.map((wp, idx) => {
        const el = document.getElementById(`input-wp-${wp.id}`);
        const val = el ? el.value.trim() : (wp.name || '').trim();
        wp.name = val;
        return { label: `経由地 ${idx + 1}`, pt: wp, text: val };
      }),
      { label: '目的地', pt: state.dest, text: destVal }
    ];

    for (const item of targets) {
      if (!item.text) {
        alert(`${item.label}を入力するか、「🗺️ 地図指定」で位置を決めてください。`);
        return false;
      }
      if (item.pt.resolvedName === item.text) {
        continue;
      }
      if (item.pt === state.start && item.text.startsWith('現在地')) {
        item.pt.resolvedName = item.text;
        continue;
      }
      const candidates = await Routing.searchPlaces(item.text);
      if (!candidates || candidates.length === 0) {
        alert(`「${item.text}」（${item.label}）の場所が見つかりませんでした。地名を少し変えるか、「🗺️ 地図指定」をお試しください。`);
        return false;
      }
      const top = candidates[0];
      item.pt.lat = top.lat;
      item.pt.lng = top.lng;
      item.pt.name = item.text;
      item.pt.resolvedName = item.text;
    }
    return true;
  }

  async function confirmAndGoToScreen2() {
    if (isResolvingScreen1) return;
    const btn = document.getElementById('btn-s1-confirm');
    isResolvingScreen1 = true;
    if (btn) {
      btn.disabled = true;
      btn.textContent = 'ルート検索中...';
    }

    try {
      const ok = await resolveUnconfirmedPointsFromInputs();
      if (!ok) return;
      autoSaveLastRoute();
      goToScreen(2, true);
      setTimeout(async () => {
        map.invalidateSize();
        shouldFitBoundsNextRender = true;
        await renderAllMapElements();
      }, 60);
    } finally {
      isResolvingScreen1 = false;
      if (btn) {
        btn.disabled = false;
        btn.textContent = 'ルート確認へ →';
      }
    }
  }

  function pickPointOnMap(targetId) {
    pickMapTarget = targetId;
    addWpOnMapClick = false;
    navAddWpOnMapClick = false;
    goToScreen(2);
    const pt = findPointById(targetId);
    const label = pt && pt.name ? pt.name : '地点';
    document.getElementById('draw-mode-text').textContent = `地図をタップして「${label}」の位置を指定`;
    document.getElementById('draw-banner').style.display = 'flex';
  }

  function addWaypointFromScreen1() {
    const idx = state.waypoints.length + 1;
    const ratio = Math.min(0.8, 0.25 * idx);
    const lat = Number((state.start.lat + (state.dest.lat - state.start.lat) * ratio).toFixed(6));
    const lng = Number((state.start.lng + (state.dest.lng - state.start.lng) * ratio).toFixed(6));
    const defaultName = `立ち寄りスポット ${idx}`;
    state.waypoints.push({
      id: 'wp_' + Date.now(),
      type: 'waypoint',
      name: defaultName,
      resolvedName: defaultName,
      lat,
      lng,
      radius: 1000,
      connected: true,
      nearestMajorPoint: null
    });
    renderScreen1Lists();
    autoSaveLastRoute();
  }

  function updateWaypointName(id, val) {
    const wp = state.waypoints.find(w => w.id === id);
    if (wp) {
      wp.name = val;
      autoSaveLastRoute();
    }
  }

  function removeWaypoint(id) {
    state.waypoints = state.waypoints.filter(w => w.id !== id);
    renderScreen1Lists();
    if (currentScreen !== 1) renderAllMapElements();
    autoSaveLastRoute();
  }

  function removeSelectedWaypointFromPopup() {
    if (!selectedCirclePointId) return;
    const id = selectedCirclePointId;
    closeRadiusPopup();
    removeWaypoint(id);
  }

  function onOptionChanged() {
    const chk = document.getElementById('chk-use-highways');
    state.options = state.options || {};
    state.options.useHighways = chk ? chk.checked : false;
    autoSaveLastRoute();
  }

  function setCurrentLocationAsStart(silentOnFail = false) {
    if (!navigator.geolocation) {
      if (!silentOnFail) alert('位置情報（GPS）が利用できません。');
      return;
    }
    navigator.geolocation.getCurrentPosition(
      (pos) => {
        state.start.lat = Number(pos.coords.latitude.toFixed(6));
        state.start.lng = Number(pos.coords.longitude.toFixed(6));
        state.start.name = '現在地（GPS取得済）';
        state.start.resolvedName = state.start.name;
        if (currentScreen === 1) renderScreen1Lists();
        autoSaveLastRoute();
      },
      () => {
        if (state.start.name === '現在地（GPS取得中...）') {
          state.start.name = '現在地（GPS初期値）';
          state.start.resolvedName = state.start.name;
          if (currentScreen === 1) renderScreen1Lists();
        }
        if (!silentOnFail) {
          alert('現在地を取得できませんでした。位置情報設定またはHTTPS接続をご確認ください。');
        }
      },
      { enableHighAccuracy: true, timeout: 8000 }
    );
  }

  function clearComputedRouteCache() {
    state.autoRouteLatLngs = [];
    state.routeMeta = [];
    state.routeSteps = [];
    state.distanceKm = 0;
    state.durationMin = 0;
    state.engineLabel = '待機中';
    autoRouteLayerGroup.clearLayers();
  }

  function resetAllInputs() {
    if (!confirm('目的地・経由地・経由ルートをすべて消去し、出発地を現在地に戻しますか？')) return;
    state.waypoints = [];
    state.handRoutes = [];
    clearComputedRouteCache();
    state.start = {
      id: 'start',
      type: 'start',
      name: '現在地（GPS取得中...）',
      resolvedName: '',
      lat: 36.9355,
      lng: 137.5025,
      radius: 1000,
      connected: true,
      nearestMajorPoint: null
    };
    state.dest = {
      id: 'dest',
      type: 'dest',
      name: '',
      resolvedName: '',
      lat: 36.8265,
      lng: 137.3982,
      radius: 1000,
      connected: true,
      nearestMajorPoint: null
    };
    handRouteLayerGroup.clearLayers();
    renderScreen1Lists();
    setCurrentLocationAsStart(false);
    autoSaveLastRoute();
  }

  // --- メモリ1〜3 & 復元（LocalStorage） ---
  function serializeStateForSave() {
    return JSON.stringify({
      start: state.start,
      waypoints: state.waypoints,
      dest: state.dest,
      handRoutes: state.handRoutes,
      options: state.options
    });
  }

  function applyLoadedState(parsed) {
    if (!parsed || !parsed.start || !parsed.dest) return;
    clearComputedRouteCache();
    state.start = parsed.start;
    if (!state.start.resolvedName) state.start.resolvedName = state.start.name;
    state.waypoints = Array.isArray(parsed.waypoints) ? parsed.waypoints : [];
    state.waypoints.forEach(wp => {
      if (!wp.resolvedName) wp.resolvedName = wp.name;
    });
    state.dest = parsed.dest;
    if (!state.dest.resolvedName) state.dest.resolvedName = state.dest.name;
    state.handRoutes = Array.isArray(parsed.handRoutes) ? parsed.handRoutes : [];
    normalizeAllHandRoutes();
    state.options = parsed.options || { useHighways: false };
  }

  function autoSaveLastRoute() {
    try {
      localStorage.setItem(LAST_KEY, serializeStateForSave());
    } catch (e) {}
  }

  function restoreLastRoute() {
    const raw = localStorage.getItem(LAST_KEY) || localStorage.getItem('auto_navi_v2_last');
    if (!raw) {
      alert('保存された前回ルートがまだありません。');
      return;
    }
    try {
      applyLoadedState(JSON.parse(raw));
      renderScreen1Lists();
      alert('前回のルート設定を復元しました。');
    } catch (e) {
      alert('前回ルートの読み込みに失敗しました。');
    }
  }

  function getMemoryRaw(slot) {
    return localStorage.getItem(`${MEM_PREFIX}${slot}`) || localStorage.getItem(`auto_navi_v2_mem_${slot}`);
  }

  function updateMemoryBadges() {
    [1, 2, 3].forEach(slot => {
      const raw = getMemoryRaw(slot);
      const btn = document.getElementById(`s1-mem-${slot}`);
      const sub = document.getElementById(`s1-mem-sub-${slot}`);
      if (raw) {
        btn.classList.add('has-data');
        try {
          const parsed = JSON.parse(raw);
          sub.textContent = (parsed.dest && parsed.dest.name ? parsed.dest.name.slice(0, 6) : '保存済');
        } catch (e) {
          sub.textContent = '保存済';
        }
      } else {
        btn.classList.remove('has-data');
        sub.textContent = '空き';
      }
    });
  }

  function handleMemorySlotTap(slot) {
    activeMemorySlot = slot;
    const raw = getMemoryRaw(slot);
    document.getElementById('mem-modal-title').textContent = `メモリ${slot} の操作`;
    document.getElementById('mem-modal-desc').textContent = raw
      ? '保存済みのルートを呼び出すか、現在のルートで上書き保存します。'
      : 'このスロットは空きです。現在のルートを保存できます。';
    document.getElementById('memory-slot-modal').style.display = 'flex';
  }

  function closeMemoryModal() {
    document.getElementById('memory-slot-modal').style.display = 'none';
  }

  function saveMemoryFromModal() {
    localStorage.setItem(`${MEM_PREFIX}${activeMemorySlot}`, serializeStateForSave());
    updateMemoryBadges();
    closeMemoryModal();
    alert(`メモリ${activeMemorySlot} に現在のルートを保存しました。`);
  }

  function loadMemoryFromModal() {
    const raw = getMemoryRaw(activeMemorySlot);
    if (!raw) {
      alert(`メモリ${activeMemorySlot} にはまだルートが保存されていません。`);
      return;
    }
    try {
      applyLoadedState(JSON.parse(raw));
      renderScreen1Lists();
      closeMemoryModal();
      alert(`メモリ${activeMemorySlot} を読み込みました。`);
    } catch (e) {
      alert('メモリデータの読み込みに失敗しました。');
    }
  }

  // --- 地図要素描画＆ルート計算 ---
  function redrawRoutePolylineOnly() {
    autoRouteLayerGroup.clearLayers();
    if (state.autoRouteLatLngs && state.autoRouteLatLngs.length >= 2) {
      L.polyline(state.autoRouteLatLngs, {
        pane: 'autoRoutePane',
        color: '#2563eb',
        weight: 6,
        opacity: 0.85
      }).addTo(autoRouteLayerGroup);
    }
  }

  function drawCirclesAndMarkersOnly(allPoints) {
    circleLayerGroup.clearLayers();
    markerLayerGroup.clearLayers();

    if (currentScreen === 2) {
      allPoints.forEach(pt => {
        const color = pt.connected ? '#16a34a' : '#dc2626';
        const circle = L.circle([pt.lat, pt.lng], {
          radius: pt.radius,
          color,
          weight: 2.5,
          fillColor: color,
          fillOpacity: 0.16
        }).addTo(circleLayerGroup);
        circle.on('click', (e) => {
          L.DomEvent.stopPropagation(e);
          openRadiusPopup(pt);
        });
      });
    }

    allPoints.forEach(pt => {
      let label = '経';
      let bg = '#2563eb';
      if (pt.type === 'start') { label = '出'; bg = '#111827'; }
      if (pt.type === 'dest') { label = '目'; bg = '#dc2626'; }

      const icon = L.divIcon({
        className: '',
        html: `<div style="background:${bg};color:#fff;width:30px;height:30px;border-radius:50%;display:flex;align-items:center;justify-content:center;font-weight:900;font-size:13px;border:2px solid #fff;box-shadow:0 2px 6px rgba(0,0,0,0.4);">${label}</div>`,
        iconSize: [30, 30],
        iconAnchor: [15, 15]
      });

      const marker = L.marker([pt.lat, pt.lng], { icon, draggable: currentScreen === 2 }).addTo(markerLayerGroup);
      marker.on('dragend', (e) => {
        const pos = e.target.getLatLng();
        pt.lat = Number(pos.lat.toFixed(6));
        pt.lng = Number(pos.lng.toFixed(6));
        pt.name = formatCoordLabel(pt.lat, pt.lng);
        pt.resolvedName = pt.name;
        if (selectedCirclePointId === pt.id) {
          const titleEl = document.getElementById('radius-popup-title');
          if (titleEl) titleEl.textContent = pt.name;
        }
        shouldFitBoundsNextRender = false;
        renderAllMapElements();
        autoSaveLastRoute();
      });
    });
  }

  function removeHandSegment(hrId, segIdx) {
    const hrIndex = state.handRoutes.findIndex(r => r.id === hrId);
    if (hrIndex === -1) return;
    const hr = state.handRoutes[hrIndex];
    rebuildHandRouteFlattened(hr);

    if (!hr.segments || hr.segments.length <= 1) {
      state.handRoutes.splice(hrIndex, 1);
    } else if (segIdx === 0) {
      hr.segments = hr.segments.slice(1);
      rebuildHandRouteFlattened(hr);
    } else if (segIdx === hr.segments.length - 1) {
      hr.segments = hr.segments.slice(0, -1);
      rebuildHandRouteFlattened(hr);
    } else {
      // 3区間以上の連続チェーンの中間区間だけ削除された場合は前後を独立チェーンへ分割
      const leftChain = rebuildHandRouteFlattened({
        id: hr.id + '_a',
        segments: hr.segments.slice(0, segIdx)
      });
      const rightChain = rebuildHandRouteFlattened({
        id: hr.id + '_b',
        segments: hr.segments.slice(segIdx + 1)
      });
      const replacements = [leftChain, rightChain].filter(Boolean);
      state.handRoutes.splice(hrIndex, 1, ...replacements);
    }

    handRouteLayerGroup.clearLayers();
    clearComputedRouteCache();
    autoSaveLastRoute();
    shouldFitBoundsNextRender = false;
    renderAllMapElements();
  }

  function drawHandRoutesOnly() {
    handRouteLayerGroup.clearLayers();
    normalizeAllHandRoutes();

    state.handRoutes.forEach(hr => {
      (hr.segments || []).forEach((seg, segIdx) => {
        const mode = normalizeMode(seg.mode);

        if (mode === 'major_hwy') {
          // 高速優先：青の自動ルートやモノクロ地図の文字・線路と明確に区別できる白フチ付きチャコールブラック
          L.polyline(seg.latlngs, {
            pane: 'handRoutePane',
            color: '#ffffff',
            weight: 12,
            opacity: 0.98,
            lineCap: 'round',
            lineJoin: 'round',
            interactive: false
          }).addTo(handRouteLayerGroup);
          L.polyline(seg.latlngs, {
            pane: 'handRoutePane',
            color: '#111827',
            weight: 7,
            opacity: 1.0,
            lineCap: 'round',
            lineJoin: 'round',
            interactive: false
          }).addTo(handRouteLayerGroup);
        } else {
          const color = mode === 'major_no_hwy' ? '#f97316' : '#16a34a';
          L.polyline(seg.latlngs, {
            pane: 'handRoutePane',
            color,
            weight: 8,
            opacity: 0.96,
            lineCap: 'round',
            lineJoin: 'round',
            interactive: false
          }).addTo(handRouteLayerGroup);
        }

        const hitColor = mode === 'major_hwy' ? '#111827' : (mode === 'major_no_hwy' ? '#f97316' : '#16a34a');
        const hitPoly = L.polyline(seg.latlngs, {
          pane: 'handRoutePane',
          color: hitColor,
          weight: 28,
          opacity: 0.01
        }).addTo(handRouteLayerGroup);

        let pressTimer = null;
        const promptDelete = () => {
          const label = getHandModeLabel(mode);
          if (confirm(`この手書き区間（${label}）を削除しますか？`)) {
            removeHandSegment(hr.id, segIdx);
          }
        };

        hitPoly.on('touchstart mousedown', (e) => {
          L.DomEvent.stopPropagation(e);
          if (pressTimer) clearTimeout(pressTimer);
          pressTimer = setTimeout(() => {
            pressTimer = null;
            promptDelete();
          }, 600);
        });
        hitPoly.on('touchend touchmove touchcancel mouseup mouseout', () => {
          if (pressTimer) {
            clearTimeout(pressTimer);
            pressTimer = null;
          }
        });
        hitPoly.on('contextmenu', (e) => {
          L.DomEvent.stopPropagation(e);
          if (e.originalEvent) e.originalEvent.preventDefault();
          if (pressTimer) {
            clearTimeout(pressTimer);
            pressTimer = null;
          }
          promptDelete();
        });
      });
    });
  }

  async function renderAllMapElements() {
    const allPoints = [state.start, ...state.waypoints, state.dest].filter(Boolean);
    drawCirclesAndMarkersOnly(allPoints);
    drawHandRoutesOnly();

    const spinner = document.getElementById('routing-spinner');
    if (spinner) {
      spinner.textContent = '⏳ 幹線道路ルートを計算中...';
      spinner.style.display = 'block';
    }
    isComputingRoute = true;

    try {
      const useHighways = Boolean(state.options && state.options.useHighways === true);
      await Routing.checkAllPointsMajorConnection(allPoints, useHighways);
      drawCirclesAndMarkersOnly(allPoints);

      const routeRes = await Routing.computeMainRoute(state);
      state.autoRouteLatLngs = routeRes.latlngs;
      state.routeMeta = routeRes.roadMeta;
      state.routeSteps = routeRes.steps;
      state.distanceKm = routeRes.distanceKm;
      state.durationMin = routeRes.durationMin;
      state.engineLabel = routeRes.engineLabel;

      redrawRoutePolylineOnly();
      Nav.setRouteData(state.autoRouteLatLngs, state.routeMeta, state.routeSteps);

      if (shouldFitBoundsNextRender && currentScreen === 2 && state.autoRouteLatLngs.length >= 2) {
        shouldFitBoundsNextRender = false;
        const bounds = L.latLngBounds(state.autoRouteLatLngs);
        map.fitBounds(bounds, { paddingTopLeft: [40, 80], paddingBottomRight: [40, 145], maxZoom: 14 });
      }
    } finally {
      isComputingRoute = false;
      if (spinner) spinner.style.display = 'none';
    }

    const hasNg = allPoints.some(p => !p.connected);
    const statusEl = document.getElementById('s2-status-text');
    const startBtn = document.getElementById('btn-start-nav');
    if (hasNg) {
      statusEl.style.color = '#dc2626';
      statusEl.textContent = '⚠️ 赤い円をタップして主要道と繋げてください';
      startBtn.disabled = true;
    } else {
      statusEl.style.color = '#16a34a';
      statusEl.textContent = '✅ すべての解禁エリアが主要道と接続済み';
      startBtn.disabled = false;
    }
    document.getElementById('s2-route-metrics').textContent = `距離 ${state.distanceKm} km ／ 約 ${state.durationMin}分`;
    document.getElementById('s2-engine-badge').textContent = `探索エンジン: ${state.engineLabel}`;
    document.getElementById('s3-remain').textContent = `${state.distanceKm}km`;
  }

  // --- 画面②・③ 経由地追加＆地図クリック ---
  function toggleMapWaypointClick() {
    pickMapTarget = null;
    addWpOnMapClick = !addWpOnMapClick;
    const btn = document.getElementById('btn-s2-add-wp');
    btn.classList.toggle('active-target', addWpOnMapClick);
    btn.textContent = addWpOnMapClick ? '📍 地図をタップで追加' : '＋ 経由地';
  }

  map.on('click', (e) => {
    closeRadiusPopup();

    if (pickMapTarget) {
      const pt = findPointById(pickMapTarget);
      if (pt) {
        pt.lat = Number(e.latlng.lat.toFixed(6));
        pt.lng = Number(e.latlng.lng.toFixed(6));
        pt.name = formatCoordLabel(pt.lat, pt.lng);
        pt.resolvedName = pt.name;
      }
      pickMapTarget = null;
      document.getElementById('draw-banner').style.display = 'none';
      shouldFitBoundsNextRender = false;
      renderAllMapElements();
      autoSaveLastRoute();
      return;
    }

    if (currentScreen === 2 && addWpOnMapClick) {
      const wpName = `経由地 ${state.waypoints.length + 1}`;
      state.waypoints.push({
        id: 'wp_' + Date.now(),
        type: 'waypoint',
        name: wpName,
        resolvedName: wpName,
        lat: Number(e.latlng.lat.toFixed(6)),
        lng: Number(e.latlng.lng.toFixed(6)),
        radius: 1000,
        connected: true,
        nearestMajorPoint: null
      });
      toggleMapWaypointClick();
      shouldFitBoundsNextRender = false;
      renderAllMapElements();
      autoSaveLastRoute();
      return;
    }

    if (currentScreen === 3 && navAddWpOnMapClick) {
      const pos = Nav.getCurrentPos();
      if (pos) {
        state.start.lat = Number(pos.lat.toFixed(6));
        state.start.lng = Number(pos.lng.toFixed(6));
        state.start.name = '現在地（走行中更新）';
        state.start.resolvedName = state.start.name;
      }
      const wpName = `立ち寄り ${state.waypoints.length + 1}`;
      state.waypoints.push({
        id: 'wp_' + Date.now(),
        type: 'waypoint',
        name: wpName,
        resolvedName: wpName,
        lat: Number(e.latlng.lat.toFixed(6)),
        lng: Number(e.latlng.lng.toFixed(6)),
        radius: 1000,
        connected: true,
        nearestMajorPoint: null
      });
      cancelInteractiveMode();
      shouldFitBoundsNextRender = false;
      renderAllMapElements();
      autoSaveLastRoute();
    }
  });

  function quickAddWaypointInNav() {
    if (navAddWpOnMapClick) {
      cancelInteractiveMode();
      return;
    }
    navAddWpOnMapClick = true;
    pickMapTarget = null;
    addWpOnMapClick = false;
    if (window.Nav && window.Nav.setTempNorthUp) {
      window.Nav.setTempNorthUp(true);
    }

    document.getElementById('draw-mode-text').textContent = '地図をタップして前方の経由地を指定';
    document.getElementById('draw-banner').style.display = 'flex';
  }

  // --- 解禁エリア円 個別スライダー ---
  function openRadiusPopup(pt) {
    if (currentScreen !== 2) return;
    selectedCirclePointId = pt.id;
    document.getElementById('radius-popup-title').textContent = pt.name;
    document.getElementById('radius-slider').value = pt.radius;
    document.getElementById('radius-val-label').textContent = `${(pt.radius / 1000).toFixed(1)} km`;
    const statusEl = document.getElementById('radius-popup-status');
    statusEl.className = 'status-pill ' + (pt.connected ? 'ok' : 'ng');
    statusEl.textContent = pt.connected ? '主要道接続OK' : '未接続';

    const delBtn = document.getElementById('btn-remove-wp-popup');
    delBtn.style.display = pt.type === 'waypoint' ? 'inline-block' : 'none';

    document.getElementById('radius-popup').style.display = 'block';
  }

  function closeRadiusPopup() {
    const el = document.getElementById('radius-popup');
    if (el) el.style.display = 'none';
    selectedCirclePointId = null;
  }

  function onRadiusSliderChange(val) {
    if (!selectedCirclePointId || currentScreen !== 2) return;
    const pt = findPointById(selectedCirclePointId);
    if (!pt) return;
    pt.radius = Number(val);
    document.getElementById('radius-val-label').textContent = `${(pt.radius / 1000).toFixed(1)} km`;

    const allPoints = [state.start, ...state.waypoints, state.dest].filter(Boolean);
    drawCirclesAndMarkersOnly(allPoints);

    if (sliderDebounceTimer) clearTimeout(sliderDebounceTimer);
    sliderDebounceTimer = setTimeout(async () => {
      shouldFitBoundsNextRender = false;
      await renderAllMapElements();
      if (selectedCirclePointId === pt.id) {
        const statusEl = document.getElementById('radius-popup-status');
        statusEl.className = 'status-pill ' + (pt.connected ? 'ok' : 'ng');
        statusEl.textContent = pt.connected ? '主要道接続OK' : '未接続';
      }
      autoSaveLastRoute();
    }, 350);
  }

  // --- 手書き経由ルート（3モード選択・異種モード間の自動連続結合＆投影点分割） ---
  function getTotalHandSegmentCount() {
    normalizeAllHandRoutes();
    return state.handRoutes.reduce((sum, hr) => sum + (Array.isArray(hr.segments) ? hr.segments.length : 1), 0);
  }

  function openDrawModeModal(origin) {
    drawOriginScreen = origin;
    const clearBtn = document.getElementById('btn-clear-hand-routes');
    if (clearBtn) {
      const segCount = getTotalHandSegmentCount();
      clearBtn.style.display = segCount > 0 ? 'block' : 'none';
      clearBtn.textContent = `🗑️ 登録済みの経由ルートを一括削除（${segCount}区間）`;
    }
    document.getElementById('draw-mode-modal').style.display = 'flex';
  }

  function clearAllHandRoutes() {
    const segCount = getTotalHandSegmentCount();
    if (segCount === 0) return;
    if (!confirm(`登録済みの手書き経由ルート（${segCount}区間）をすべて削除しますか？`)) return;
    state.handRoutes = [];
    handRouteLayerGroup.clearLayers();
    clearComputedRouteCache();
    closeDrawModeModal();
    autoSaveLastRoute();
    if (currentScreen !== 1) {
      shouldFitBoundsNextRender = false;
      renderAllMapElements();
    }
  }

  function closeDrawModeModal() {
    document.getElementById('draw-mode-modal').style.display = 'none';
  }

  async function confirmStartDraw(mode) {
    closeDrawModeModal();
    if (drawOriginScreen === 'screen1') {
      const ok = await resolveUnconfirmedPointsFromInputs();
      if (!ok) return;
      autoSaveLastRoute();
      goToScreen(2, true);
      setTimeout(async () => {
        map.invalidateSize();
        shouldFitBoundsNextRender = true;
        await renderAllMapElements();
        startDrawCanvas(mode);
      }, 60);
    } else {
      startDrawCanvas(mode);
    }
  }

  function startDrawCanvas(mode) {
    drawMode = normalizeMode(mode);
    rawPixelPoints = [];
    map.dragging.disable();
    map.touchZoom.disable();

    if (currentScreen === 3 && window.Nav && window.Nav.setTempNorthUp) {
      window.Nav.setTempNorthUp(true);
    }

    const canvas = document.getElementById('draw-canvas');
    const stage = document.getElementById('map-stage');
    canvas.width = stage.clientWidth;
    canvas.height = stage.clientHeight;
    canvas.style.display = 'block';

    const bannerLabel =
      drawMode === 'major_hwy'
        ? '【主要道路・高速優先】指でなぞって離す'
        : drawMode === 'major_no_hwy'
          ? '【主要道路・高速禁止】指でなぞって離す'
          : '【解禁モード】指でなぞって離す';
    document.getElementById('draw-mode-text').textContent = bannerLabel;
    document.getElementById('draw-banner').style.display = 'flex';
  }

  function cancelInteractiveMode() {
    pickMapTarget = null;
    navAddWpOnMapClick = false;
    drawMode = null;
    isDrawing = false;
    rawPixelPoints = [];
    map.dragging.enable();
    map.touchZoom.enable();
    const canvas = document.getElementById('draw-canvas');
    if (canvas) {
      const ctx = canvas.getContext('2d');
      ctx.clearRect(0, 0, canvas.width, canvas.height);
      canvas.style.display = 'none';
    }
    const banner = document.getElementById('draw-banner');
    if (banner) banner.style.display = 'none';
    if (currentScreen === 3 && window.Nav && window.Nav.setTempNorthUp) {
      window.Nav.setTempNorthUp(false);
    }
  }

  const drawCanvas = document.getElementById('draw-canvas');
  const drawCtx = drawCanvas.getContext('2d');

  function getTouchPos(e) {
    const rect = drawCanvas.getBoundingClientRect();
    const touch = e.touches && e.touches[0] ? e.touches[0] : e;
    return { x: touch.clientX - rect.left, y: touch.clientY - rect.top };
  }

  drawCanvas.addEventListener('touchstart', (e) => {
    if (!drawMode) return;
    e.preventDefault();
    isDrawing = true;
    rawPixelPoints = [getTouchPos(e)];
  }, { passive: false });

  drawCanvas.addEventListener('touchmove', (e) => {
    if (!isDrawing) return;
    e.preventDefault();
    rawPixelPoints.push(getTouchPos(e));
    redrawTempStroke();
  }, { passive: false });

  drawCanvas.addEventListener('touchcancel', () => {
    cancelInteractiveMode();
  });

  drawCanvas.addEventListener('mousedown', (e) => {
    if (!drawMode) return;
    isDrawing = true;
    rawPixelPoints = [getTouchPos(e)];
  });

  drawCanvas.addEventListener('mousemove', (e) => {
    if (!isDrawing) return;
    rawPixelPoints.push(getTouchPos(e));
    redrawTempStroke();
  });

  function redrawTempStroke() {
    drawCtx.clearRect(0, 0, drawCanvas.width, drawCanvas.height);
    if (rawPixelPoints.length < 2) return;

    const strokePath = () => {
      drawCtx.beginPath();
      drawCtx.moveTo(rawPixelPoints[0].x, rawPixelPoints[0].y);
      for (let i = 1; i < rawPixelPoints.length; i++) {
        drawCtx.lineTo(rawPixelPoints[i].x, rawPixelPoints[i].y);
      }
      drawCtx.stroke();
    };

    drawCtx.lineCap = 'round';
    drawCtx.lineJoin = 'round';

    const mode = normalizeMode(drawMode);
    if (mode === 'major_hwy') {
      drawCtx.strokeStyle = '#ffffff';
      drawCtx.lineWidth = 11;
      strokePath();
      drawCtx.strokeStyle = '#111827';
      drawCtx.lineWidth = 6.5;
      strokePath();
    } else {
      drawCtx.strokeStyle = mode === 'major_no_hwy' ? '#f97316' : '#16a34a';
      drawCtx.lineWidth = 7.5;
      strokePath();
    }
  }

  // --- 既存手書きチェーン（segments）上の最寄り線分投影を検索 ---
  function findNearestOnSegmentedRoute(pointLatLng, hr) {
    if (!hr || !Array.isArray(hr.segments) || hr.segments.length === 0) {
      return { distM: Infinity, sIdx: 0, pIdx: 0, t: 0, globalPos: 0, totalSpan: 1, projLatLng: null };
    }

    let bestDist = Infinity;
    let bestSIdx = 0;
    let bestPIdx = 0;
    let bestT = 0;
    let bestGlobalPos = 0;
    let bestProj = hr.segments[0].latlngs[0];
    let offset = 0;

    for (let sIdx = 0; sIdx < hr.segments.length; sIdx++) {
      const pts = hr.segments[sIdx].latlngs;
      for (let pIdx = 0; pIdx < pts.length - 1; pIdx++) {
        const a = pts[pIdx];
        const b = pts[pIdx + 1];
        const seg = Routing.pointToSegmentMeters(pointLatLng[0], pointLatLng[1], a[0], a[1], b[0], b[1]);
        if (seg.dist < bestDist) {
          bestDist = seg.dist;
          bestSIdx = sIdx;
          bestPIdx = pIdx;
          bestT = seg.t;
          bestGlobalPos = offset + pIdx + seg.t;
          bestProj = [Number(seg.projLat.toFixed(6)), Number(seg.projLng.toFixed(6))];
        }
      }
      offset += Math.max(1, pts.length - 1);
    }

    return {
      distM: bestDist,
      sIdx: bestSIdx,
      pIdx: bestPIdx,
      t: bestT,
      globalPos: bestGlobalPos,
      totalSpan: Math.max(1, offset),
      projLatLng: bestProj
    };
  }

  function sliceSegmentsBefore(segments, hit) {
    const out = [];
    for (let i = 0; i < hit.sIdx; i++) {
      out.push({
        id: segments[i].id,
        mode: normalizeMode(segments[i].mode),
        latlngs: [...segments[i].latlngs]
      });
    }
    const targetSeg = segments[hit.sIdx];
    if (targetSeg) {
      const slicedPts = cleanPolylineCoords(
        [...targetSeg.latlngs.slice(0, hit.pIdx + 1), hit.projLatLng],
        1.5
      );
      if (slicedPts.length >= 2) {
        out.push({
          id: targetSeg.id + '_head',
          mode: normalizeMode(targetSeg.mode),
          latlngs: slicedPts
        });
      }
    }
    return out;
  }

  function sliceSegmentsAfter(segments, hit) {
    const out = [];
    const targetSeg = segments[hit.sIdx];
    if (targetSeg) {
      const slicedPts = cleanPolylineCoords(
        [hit.projLatLng, ...targetSeg.latlngs.slice(hit.pIdx + 1)],
        1.5
      );
      if (slicedPts.length >= 2) {
        out.push({
          id: targetSeg.id + '_tail',
          mode: normalizeMode(targetSeg.mode),
          latlngs: slicedPts
        });
      }
    }
    for (let i = hit.sIdx + 1; i < segments.length; i++) {
      out.push({
        id: segments[i].id,
        mode: normalizeMode(segments[i].mode),
        latlngs: [...segments[i].latlngs]
      });
    }
    return out;
  }

  function getSnapThresholdMeters(lat, zoom) {
    const metersPerPixel = (156543.03392 * Math.cos((lat * Math.PI) / 180)) / Math.pow(2, zoom);
    const tapToleranceM = metersPerPixel * 28;
    return Math.max(250, Math.min(1800, tapToleranceM));
  }

  // --- 吸着前に逆向きストロークを順方向へ自動補正（上下線分離の逆走車線吸着を防止） ---
  function orientRawStrokeForward(rawLatLngs, zoom) {
    if (!Array.isArray(rawLatLngs) || rawLatLngs.length < 2) return rawLatLngs;
    normalizeAllHandRoutes();

    const rawStart = rawLatLngs[0];
    const rawEnd = rawLatLngs[rawLatLngs.length - 1];
    const thresholdM = getSnapThresholdMeters(rawStart[0], zoom);

    // 1. 既存チェーンの末尾へ後ろから逆向きに繋げた場合（rawEnd が既存線終端付近、rawStart は離れている）
    for (const hr of state.handRoutes) {
      const hitStart = findNearestOnSegmentedRoute(rawStart, hr);
      const hitEnd = findNearestOnSegmentedRoute(rawEnd, hr);
      if (hitEnd.distM <= thresholdM && hitStart.distM > thresholdM) {
        if (hitEnd.globalPos >= hitEnd.totalSpan * 0.75) {
          return [...rawLatLngs].reverse();
        }
      }
      // 既存チェーンの先頭からさらに手前（出発地側）へ逆向きに伸ばした場合（rawStart が既存線先頭付近）
      if (hitStart.distM <= thresholdM && hitEnd.distM > thresholdM) {
        if (hitStart.globalPos <= hitStart.totalSpan * 0.25) {
          // 出発地側へ伸ばしたか目的地側へ伸ばしたかを判定
          const baseOrigin = [state.start.lat, state.start.lng];
          const dEndToOrigin = Routing.haversineMeters(rawEnd[0], rawEnd[1], baseOrigin[0], baseOrigin[1]);
          const dStartToOrigin = Routing.haversineMeters(rawStart[0], rawStart[1], baseOrigin[0], baseOrigin[1]);
          if (dEndToOrigin + 300 < dStartToOrigin) {
            return [...rawLatLngs].reverse();
          }
        }
      }
    }

    // 2. 既存線に接していない新規ストロークが目的地側→出発地側へ逆向きに引かれた場合
    const basePoints = [
      state.start,
      ...(state.waypoints || []),
      state.dest
    ].filter(p => p && Number.isFinite(p.lat) && Number.isFinite(p.lng));

    if (basePoints.length >= 2 && Routing.polylineLengthMeters(rawLatLngs) >= 400) {
      const midPt = rawLatLngs[Math.floor(rawLatLngs.length / 2)];
      let bestLegIdx = 0;
      let bestDist = Infinity;
      for (let i = 0; i < basePoints.length - 1; i++) {
        const seg = Routing.pointToSegmentMeters(
          midPt[0], midPt[1],
          basePoints[i].lat, basePoints[i].lng,
          basePoints[i + 1].lat, basePoints[i + 1].lng
        );
        if (seg.dist < bestDist) {
          bestDist = seg.dist;
          bestLegIdx = i;
        }
      }
      const legA = [basePoints[bestLegIdx].lat, basePoints[bestLegIdx].lng];
      const legB = [basePoints[bestLegIdx + 1].lat, basePoints[bestLegIdx + 1].lng];
      const distNormal =
        Routing.haversineMeters(legA[0], legA[1], rawStart[0], rawStart[1]) +
        Routing.haversineMeters(rawEnd[0], rawEnd[1], legB[0], legB[1]);
      const distReversed =
        Routing.haversineMeters(legA[0], legA[1], rawEnd[0], rawEnd[1]) +
        Routing.haversineMeters(rawStart[0], rawStart[1], legB[0], legB[1]);

      if (distReversed + 600 < distNormal) {
        return [...rawLatLngs].reverse();
      }
    }

    return rawLatLngs;
  }

  async function buildBridgeSegmentIfNeeded(ptA, ptB, modeA, modeB, bridgeMode) {
    if (!ptA || !ptB) return null;
    const dist = Routing.haversineMeters(ptA[0], ptA[1], ptB[0], ptB[1]);
    if (dist <= 22) return null;
    const bridgePts = await Routing.computeTransitionBridge(ptA, ptB, modeA, modeB);
    const cleaned = cleanPolylineCoords(bridgePts, 1.5);
    if (cleaned.length < 2) return null;
    return {
      id: 'seg_bridge_' + Date.now() + '_' + Math.floor(Math.random() * 1000),
      mode: normalizeMode(bridgeMode),
      latlngs: cleaned
    };
  }

  // --- 異種モード対応：既存手書き線への1本自動結合・投影点分割差し替え・ICランプ橋渡し ---
  async function mergeOrReplaceHandRoute(rawModeUsed, rawLatLngs, matchedLatLngs, zoom) {
    const modeUsed = normalizeMode(rawModeUsed);
    normalizeAllHandRoutes();

    const newSeg = {
      id: 'seg_' + Date.now(),
      mode: modeUsed,
      latlngs: cleanPolylineCoords(matchedLatLngs, 1.5)
    };
    if (newSeg.latlngs.length < 2) return;

    if (state.handRoutes.length === 0) {
      const created = rebuildHandRouteFlattened({
        id: 'hr_' + Date.now(),
        segments: [newSeg]
      });
      if (created) state.handRoutes.push(created);
      return;
    }

    const newStart = newSeg.latlngs[0];
    const newEnd = newSeg.latlngs[newSeg.latlngs.length - 1];
    const rawStart = rawLatLngs && rawLatLngs.length > 0 ? rawLatLngs[0] : newStart;
    const rawEnd = rawLatLngs && rawLatLngs.length > 0 ? rawLatLngs[rawLatLngs.length - 1] : newEnd;
    const thresholdM = getSnapThresholdMeters(newStart[0], zoom);

    // 各既存チェーンに対して始点・終点の接触判定（指の描画点・道路吸着点の近い方を採用）
    let bestStartMatch = null;
    let bestEndMatch = null;

    for (const hr of state.handRoutes) {
      const hitMatchS = findNearestOnSegmentedRoute(newStart, hr);
      const hitRawS = findNearestOnSegmentedRoute(rawStart, hr);
      const nearStart = hitMatchS.distM <= hitRawS.distM ? hitMatchS : hitRawS;

      const hitMatchE = findNearestOnSegmentedRoute(newEnd, hr);
      const hitRawE = findNearestOnSegmentedRoute(rawEnd, hr);
      const nearEnd = hitMatchE.distM <= hitRawE.distM ? hitMatchE : hitRawE;

      if (nearStart.distM <= thresholdM) {
        if (!bestStartMatch || nearStart.distM < bestStartMatch.hit.distM) {
          bestStartMatch = { hr, hit: nearStart };
        }
      }
      if (nearEnd.distM <= thresholdM) {
        if (!bestEndMatch || nearEnd.distM < bestEndMatch.hit.distM) {
          bestEndMatch = { hr, hit: nearEnd };
        }
      }
    }

    if (!bestStartMatch && !bestEndMatch) {
      const created = rebuildHandRouteFlattened({
        id: 'hr_' + Date.now(),
        segments: [newSeg]
      });
      if (created) state.handRoutes.push(created);
      return;
    }

    // ケースA：別々の2本の既存手書きチェーンの間を橋渡しして1本に結合
    if (bestStartMatch && bestEndMatch && bestStartMatch.hr.id !== bestEndMatch.hr.id) {
      const hrA = bestStartMatch.hr;
      const hrB = bestEndMatch.hr;
      const headSegs = sliceSegmentsBefore(hrA.segments, bestStartMatch.hit);
      const tailSegs = sliceSegmentsAfter(hrB.segments, bestEndMatch.hit);

      const combinedSegs = [...headSegs];
      if (headSegs.length > 0) {
        const lastHead = headSegs[headSegs.length - 1];
        const headEndPt = lastHead.latlngs[lastHead.latlngs.length - 1];
        const b1 = await buildBridgeSegmentIfNeeded(headEndPt, newStart, lastHead.mode, modeUsed, modeUsed);
        if (b1) combinedSegs.push(b1);
      }
      combinedSegs.push(newSeg);
      if (tailSegs.length > 0) {
        const firstTail = tailSegs[0];
        const tailStartPt = firstTail.latlngs[0];
        const b2 = await buildBridgeSegmentIfNeeded(newEnd, tailStartPt, modeUsed, firstTail.mode, firstTail.mode);
        if (b2) combinedSegs.push(b2);
        combinedSegs.push(...tailSegs);
      }

      hrA.segments = combinedSegs;
      rebuildHandRouteFlattened(hrA);
      state.handRoutes = state.handRoutes.filter(r => r.id !== hrB.id);
      return;
    }

    // ケースB：同一の既存手書きチェーンに対する途中差し替え / 末尾延長 / 先頭接続
    const targetHr = bestStartMatch ? bestStartMatch.hr : bestEndMatch.hr;
    const hitS = bestStartMatch && bestStartMatch.hr.id === targetHr.id ? bestStartMatch.hit : null;
    const hitE = bestEndMatch && bestEndMatch.hr.id === targetHr.id ? bestEndMatch.hit : null;

    if (hitS && hitE) {
      const isForward = hitS.globalPos <= hitE.globalPos;
      const firstHit = isForward ? hitS : hitE;
      const secondHit = isForward ? hitE : hitS;
      const orderedPts = isForward ? newSeg.latlngs : [...newSeg.latlngs].reverse();
      const midSeg = { id: newSeg.id, mode: modeUsed, latlngs: orderedPts };

      const headSegs = sliceSegmentsBefore(targetHr.segments, firstHit);
      const tailSegs = sliceSegmentsAfter(targetHr.segments, secondHit);

      const nextSegs = [...headSegs];
      if (headSegs.length > 0) {
        const lastHead = headSegs[headSegs.length - 1];
        const headEndPt = lastHead.latlngs[lastHead.latlngs.length - 1];
        const b1 = await buildBridgeSegmentIfNeeded(headEndPt, midSeg.latlngs[0], lastHead.mode, modeUsed, modeUsed);
        if (b1) nextSegs.push(b1);
      } else {
        const b1 = await buildBridgeSegmentIfNeeded(firstHit.projLatLng, midSeg.latlngs[0], targetHr.segments[firstHit.sIdx].mode, modeUsed, modeUsed);
        if (b1) nextSegs.push(b1);
      }

      nextSegs.push(midSeg);

      const midEndPt = midSeg.latlngs[midSeg.latlngs.length - 1];
      if (tailSegs.length > 0) {
        const firstTail = tailSegs[0];
        const b2 = await buildBridgeSegmentIfNeeded(midEndPt, firstTail.latlngs[0], modeUsed, firstTail.mode, firstTail.mode);
        if (b2) nextSegs.push(b2);
        nextSegs.push(...tailSegs);
      }

      targetHr.segments = nextSegs;
      rebuildHandRouteFlattened(targetHr);
      return;
    }

    if (hitS && !hitE) {
      const headSegs = sliceSegmentsBefore(targetHr.segments, hitS);
      const nextSegs = [...headSegs];
      const anchorPt = headSegs.length > 0
        ? headSegs[headSegs.length - 1].latlngs[headSegs[headSegs.length - 1].latlngs.length - 1]
        : hitS.projLatLng;
      const prevMode = headSegs.length > 0 ? headSegs[headSegs.length - 1].mode : targetHr.segments[hitS.sIdx].mode;

      const bridge = await buildBridgeSegmentIfNeeded(anchorPt, newStart, prevMode, modeUsed, modeUsed);
      if (bridge) nextSegs.push(bridge);
      nextSegs.push(newSeg);

      targetHr.segments = nextSegs;
      rebuildHandRouteFlattened(targetHr);
      return;
    }

    if (!hitS && hitE) {
      const tailSegs = sliceSegmentsAfter(targetHr.segments, hitE);
      const nextSegs = [newSeg];
      const anchorPt = tailSegs.length > 0 ? tailSegs[0].latlngs[0] : hitE.projLatLng;
      const nextMode = tailSegs.length > 0 ? tailSegs[0].mode : targetHr.segments[hitE.sIdx].mode;

      const bridge = await buildBridgeSegmentIfNeeded(newEnd, anchorPt, modeUsed, nextMode, nextMode);
      if (bridge) nextSegs.push(bridge);
      nextSegs.push(...tailSegs);

      targetHr.segments = nextSegs;
      rebuildHandRouteFlattened(targetHr);
    }
  }

  async function finishStroke() {
    if (!isDrawing) return;
    isDrawing = false;
    const modeUsed = normalizeMode(drawMode);
    const pointsCopy = [...rawPixelPoints];
    const currentZoom = map.getZoom();
    cancelInteractiveMode();

    if (pointsCopy.length < 4) return;

    const sampledRaw = [];
    let lastPx = null;
    for (let i = 0; i < pointsCopy.length; i++) {
      const pt = pointsCopy[i];
      if (!lastPx || Math.hypot(pt.x - lastPx.x, pt.y - lastPx.y) >= 14 || i === pointsCopy.length - 1) {
        const ll = map.containerPointToLatLng([pt.x, pt.y]);
        sampledRaw.push([Number(ll.lat.toFixed(6)), Number(ll.lng.toFixed(6))]);
        lastPx = pt;
      }
    }

    const spinner = document.getElementById('routing-spinner');
    if (spinner) {
      spinner.textContent =
        modeUsed === 'major_hwy'
          ? '⏳ 高速道路・ICへ優先吸着中...'
          : modeUsed === 'major_no_hwy'
            ? '⏳ 国道・幹線道路へ吸着中...'
            : '⏳ 解禁モードで道路へ吸着中...';
      spinner.style.display = 'block';
    }

    try {
      if (currentScreen === 3) {
        const pos = Nav.getCurrentPos();
        if (pos) {
          state.start.lat = Number(pos.lat.toFixed(6));
          state.start.lng = Number(pos.lng.toFixed(6));
          state.start.name = '現在地（走行中更新）';
          state.start.resolvedName = state.start.name;
        }
      }

      const rawLatLngs = orientRawStrokeForward(sampledRaw, currentZoom);
      const useHighways = Boolean(state.options && state.options.useHighways === true);
      const matchRes = await Routing.matchHandStroke(rawLatLngs, modeUsed, useHighways, currentZoom);
      if (!matchRes.ok) {
        alert(matchRes.reason);
        return;
      }

      await mergeOrReplaceHandRoute(modeUsed, rawLatLngs, matchRes.latlngs, currentZoom);

      shouldFitBoundsNextRender = false;
      await renderAllMapElements();
      autoSaveLastRoute();
    } finally {
      if (spinner) spinner.style.display = 'none';
    }
  }

  drawCanvas.addEventListener('touchend', finishStroke);
  drawCanvas.addEventListener('mouseup', finishStroke);

  // --- 交通状況（Googleマップ） / TomTom / JARTIC ---
  function openGoogleMapsTraffic() {
    let lat = state.start.lat;
    let lng = state.start.lng;
    let zoom = 13;

    if (currentScreen !== 1) {
      const c = map.getCenter();
      lat = Number(c.lat.toFixed(6));
      lng = Number(c.lng.toFixed(6));
      zoom = Math.max(3, Math.min(20, Math.round(map.getZoom())));
    } else if (state.autoRouteLatLngs && state.autoRouteLatLngs.length >= 2) {
      const b = L.latLngBounds(state.autoRouteLatLngs);
      const c = b.getCenter();
      lat = Number(c.lat.toFixed(6));
      lng = Number(c.lng.toFixed(6));
      zoom = 12;
    }

    const url = `https://www.google.com/maps/@?api=1&map_action=map&center=${lat},${lng}&zoom=${zoom}&layer=traffic`;
    openExternalUrl(url, false);
  }

  function setTomTomLayerEnabled(enabled) {
    if (trafficOverlayLayer) {
      map.removeLayer(trafficOverlayLayer);
      trafficOverlayLayer = null;
    }
    const apiKey = (localStorage.getItem('tomtom_api_key') || '').trim();
    if (enabled && apiKey) {
      trafficOverlayLayer = L.tileLayer(
        `https://api.tomtom.com/maps/orbis/traffic/tile/flow/{z}/{x}/{y}.png?apiVersion=1&key=${encodeURIComponent(apiKey)}&style=light`,
        { opacity: 0.4, maxZoom: 19 }
      ).addTo(map);
      trafficLayerOn = true;
    } else {
      trafficLayerOn = false;
    }
    const btn = document.getElementById('btn-tomtom-toggle');
    if (btn) btn.classList.toggle('active', trafficLayerOn);
  }

  let tomtomLongPressTriggered = false;
  let tomtomPressTimer = null;
  const tomtomBtnEl = document.getElementById('btn-tomtom-toggle');
  if (tomtomBtnEl) {
    const startPress = () => {
      tomtomLongPressTriggered = false;
      tomtomPressTimer = setTimeout(() => {
        tomtomLongPressTriggered = true;
        openTomTomModal();
      }, 650);
    };
    const cancelPress = () => {
      if (tomtomPressTimer) {
        clearTimeout(tomtomPressTimer);
        tomtomPressTimer = null;
      }
    };
    tomtomBtnEl.addEventListener('touchstart', startPress, { passive: true });
    tomtomBtnEl.addEventListener('mousedown', startPress);
    tomtomBtnEl.addEventListener('touchend', cancelPress);
    tomtomBtnEl.addEventListener('touchmove', cancelPress);
    tomtomBtnEl.addEventListener('mouseup', cancelPress);
    tomtomBtnEl.addEventListener('mouseleave', cancelPress);
  }

  function handleTomTomButton() {
    if (tomtomLongPressTriggered) {
      tomtomLongPressTriggered = false;
      return;
    }
    const apiKey = (localStorage.getItem('tomtom_api_key') || '').trim();
    if (!apiKey) {
      openTomTomModal();
      return;
    }
    setTomTomLayerEnabled(!trafficLayerOn);
  }

  function openTomTomModal() {
    const saved = (localStorage.getItem('tomtom_api_key') || '').trim();
    document.getElementById('tomtom-key-input').value = saved;
    const delBtn = document.getElementById('btn-delete-tomtom-key');
    if (delBtn) delBtn.style.display = saved ? 'inline-block' : 'none';
    document.getElementById('tomtom-modal').style.display = 'flex';
  }
  function closeTomTomModal() { document.getElementById('tomtom-modal').style.display = 'none'; }
  function saveTomTomKey() {
    const key = document.getElementById('tomtom-key-input').value.trim();
    if (key) {
      localStorage.setItem('tomtom_api_key', key);
      closeTomTomModal();
      if (currentScreen !== 1) {
        setTomTomLayerEnabled(true);
      }
    } else {
      localStorage.removeItem('tomtom_api_key');
      setTomTomLayerEnabled(false);
      closeTomTomModal();
    }
  }
  function deleteTomTomKey() {
    localStorage.removeItem('tomtom_api_key');
    document.getElementById('tomtom-key-input').value = '';
    setTomTomLayerEnabled(false);
    closeTomTomModal();
  }
  function openJartic() {
    openExternalUrl('https://www.jartic.or.jp/', false);
  }

  // --- ナビ開始・終了 ---
  async function startNavigation() {
    if (isComputingRoute) return;
    closeRadiusPopup();
    circleLayerGroup.clearLayers();
    goToScreen(3);
    await Nav.start(state.start);
  }

  function stopNavigation() {
    Nav.stop();
    const app = document.getElementById('app');
    const panel = document.getElementById('test-sim-container');
    if (app) app.classList.remove('sim-bar-open');
    if (panel) panel.classList.remove('open');
    goToScreen(2);
  }

  function toggleTestSimBar() {
    const panel = document.getElementById('test-sim-container');
    const app = document.getElementById('app');
    if (panel) {
      const isOpen = panel.classList.toggle('open');
      if (app) app.classList.toggle('sim-bar-open', isOpen);
    }
  }

  // --- 初期化 ---
  document.getElementById('input-start-name').addEventListener('change', (e) => {
    state.start.name = e.target.value;
    autoSaveLastRoute();
  });
  document.getElementById('input-start-name').addEventListener('keydown', (e) => {
    if (e.key === 'Enter') confirmAndGoToScreen2();
  });
  document.getElementById('input-dest-name').addEventListener('change', (e) => {
    state.dest.name = e.target.value;
    autoSaveLastRoute();
  });
  document.getElementById('input-dest-name').addEventListener('keydown', (e) => {
    if (e.key === 'Enter') confirmAndGoToScreen2();
  });

  renderScreen1Lists();
  setCurrentLocationAsStart(true);

  return {
    goToScreen,
    confirmAndGoToScreen2,
    openExternalUrl,
    restoreLastRoute,
    handleMemorySlotTap,
    closeMemoryModal,
    saveMemoryFromModal,
    loadMemoryFromModal,
    setCurrentLocationAsStart,
    resetAllInputs,
    pickPointOnMap,
    addWaypointFromScreen1,
    removeWaypoint,
    removeSelectedWaypointFromPopup,
    onOptionChanged,
    toggleMapWaypointClick,
    quickAddWaypointInNav,
    openRadiusPopup,
    closeRadiusPopup,
    onRadiusSliderChange,
    openDrawModeModal,
    clearAllHandRoutes,
    closeDrawModeModal,
    confirmStartDraw,
    cancelInteractiveMode,
    openGoogleMapsTraffic,
    handleTomTomButton,
    openTomTomModal,
    closeTomTomModal,
    saveTomTomKey,
    deleteTomTomKey,
    openJartic,
    startNavigation,
    stopNavigation,
    toggleTestSimBar,
    redrawRoutePolylineOnly,
    getState: () => state,
    getMapContext: () => ({
      map,
      carLayerGroup,
      currentScreen,
      isDrawingMode: !!drawMode
    })
  };
})();