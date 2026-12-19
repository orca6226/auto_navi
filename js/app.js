/**
 * app.js
 * アプリ全体の状態管理、画面①〜④制御、Leaflet描画、手書きキャンバス、既存手書き線の自動分断・差し替え修正、LocalStorage保存
 */
window.App = (() => {
  const FEATURE_FLAGS = {
    enableUnlockCircles: false // 将来復活させる場合は true に変更
  };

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
      name: '',
      resolvedName: '',
      lat: null,
      lng: null,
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
  let pickOriginScreen = 1;
  let selectedCirclePointId = null;
  let trafficLayerOn = false;
  let trafficOverlayLayer = null;
  let activeMemorySlot = 1;
  let sliderDebounceTimer = null;
  let shouldFitBoundsNextRender = true;
  let isComputingRoute = false;
  let isResolvingScreen1 = false;
  let isRouteDirty = false;
  let routeCalcGeneration = 0;
  let uidSeq = 0;
  function nextUid(prefix) {
    uidSeq = (uidSeq + 1) % 1000000;
    return `${prefix}_${Date.now()}_${uidSeq}`;
  }
  const lastSearchedQueryByTarget = {};

  // --- 手書きモード・範囲修正モード・保留キュー状態 ---
  let drawOriginScreen = 'screen2';
  let drawMode = null;
  let drawSubMode = null; // 'draw' | 'erase' | 'inspect' | null
  let pendingDraftStrokes = []; // { id, mode, rawLatLngs, zoom }
  let showAnchorMarkers = false;
  let isCommittingDrawChanges = false;
  let isReversingMemory = false;
  let isDrawing = false;
  let rawPixelPoints = [];
  let isRectEraseMode = false;
  let rectStartPx = null;
  let rectEndPx = null;

  // --- Leaflet 初期化（手書き線を自動ルートより常に前面へ固定する専用ペイン構成） ---
  const map = L.map('map', { zoomControl: false, tap: true }).setView(DEFAULT_CENTER, 12);
  map.createPane('autoRoutePane');
  map.getPane('autoRoutePane').style.zIndex = '410';
  map.createPane('handRoutePane');
  map.getPane('handRoutePane').style.zIndex = '430';
  map.createPane('draftPane');
  map.getPane('draftPane').style.zIndex = '445';
  map.createPane('anchorMarkerPane');
  map.getPane('anchorMarkerPane').style.zIndex = '620';

  L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png', {
    attribution: '&copy; <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener">OpenStreetMap</a> contributors',
    maxNativeZoom: 19,
    maxZoom: 19,
    className: 'monochrome-tiles'
  }).addTo(map);

  const circleLayerGroup = L.layerGroup().addTo(map);
  const markerLayerGroup = L.layerGroup().addTo(map);
  const autoRouteLayerGroup = L.layerGroup().addTo(map);
  const handRouteLayerGroup = L.layerGroup().addTo(map);
  const draftLayerGroup = L.layerGroup().addTo(map);
  const anchorMarkerLayerGroup = L.layerGroup().addTo(map);
  const carLayerGroup = L.layerGroup().addTo(map);

  function normalizeMode(rawMode) {
    return Routing.normalizeHandMode ? Routing.normalizeHandMode(rawMode) : (
      rawMode === 'major_hwy' ? 'major_hwy' : (rawMode === 'unlock' || rawMode === 'free' ? 'unlock' : 'major_no_hwy')
    );
  }

  function getHandModeLabel(mode) {
    const m = normalizeMode(mode);
    if (m === 'major_hwy') return '高速限定';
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

  function normalizeSegmentAnchors(anchors, rawMode, { resetPending = false, resetPendingReverse = false } = {}) {
    const mode = normalizeMode(rawMode);
    if (mode !== 'major_hwy' && mode !== 'major_no_hwy') return [];
    if (!Array.isArray(anchors)) return [];
    const shouldReset = Boolean(resetPending || resetPendingReverse);
    const out = [];
    for (const a of anchors) {
      if (!a) continue;
      const lat = Number(a.lat);
      const lng = Number(a.lng);
      const heading = Number.isFinite(Number(a.heading)) ? Number(a.heading) : 0;
      if (!Number.isFinite(lat) || !Number.isFinite(lng)) continue;
      const pRev = shouldReset ? false : Boolean(a.pendingReverse);
      const pResnap = shouldReset ? false : Boolean(pRev || a.pendingResnap);
      out.push({
        lat: Number(lat.toFixed(6)),
        lng: Number(lng.toFixed(6)),
        heading: ((heading % 360) + 360) % 360,
        highway: a.highway || '',
        snapped: Boolean(a.snapped),
        isFiller: Boolean(a.isFiller),
        pendingReverse: pRev,
        pendingResnap: pResnap
      });
    }
    return out;
  }

  function mergeAnchorsForSameMode(prevAnchors, nextAnchors, mode, { resetPending = false, resetPendingReverse = false } = {}) {
    const shouldReset = Boolean(resetPending || resetPendingReverse);
    const aList = normalizeSegmentAnchors(prevAnchors, mode, { resetPending: shouldReset });
    const bList = normalizeSegmentAnchors(nextAnchors, mode, { resetPending: shouldReset });
    if (aList.length === 0) return bList;
    if (bList.length === 0) return aList;
    const lastA = aList[aList.length - 1];
    const firstB = bList[0];
    if (Routing.haversineMeters(lastA.lat, lastA.lng, firstB.lat, firstB.lng) <= 45) {
      const mergedRev = shouldReset ? false : Boolean(lastA.pendingReverse || firstB.pendingReverse);
      const mergedResnap = shouldReset ? false : Boolean(mergedRev || lastA.pendingResnap || firstB.pendingResnap);
      const mergedBoundary = {
        ...lastA,
        pendingReverse: mergedRev,
        pendingResnap: mergedResnap
      };
      return [...aList.slice(0, -1), mergedBoundary, ...bList.slice(1)];
    }
    return [...aList, ...bList];
  }

  // 手書きルートオブジェクトの正規化（旧 mode:'major'/'free' 互換 ＆ 区間別 segments・anchors・pending状態 構造の維持）
  function rebuildHandRouteFlattened(hr, { resetPending = false, resetPendingReverse = false } = {}) {
    if (!hr) return null;
    const shouldReset = Boolean(resetPending || resetPendingReverse);
    const rawSegs = Array.isArray(hr.segments) && hr.segments.length > 0
      ? hr.segments
      : (Array.isArray(hr.latlngs) && hr.latlngs.length >= 2
          ? [{
              id: (hr.id || 'hr') + '_s0',
              mode: hr.mode,
              latlngs: hr.latlngs,
              anchors: hr.anchors,
              pendingReverse: hr.pendingReverse,
              pendingResnap: hr.pendingResnap
            }]
          : []);

    const cleanedSegs = [];
    for (let i = 0; i < rawSegs.length; i++) {
      const s = rawSegs[i];
      if (!s) continue;
      const mode = normalizeMode(s.mode);
      const pts = cleanPolylineCoords(s.latlngs, 1.5);
      if (pts.length < 2) continue;

      const rawAnchors = normalizeSegmentAnchors(s.anchors, mode, { resetPending: shouldReset });
      const segRev = shouldReset
        ? false
        : Boolean(s.pendingReverse || rawAnchors.some(a => a.pendingReverse));
      const segResnap = shouldReset
        ? false
        : Boolean(segRev || s.pendingResnap || rawAnchors.some(a => a.pendingResnap));
      const segAnchors = rawAnchors.map(a => ({
        ...a,
        pendingReverse: segRev,
        pendingResnap: segResnap
      }));

      // 隣接区間との端点座標を完全一致させて見た目の隙間をゼロにする
      if (cleanedSegs.length > 0) {
        const prevSeg = cleanedSegs[cleanedSegs.length - 1];
        const prevEnd = prevSeg.latlngs[prevSeg.latlngs.length - 1];
        if (Routing.haversineMeters(prevEnd[0], prevEnd[1], pts[0][0], pts[0][1]) <= 25) {
          pts[0] = [prevEnd[0], prevEnd[1]];
        }
        // 同一モードが連続する場合は1つのセグメントへ綺麗に統合（アンカー配列・予約状態もセグメント単位で統一）
        if (prevSeg.mode === mode && Routing.haversineMeters(prevEnd[0], prevEnd[1], pts[0][0], pts[0][1]) <= 25) {
          const prevIsBridge = typeof prevSeg.id === 'string' && prevSeg.id.startsWith('seg_bridge_');
          const currIsBridge = typeof s.id === 'string' && s.id.startsWith('seg_bridge_');
          if (prevIsBridge && !currIsBridge) {
            prevSeg.id = s.id || nextUid('seg');
          }
          const unifiedRev = shouldReset ? false : Boolean(prevSeg.pendingReverse || segRev);
          const unifiedResnap = shouldReset ? false : Boolean(unifiedRev || prevSeg.pendingResnap || segResnap);
          prevSeg.latlngs = cleanPolylineCoords([...prevSeg.latlngs, ...pts.slice(1)], 1.5);
          prevSeg.pendingReverse = unifiedRev;
          prevSeg.pendingResnap = unifiedResnap;
          prevSeg.anchors = mergeAnchorsForSameMode(prevSeg.anchors, segAnchors, mode, { resetPending: shouldReset })
            .map(a => ({ ...a, pendingReverse: unifiedRev, pendingResnap: unifiedResnap }));
          continue;
        }
      }

      cleanedSegs.push({
        id: s.id || nextUid('seg'),
        mode,
        latlngs: pts,
        anchors: segAnchors,
        pendingReverse: segRev,
        pendingResnap: segResnap
      });
    }

    if (cleanedSegs.length === 0) return null;

    const flat = [];
    cleanedSegs.forEach((seg, idx) => {
      if (idx === 0) flat.push(...seg.latlngs);
      else flat.push(...seg.latlngs.slice(1));
    });

    hr.id = hr.id || nextUid('hr');
    hr.segments = cleanedSegs;
    hr.latlngs = flat;
    hr.mode = cleanedSegs[0].mode;
    return hr;
  }

  function normalizeAllHandRoutes(opts = {}) {
    if (!Array.isArray(state.handRoutes)) {
      state.handRoutes = [];
      return;
    }
    state.handRoutes = state.handRoutes
      .map(hr => rebuildHandRouteFlattened(hr, opts))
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

  function hasValidCoords(pt) {
    return Boolean(
      pt &&
      typeof pt.lat === 'number' &&
      typeof pt.lng === 'number' &&
      Number.isFinite(pt.lat) &&
      Number.isFinite(pt.lng)
    );
  }

  function getValidAllPoints() {
    return [state.start, ...state.waypoints, state.dest].filter(hasValidCoords);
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
    const prevScreen = currentScreen;
    currentScreen = num;
    if (num !== 3) {
      closeNavMenu();
    }
    const app = document.getElementById('app');

    // 既に画面③の場合は heading-up クラスや回転を維持（走行デモ開始時のLeafletサイズズレ防止）
    if (prevScreen === 3 && num === 3) {
      app.classList.remove('nav-yellow');
      return;
    }

    const isNavScreenTransition = (prevScreen === 3 || prevScreen === 4) && (num === 3 || num === 4);
    app.classList.remove('mode-screen-1', 'mode-screen-2', 'mode-screen-3', 'mode-screen-4', 'nav-yellow');
    if (num === 4 || !isNavScreenTransition) {
      app.classList.remove('nav-green', 'nav-crossing-orange');
    }
    if (!isNavScreenTransition) {
      app.classList.remove('heading-up');
    }
    app.classList.add(`mode-screen-${num}`);

    const wrap = document.getElementById('map-rotate-wrap');
    if (wrap && num !== 3 && num !== 4) {
      wrap.style.transform = 'rotate(0deg)';
    }
    if (num !== 3 && num !== 4 && !drawMode && map && map.dragging) {
      map.dragging.enable();
    }

    // ナビ画面（③・④）では解禁エリア円・スライダー・向きマークを確実に非表示にする
    if (num !== 2) {
      circleLayerGroup.clearLayers();
      anchorMarkerLayerGroup.clearLayers();
      closeRadiusPopup();
    }
    if (num === 3 || num === 4) {
      showAnchorMarkers = false;
    }

    if (num === 1) {
      cancelInteractiveMode(false);
      renderScreen1Lists();
    } else if (!isNavScreenTransition) {
      const allPoints = getValidAllPoints();
      drawCirclesAndMarkersOnly(allPoints);
      drawHandRoutesOnly();

      setTimeout(() => {
        map.invalidateSize({ animate: false });
        if (num === 2 && !skipAutoRender) {
          shouldFitBoundsNextRender = true;
          renderAllMapElements();
        } else if (num === 2) {
          updateScreen2ActionButton();
        } else if ((num === 3 || num === 4) && window.Nav && typeof window.Nav.refreshDisplay === 'function') {
          window.Nav.refreshDisplay();
        }
      }, 60);
    }
  }

  // --- 画面① スリムリスト＆入力確定時検索候補プルダウン ---
  function getDropdownEl(targetId) {
    if (targetId === 'start') return document.getElementById('dropdown-start');
    if (targetId === 'dest') return document.getElementById('dropdown-dest');
    return document.getElementById(`dropdown-wp-${targetId}`);
  }

  function getInputEl(targetId) {
    if (targetId === 'start') return document.getElementById('input-start-name');
    if (targetId === 'dest') return document.getElementById('input-dest-name');
    return document.getElementById(`input-wp-${targetId}`);
  }

  function closeSearchDropdown(targetId) {
    if (targetId) {
      const el = getDropdownEl(targetId);
      if (el) {
        el.style.display = 'none';
        el.innerHTML = '';
      }
      return;
    }
    document.querySelectorAll('.search-dropdown').forEach(el => {
      el.style.display = 'none';
      el.innerHTML = '';
    });
  }

  function formatDistanceShort(meters) {
    if (!Number.isFinite(meters)) return '';
    if (meters >= 1000) return `約${(meters / 1000).toFixed(1)}km`;
    return `約${Math.max(10, Math.round(meters / 10) * 10)}m`;
  }

  async function triggerInlinePlaceSearch(targetId, rawVal) {
    const pt = findPointById(targetId);
    if (!pt) return;
    const text = (rawVal || '').trim();
    pt.name = text;

    if (!text) {
      pt.resolvedName = '';
      if (pt.type === 'dest') {
        pt.lat = null;
        pt.lng = null;
      }
      lastSearchedQueryByTarget[targetId] = '';
      closeSearchDropdown(targetId);
      autoSaveLastRoute();
      return;
    }

    if (pt.resolvedName === text && hasValidCoords(pt)) {
      closeSearchDropdown(targetId);
      return;
    }
    if (pt === state.start && text.startsWith('現在地') && hasValidCoords(pt)) {
      pt.resolvedName = text;
      closeSearchDropdown(targetId);
      return;
    }
    if (lastSearchedQueryByTarget[targetId] === text) {
      return;
    }
    lastSearchedQueryByTarget[targetId] = text;

    const dd = getDropdownEl(targetId);
    if (dd) {
      dd.innerHTML = '<div class="search-dropdown-head"><span>候補を検索中...</span></div>';
      dd.style.display = 'block';
    }

    const candidates = await Routing.searchPlaces(text);
    // 検索中に文字が書き換えられていれば古い結果を捨てる
    const curInput = getInputEl(targetId);
    if (curInput && curInput.value.trim() !== text) return;

    if (!candidates || candidates.length === 0) {
      if (dd) {
        dd.innerHTML = `
          <div class="search-dropdown-head">
            <span>候補が見つかりませんでした</span>
            <button type="button" class="search-dropdown-close" onclick="App.closeSearchDropdown('${targetId}')">✕</button>
          </div>
        `;
        dd.style.display = 'block';
      }
      return;
    }

    // 現在地（出発地座標、未確定時はデフォルト中心）から近い順にソート
    const refLat = hasValidCoords(state.start) ? state.start.lat : DEFAULT_CENTER[0];
    const refLng = hasValidCoords(state.start) ? state.start.lng : DEFAULT_CENTER[1];
    const sorted = candidates
      .map(c => ({
        ...c,
        distM: Routing.haversineMeters(refLat, refLng, c.lat, c.lng)
      }))
      .sort((a, b) => a.distM - b.distM);

    // 候補が1件のみならそのまま確定
    if (sorted.length === 1) {
      const only = sorted[0];
      pt.lat = only.lat;
      pt.lng = only.lng;
      pt.name = only.title || text;
      pt.resolvedName = pt.name;
      if (curInput) curInput.value = pt.name;
      lastSearchedQueryByTarget[targetId] = pt.name;
      closeSearchDropdown(targetId);
      autoSaveLastRoute();
      return;
    }

    // 複数件ヒット時は直下にプルダウン表示（上が近い順）
    if (!dd) return;
    dd.innerHTML = '';
    const head = document.createElement('div');
    head.className = 'search-dropdown-head';
    head.innerHTML = `
      <span>近い順に候補を表示（${sorted.length}件）</span>
      <button type="button" class="search-dropdown-close">✕</button>
    `;
    head.querySelector('.search-dropdown-close').addEventListener('click', () => closeSearchDropdown(targetId));
    dd.appendChild(head);

    const list = document.createElement('div');
    list.className = 'search-dropdown-list';
    sorted.forEach(item => {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'search-dropdown-item';
      btn.innerHTML = `
        <div class="search-dropdown-title-row">
          <span class="search-dropdown-title">${escapeHtml(item.title)}</span>
          <span class="search-dropdown-dist">${escapeHtml(formatDistanceShort(item.distM))}</span>
        </div>
        <div class="search-dropdown-sub">${escapeHtml(item.subtitle || '')}</div>
      `;
      btn.addEventListener('click', () => {
        pt.lat = item.lat;
        pt.lng = item.lng;
        pt.name = item.title;
        pt.resolvedName = item.title;
        const inp = getInputEl(targetId);
        if (inp) inp.value = item.title;
        lastSearchedQueryByTarget[targetId] = item.title;
        closeSearchDropdown(targetId);
        autoSaveLastRoute();
      });
      list.appendChild(btn);
    });
    dd.appendChild(list);
    dd.style.display = 'block';
  }

  function renderScreen1Lists() {
    document.getElementById('input-start-name').value = state.start.name || '';
    document.getElementById('input-dest-name').value = state.dest.name || '';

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
        <div id="dropdown-wp-${wp.id}" class="search-dropdown" style="display:none;"></div>
      `;
      wpContainer.appendChild(card);

      const inputEl = card.querySelector(`#input-wp-${wp.id}`);
      inputEl.addEventListener('change', (e) => {
        updateWaypointName(wp.id, e.target.value);
        triggerInlinePlaceSearch(wp.id, e.target.value);
      });
      inputEl.addEventListener('keydown', (e) => {
        if (e.key === 'Enter') {
          e.preventDefault();
          updateWaypointName(wp.id, e.target.value);
          triggerInlinePlaceSearch(wp.id, e.target.value);
        }
      });
    });

    updateMemoryBadges();
  }

  function findPointById(targetId) {
    if (targetId === 'start') return state.start;
    if (targetId === 'dest') return state.dest;
    return state.waypoints.find(w => w.id === targetId) || null;
  }

  async function resolveUnconfirmedPointsFromInputs() {
    closeSearchDropdown();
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

    const refLat = hasValidCoords(state.start) ? state.start.lat : DEFAULT_CENTER[0];
    const refLng = hasValidCoords(state.start) ? state.start.lng : DEFAULT_CENTER[1];

    for (const item of targets) {
      if (!item.text) {
        alert(`${item.label}を入力するか、「🗺️ 地図指定」で位置を決めてください。`);
        return false;
      }
      if (item.pt.resolvedName === item.text && hasValidCoords(item.pt)) {
        continue;
      }
      if (item.pt === state.start && item.text.startsWith('現在地') && hasValidCoords(item.pt)) {
        item.pt.resolvedName = item.text;
        continue;
      }
      const candidates = await Routing.searchPlaces(item.text);
      if (!candidates || candidates.length === 0) {
        alert(`「${item.text}」（${item.label}）の場所が見つかりませんでした。地名を少し変えるか、「🗺️ 地図指定」をお試しください。`);
        return false;
      }
      // 現在地から最も近い候補を採用
      const sorted = candidates
        .map(c => ({ ...c, distM: Routing.haversineMeters(refLat, refLng, c.lat, c.lng) }))
        .sort((a, b) => a.distM - b.distM);
      const top = sorted[0];
      item.pt.lat = top.lat;
      item.pt.lng = top.lng;
      item.pt.name = item.text;
      item.pt.resolvedName = item.text;
    }

    if (!hasValidCoords(state.start) || !hasValidCoords(state.dest)) {
      alert('出発地または目的地の位置が未設定です。住所を入力するか「🗺️ 地図指定」をお使いください。');
      return false;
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
    closeSearchDropdown();
    pickOriginScreen = currentScreen;
    pickMapTarget = targetId;
    addWpOnMapClick = false;
    navAddWpOnMapClick = false;
    isRectEraseMode = false;
    drawMode = null;

    // 地図指定時は自動ルート計算を走らせず、解禁エリア円を一時非表示でマップ表示
    goToScreen(2, true);

    const pt = findPointById(targetId);
    const label = pt && pt.name ? pt.name : (targetId === 'dest' ? '目的地' : (targetId === 'start' ? '出発地' : '経由地'));
    drawSubMode = null;
    updateDrawBannerState();
    document.getElementById('draw-mode-text').textContent = `地図をタップして「${label}」の位置を指定`;
    document.getElementById('draw-banner').style.display = 'flex';

    setTimeout(() => {
      map.invalidateSize();
      if (hasValidCoords(pt)) {
        map.setView([pt.lat, pt.lng], Math.max(12, map.getZoom()));
      } else if (hasValidCoords(state.start)) {
        map.setView([state.start.lat, state.start.lng], 12);
      } else {
        map.setView(DEFAULT_CENTER, 12);
      }
    }, 70);
  }

  function addWaypointFromScreen1() {
    const idx = state.waypoints.length + 1;
    let lat = DEFAULT_CENTER[0];
    let lng = DEFAULT_CENTER[1];
    if (hasValidCoords(state.start) && hasValidCoords(state.dest)) {
      const ratio = Math.min(0.8, 0.25 * idx);
      lat = Number((state.start.lat + (state.dest.lat - state.start.lat) * ratio).toFixed(6));
      lng = Number((state.start.lng + (state.dest.lng - state.start.lng) * ratio).toFixed(6));
    } else if (hasValidCoords(state.start)) {
      lat = Number((state.start.lat + 0.005 * idx).toFixed(6));
      lng = Number((state.start.lng + 0.005 * idx).toFixed(6));
    }
    state.waypoints.push({
      id: 'wp_' + Date.now(),
      type: 'waypoint',
      name: '',
      resolvedName: '',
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
    if (currentScreen === 2) {
      drawCirclesAndMarkersOnly(getValidAllPoints());
      markRouteNeedsRecalc({ checkConnections: true });
    } else if (currentScreen === 3) {
      renderAllMapElements();
    }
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
      lat: null,
      lng: null,
      radius: 1000,
      connected: true,
      nearestMajorPoint: null
    };
    isRouteDirty = false;
    showAnchorMarkers = false;
    pendingDraftStrokes = [];
    closeSearchDropdown();
    handRouteLayerGroup.clearLayers();
    draftLayerGroup.clearLayers();
    anchorMarkerLayerGroup.clearLayers();
    renderScreen1Lists();
    setCurrentLocationAsStart(false);
    autoSaveLastRoute();
  }

  // --- メモリ1〜3 & 復元（LocalStorage） ---
  function serializeStateForSave() {
    const cleanHandRoutes = (state.handRoutes || []).map(hr => ({
      ...hr,
      segments: Array.isArray(hr.segments)
        ? hr.segments.map(seg => ({
            ...seg,
            pendingReverse: false,
            pendingResnap: false,
            anchors: normalizeSegmentAnchors(seg.anchors, seg.mode, { resetPending: true })
          }))
        : undefined
    }));
    return JSON.stringify({
      start: state.start,
      waypoints: state.waypoints,
      dest: state.dest,
      handRoutes: cleanHandRoutes,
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
    normalizeAllHandRoutes({ resetPending: true });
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
    if (isReversingMemory) return;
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

  function extractFallbackAnchorsFromPolyline(pts, rawMode) {
    const mode = normalizeMode(rawMode);
    if (!Array.isArray(pts) || pts.length < 2) return [];
    const extracted = Routing.extractMinimalHandAnchors
      ? Routing.extractMinimalHandAnchors(pts, mode, 13)
      : [];
    if (Array.isArray(extracted) && extracted.length >= 2) {
      return extracted.map(a => ({
        lat: Number(Number(a.lat).toFixed(6)),
        lng: Number(Number(a.lng).toFixed(6)),
        heading: Number.isFinite(Number(a.bearing)) ? Number(a.bearing) : 0,
        highway: mode === 'major_hwy' ? 'motorway' : 'primary',
        snapped: true,
        isFiller: Boolean(a.isFiller),
        pendingReverse: false,
        pendingResnap: false
      }));
    }
    const p0 = pts[0];
    const pLast = pts[pts.length - 1];
    const h = Routing.bearingDeg(p0[0], p0[1], pLast[0], pLast[1]);
    return [
      {
        lat: Number(p0[0].toFixed(6)),
        lng: Number(p0[1].toFixed(6)),
        heading: h,
        highway: mode === 'major_hwy' ? 'motorway' : 'primary',
        snapped: true,
        isFiller: false,
        pendingReverse: false,
        pendingResnap: false
      },
      {
        lat: Number(pLast[0].toFixed(6)),
        lng: Number(pLast[1].toFixed(6)),
        heading: h,
        highway: mode === 'major_hwy' ? 'motorway' : 'primary',
        snapped: true,
        isFiller: false,
        pendingReverse: false,
        pendingResnap: false
      }
    ];
  }

  async function loadReversedMemoryFromModal() {
    if (isReversingMemory) return;
    const slot = activeMemorySlot;
    const raw = getMemoryRaw(slot);
    if (!raw) {
      alert(`メモリ${slot} にはまだルートが保存されていません。`);
      return;
    }

    let parsed;
    try {
      parsed = JSON.parse(raw);
    } catch (e) {
      alert('メモリデータの読み込みに失敗しました。');
      return;
    }
    if (!parsed || !parsed.start || !parsed.dest) {
      alert('メモリデータの形式が不正です。');
      return;
    }

    const revBtn = document.getElementById('btn-load-rev-memory');
    const modalButtons = document.querySelectorAll('#memory-slot-modal button');
    const origBtnHtml = revBtn ? revBtn.innerHTML : '';
    isReversingMemory = true;
    modalButtons.forEach(b => { b.disabled = true; });
    if (revBtn) revBtn.textContent = '⏳ 帰りルートへ変換中...';

    try {
      const oldStart = parsed.start;
      const oldDest = parsed.dest;
      const options = parsed.options || { useHighways: false };
      const useHighways = Boolean(options.useHighways === true);

      let newDestName = oldStart.name || '';
      let newDestResolved = oldStart.resolvedName || newDestName;
      if (
        String(newDestName).trim().startsWith('現在地') &&
        Number.isFinite(Number(oldStart.lat)) &&
        Number.isFinite(Number(oldStart.lng))
      ) {
        newDestName = `元の出発地 (${Number(oldStart.lat).toFixed(3)}, ${Number(oldStart.lng).toFixed(3)})`;
        newDestResolved = newDestName;
      }

      const nextStart = {
        ...oldDest,
        id: 'start',
        type: 'start',
        name: oldDest.name || '',
        resolvedName: oldDest.resolvedName || oldDest.name || '',
        radius: oldDest.radius || 1000,
        connected: true,
        nearestMajorPoint: null
      };
      const nextDest = {
        ...oldStart,
        id: 'dest',
        type: 'dest',
        name: newDestName,
        resolvedName: newDestResolved,
        radius: oldStart.radius || 1000,
        connected: true,
        nearestMajorPoint: null
      };
      const nextWaypoints = [...(Array.isArray(parsed.waypoints) ? parsed.waypoints : [])]
        .reverse()
        .map(wp => ({
          ...wp,
          type: 'waypoint',
          resolvedName: wp.resolvedName || wp.name || ''
        }));

      const savedHrs = (Array.isArray(parsed.handRoutes) ? parsed.handRoutes : [])
        .map(h => rebuildHandRouteFlattened({ ...h }, { resetPending: true }))
        .filter(Boolean)
        .reverse();

      const convertedHandRoutes = [];
      let anyHandRouteFailed = false;

      for (const hr of savedHrs) {
        const coreSegs = (hr.segments || [])
          .filter(s => !(typeof s.id === 'string' && s.id.startsWith('seg_bridge_')))
          .reverse();
        if (coreSegs.length === 0) continue;

        const convertedCore = [];
        for (const seg of coreSegs) {
          const segMode = normalizeMode(seg.mode);
          const revRawPts = cleanPolylineCoords([...(seg.latlngs || [])].reverse(), 1.5);
          if (revRawPts.length < 2) continue;

          if (segMode === 'major_hwy' || segMode === 'major_no_hwy') {
            const srcAnchors = (Array.isArray(seg.anchors) && seg.anchors.length >= 2)
              ? seg.anchors
              : extractFallbackAnchorsFromPolyline(seg.latlngs, segMode);

            let res = null;
            try {
              res = await Routing.resnapAndRerouteHandAnchors(srcAnchors, segMode, useHighways, 13, {
                reverseDirection: true
              });
            } catch (err) {
              res = null;
            }

            if (res && res.ok && Array.isArray(res.latlngs) && res.latlngs.length >= 2) {
              convertedCore.push({
                id: nextUid('seg'),
                mode: segMode,
                latlngs: cleanPolylineCoords(res.latlngs, 1.5),
                anchors: normalizeSegmentAnchors(res.anchors, segMode, { resetPending: true }),
                pendingReverse: false,
                pendingResnap: false
              });
            } else {
              anyHandRouteFailed = true;
              const fallbackAnchors = extractFallbackAnchorsFromPolyline(revRawPts, segMode).map(a => ({
                ...a,
                pendingReverse: false,
                pendingResnap: true
              }));
              convertedCore.push({
                id: nextUid('seg'),
                mode: segMode,
                latlngs: revRawPts,
                anchors: fallbackAnchors,
                pendingReverse: false,
                pendingResnap: true
              });
            }
          } else {
            let res = null;
            try {
              res = await Routing.matchHandStroke(revRawPts, 'unlock', useHighways, 13);
            } catch (err) {
              res = null;
            }

            if (res && res.ok && Array.isArray(res.latlngs) && res.latlngs.length >= 2) {
              convertedCore.push({
                id: nextUid('seg'),
                mode: 'unlock',
                latlngs: cleanPolylineCoords(res.latlngs, 1.5),
                anchors: [],
                pendingReverse: false,
                pendingResnap: false
              });
            } else {
              anyHandRouteFailed = true;
              convertedCore.push({
                id: nextUid('seg'),
                mode: 'unlock',
                latlngs: revRawPts,
                anchors: [],
                pendingReverse: false,
                pendingResnap: true
              });
            }
          }
        }

        if (convertedCore.length === 0) continue;

        const stitched = [];
        for (let k = 0; k < convertedCore.length; k++) {
          const curr = convertedCore[k];
          if (stitched.length > 0) {
            const prev = stitched[stitched.length - 1];
            const prevEnd = prev.latlngs[prev.latlngs.length - 1];
            const currStart = curr.latlngs[0];
            const gapM = Routing.haversineMeters(prevEnd[0], prevEnd[1], currStart[0], currStart[1]);
            if (gapM > 22 && gapM <= 3500) {
              const bridge = await buildBridgeSegmentIfNeeded(prevEnd, currStart, prev.mode, curr.mode, curr.mode);
              if (bridge) stitched.push(bridge);
            }
          }
          stitched.push(curr);
        }

        const rebuilt = rebuildHandRouteFlattened({
          id: nextUid('hr'),
          segments: stitched
        }, { resetPending: false });
        if (rebuilt) convertedHandRoutes.push(rebuilt);
      }

      clearComputedRouteCache();
      pendingDraftStrokes = [];
      draftLayerGroup.clearLayers();
      state.start = nextStart;
      state.waypoints = nextWaypoints;
      state.dest = nextDest;
      state.handRoutes = convertedHandRoutes;
      state.options = options;
      showAnchorMarkers = anyHandRouteFailed;

      renderScreen1Lists();
      autoSaveLastRoute();
      closeMemoryModal();

      if (anyHandRouteFailed) {
        alert(`メモリ${slot} を逆走（帰りルート）で読み込みました。\n一部手書き区間の自動反転に失敗しました。画面②で矢印マークから調整してください。`);
      } else {
        alert(`メモリ${slot} を逆走（帰りルート）で読み込みました。`);
      }
    } finally {
      isReversingMemory = false;
      modalButtons.forEach(b => { b.disabled = false; });
      if (revBtn) revBtn.innerHTML = origBtnHtml;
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

  function syncUnlockCircleFeatureUI() {
    const hintEl = document.getElementById('s2-hint-text');
    if (hintEl) {
      hintEl.innerHTML = FEATURE_FLAGS.enableUnlockCircles
        ? '円タップ:半径調整<br>手書き線長押し:削除'
        : '手書き線長押し:削除';
    }
  }

  function updateScreen2ActionButton() {
    const validPoints = getValidAllPoints();
    if (!FEATURE_FLAGS.enableUnlockCircles) {
      validPoints.forEach(p => { p.connected = true; });
    }
    const hasNg = FEATURE_FLAGS.enableUnlockCircles && validPoints.some(p => !p.connected);
    const statusEl = document.getElementById('s2-status-text');
    const startBtn = document.getElementById('btn-start-nav');
    if (!statusEl || !startBtn) return;

    syncUnlockCircleFeatureUI();
    const needsCalc = isRouteDirty || !state.autoRouteLatLngs || state.autoRouteLatLngs.length < 2;

    if (isComputingRoute) {
      startBtn.disabled = true;
      startBtn.textContent = 'ルート計算中...';
      startBtn.classList.add('needs-calc');
      return;
    }

    if (hasNg) {
      statusEl.style.color = '#dc2626';
      statusEl.textContent = '⚠️ 赤い円をタップして主要道と繋げてください';
      startBtn.disabled = true;
      startBtn.textContent = needsCalc ? 'ルート計算' : 'ナビ開始';
      startBtn.classList.toggle('needs-calc', needsCalc);
      return;
    }

    if (needsCalc) {
      statusEl.style.color = '#2563eb';
      statusEl.textContent = '📝 変更あり：「ルート計算」で最新ルートを反映';
      startBtn.disabled = false;
      startBtn.textContent = 'ルート計算';
      startBtn.classList.add('needs-calc');
      return;
    }

    statusEl.style.color = '#16a34a';
    statusEl.textContent = FEATURE_FLAGS.enableUnlockCircles
      ? '✅ すべての解禁エリアが主要道と接続済み'
      : '✅ ルート計算済み';
    startBtn.disabled = false;
    startBtn.textContent = 'ナビ開始';
    startBtn.classList.remove('needs-calc');
  }

  async function checkCirclesConnectionOnly() {
    const validPoints = getValidAllPoints();
    if (!FEATURE_FLAGS.enableUnlockCircles) {
      validPoints.forEach(p => { p.connected = true; });
      drawCirclesAndMarkersOnly(validPoints);
      updateScreen2ActionButton();
      return;
    }
    const useHighways = Boolean(state.options && state.options.useHighways === true);
    await Routing.checkAllPointsMajorConnection(validPoints, useHighways);
    drawCirclesAndMarkersOnly(validPoints);
    updateScreen2ActionButton();
  }

  function markRouteNeedsRecalc({ checkConnections = false } = {}) {
    isRouteDirty = true;
    clearComputedRouteCache();
    const metricsEl = document.getElementById('s2-route-metrics');
    if (metricsEl) metricsEl.textContent = '未計算（ルート計算を押してください）';
    const engineEl = document.getElementById('s2-engine-badge');
    if (engineEl) engineEl.textContent = '探索エンジン: 変更待ち';
    updateScreen2ActionButton();
    if (checkConnections) {
      checkCirclesConnectionOnly();
    }
  }

  async function handleScreen2PrimaryButton() {
    if (isComputingRoute || isCommittingDrawChanges) return;
    if (!hasValidCoords(state.start) || !hasValidCoords(state.dest)) {
      alert('出発地と目的地を設定してください。');
      goToScreen(1);
      return;
    }
    if (hasPendingDrawChanges()) {
      if (!drawMode) {
        const lastHr = state.handRoutes[state.handRoutes.length - 1];
        const lastSeg = lastHr && Array.isArray(lastHr.segments) ? lastHr.segments[lastHr.segments.length - 1] : null;
        drawMode = normalizeMode(lastSeg ? lastSeg.mode : 'major_no_hwy');
        setDrawSubMode('inspect');
      } else {
        updateDrawBannerState();
      }
      const banner = document.getElementById('draw-banner');
      if (banner) banner.style.display = 'flex';
      alert('未反映の手書き線または向き反転があります。先に上部バナーの「吸着」を押してください。');
      return;
    }
    const needsCalc = isRouteDirty || !state.autoRouteLatLngs || state.autoRouteLatLngs.length < 2;
    if (needsCalc) {
      shouldFitBoundsNextRender = false;
      await renderAllMapElements();
    } else {
      await startNavigation();
    }
  }

  function drawCirclesAndMarkersOnly(allPoints) {
    circleLayerGroup.clearLayers();
    markerLayerGroup.clearLayers();

    const validPoints = (allPoints || []).filter(hasValidCoords);
    if (!FEATURE_FLAGS.enableUnlockCircles) {
      validPoints.forEach(p => { p.connected = true; });
    }
    const hideCircles = !FEATURE_FLAGS.enableUnlockCircles || Boolean(pickMapTarget || addWpOnMapClick);

    if (currentScreen === 2 && !hideCircles) {
      validPoints.forEach(pt => {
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

    validPoints.forEach(pt => {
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

      const marker = L.marker([pt.lat, pt.lng], { icon, draggable: currentScreen === 2 && !pickMapTarget }).addTo(markerLayerGroup);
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
        drawCirclesAndMarkersOnly(getValidAllPoints());
        markRouteNeedsRecalc({ checkConnections: true });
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

    drawHandRoutesOnly();
    autoSaveLastRoute();
    if (currentScreen === 2) {
      markRouteNeedsRecalc();
    } else if (currentScreen === 3) {
      shouldFitBoundsNextRender = false;
      renderAllMapElements();
    }
  }

  function toggleAnchorReverse(seg) {
    if (!seg || !Array.isArray(seg.anchors) || seg.anchors.length === 0) return;
    const curRev = Boolean(seg.pendingReverse || seg.anchors.some(a => a && a.pendingReverse));
    const nextRev = !curRev;
    // セグメント内の全アンカーを一斉トグルし、元の向きへ戻しても「吸着」完了まで pendingResnap=true を維持
    seg.pendingReverse = nextRev;
    seg.pendingResnap = true;
    seg.anchors.forEach(a => {
      if (!a) return;
      a.pendingReverse = nextRev;
      a.pendingResnap = true;
    });

    showAnchorMarkers = true;
    if (!drawMode) {
      drawMode = normalizeMode(seg.mode || 'major_no_hwy');
      const banner = document.getElementById('draw-banner');
      if (banner) banner.style.display = 'flex';
      setDrawSubMode('inspect');
    } else {
      updateDrawBannerState();
    }
    drawAnchorMarkersOnly();
  }

  function drawAnchorMarkersOnly() {
    anchorMarkerLayerGroup.clearLayers();
    if (currentScreen !== 2 || !showAnchorMarkers) return;

    state.handRoutes.forEach(hr => {
      (hr.segments || []).forEach(seg => {
        const mode = normalizeMode(seg.mode);
        if (mode !== 'major_hwy' && mode !== 'major_no_hwy') return;
        if (!Array.isArray(seg.anchors) || seg.anchors.length === 0) return;

        const segRev = Boolean(seg.pendingReverse || seg.anchors.some(a => a && a.pendingReverse));
        const segResnap = Boolean(!segRev && (seg.pendingResnap || seg.anchors.some(a => a && a.pendingResnap)));

        seg.anchors.forEach(anchor => {
          if (!anchor || !Number.isFinite(anchor.lat) || !Number.isFinite(anchor.lng)) return;
          const baseH = Number.isFinite(anchor.heading) ? anchor.heading : 0;
          const dispHeading = segRev
            ? ((baseH + 180) % 360 + 360) % 360
            : ((baseH % 360) + 360) % 360;

          const baseModeColor = mode === 'major_hwy' ? '#06b6d4' : '#f97316';
          const fill = segRev ? '#dc2626' : baseModeColor;
          const stroke = (segRev || segResnap) ? '#facc15' : '#ffffff';
          const strokeW = segResnap ? 3.1 : (segRev ? 2.8 : 2.4);
          const stateClass = segRev
            ? ' is-reversed'
            : (segResnap ? ' is-resnap-pending' : '');

          const icon = L.divIcon({
            className: 'anchor-dir-icon-wrap',
            html: `<div class="anchor-dir-hit${stateClass}" title="タップでセグメント全体の向きを切替">
              <svg class="anchor-dir-svg" width="28" height="28" viewBox="0 0 28 28" style="transform:rotate(${dispHeading.toFixed(1)}deg);">
                <polygon points="14,3 24,23 14,18.5 4,23" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
              </svg>
            </div>`,
            iconSize: [40, 40],
            iconAnchor: [20, 20]
          });

          const marker = L.marker([anchor.lat, anchor.lng], {
            pane: 'anchorMarkerPane',
            icon,
            keyboard: false
          }).addTo(anchorMarkerLayerGroup);

          marker.on('click', (e) => {
            if (e && L.DomEvent) L.DomEvent.stopPropagation(e);
            toggleAnchorReverse(seg);
          });
        });
      });
    });
  }

  function drawHandRoutesOnly() {
    handRouteLayerGroup.clearLayers();
    normalizeAllHandRoutes();

    state.handRoutes.forEach(hr => {
      (hr.segments || []).forEach((seg, segIdx) => {
        const mode = normalizeMode(seg.mode);

        if (mode === 'major_hwy') {
          // 高速優先：青の自動ルートと区別しやすい白フチ付き水色線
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
            color: '#06b6d4',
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

        const hitColor = mode === 'major_hwy' ? '#06b6d4' : (mode === 'major_no_hwy' ? '#f97316' : '#16a34a');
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

    drawAnchorMarkersOnly();
  }

  async function renderAllMapElements() {
    const allPoints = getValidAllPoints();
    drawCirclesAndMarkersOnly(allPoints);
    drawHandRoutesOnly();

    if (!hasValidCoords(state.start) || !hasValidCoords(state.dest)) {
      isRouteDirty = true;
      updateScreen2ActionButton();
      return;
    }

    const spinner = document.getElementById('routing-spinner');
    if (spinner) {
      spinner.textContent = '⏳ 幹線道路ルートを計算中...';
      spinner.style.display = 'block';
    }
    isComputingRoute = true;
    updateScreen2ActionButton();

    try {
      const useHighways = Boolean(state.options && state.options.useHighways === true);
      if (FEATURE_FLAGS.enableUnlockCircles) {
        await Routing.checkAllPointsMajorConnection(allPoints, useHighways);
      } else {
        allPoints.forEach(p => { p.connected = true; });
      }
      drawCirclesAndMarkersOnly(allPoints);

      const routeRes = await Routing.computeMainRoute(state);
      state.autoRouteLatLngs = routeRes.latlngs;
      state.routeMeta = routeRes.roadMeta;
      state.routeSteps = routeRes.steps;
      state.distanceKm = routeRes.distanceKm;
      state.durationMin = routeRes.durationMin;
      state.engineLabel = routeRes.engineLabel;
      isRouteDirty = false;
      const keepPendingArrows = currentScreen === 2 && hasPendingAnchorChanges();
      showAnchorMarkers = keepPendingArrows;
      if (currentScreen === 2 && drawMode && !hasPendingDrawChanges()) {
        closeDrawEditSession({ discardPending: false });
      } else if (keepPendingArrows && !drawMode) {
        const pendHr = state.handRoutes.find(h => (h.segments || []).some(s => s.pendingReverse || s.pendingResnap));
        const pendSeg = pendHr && (pendHr.segments || []).find(s => s.pendingReverse || s.pendingResnap);
        drawMode = normalizeMode(pendSeg ? pendSeg.mode : 'major_no_hwy');
        const banner = document.getElementById('draw-banner');
        if (banner) banner.style.display = 'flex';
        setDrawSubMode('inspect');
      }
      drawAnchorMarkersOnly();

      redrawRoutePolylineOnly();
      Nav.setRouteData(state.autoRouteLatLngs, state.routeMeta, state.routeSteps);

      // 踏切データをバックグラウンドで非同期取得（画面を待たせず、世代番号で古い結果の上書きを防止）
      const gen = ++routeCalcGeneration;
      if (window.Nav && typeof window.Nav.setLevelCrossings === 'function') {
        window.Nav.setLevelCrossings([]);
      }
      if (state.autoRouteLatLngs.length >= 2 && typeof Routing.fetchLevelCrossingsAlongRoute === 'function') {
        const routeSnapshot = state.autoRouteLatLngs;
        Routing.fetchLevelCrossingsAlongRoute(routeSnapshot)
          .then(crossings => {
            if (gen === routeCalcGeneration && window.Nav && typeof window.Nav.setLevelCrossings === 'function') {
              window.Nav.setLevelCrossings(crossings);
            }
          })
          .catch(() => {});
      }

      if (shouldFitBoundsNextRender && currentScreen === 2 && state.autoRouteLatLngs.length >= 2) {
        shouldFitBoundsNextRender = false;
        const bounds = L.latLngBounds(state.autoRouteLatLngs);
        map.fitBounds(bounds, { paddingTopLeft: [40, 80], paddingBottomRight: [40, 145], maxZoom: 14 });
      }
    } finally {
      isComputingRoute = false;
      if (spinner) spinner.style.display = 'none';
    }

    updateScreen2ActionButton();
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
    // 経由地タップ待ち中は解禁エリア円を一時非表示、解除時に再表示
    drawCirclesAndMarkersOnly(getValidAllPoints());
  }

  map.on('click', (e) => {
    closeRadiusPopup();
    closeNavMenu();

    if (pickMapTarget) {
      const pt = findPointById(pickMapTarget);
      if (pt) {
        pt.lat = Number(e.latlng.lat.toFixed(6));
        pt.lng = Number(e.latlng.lng.toFixed(6));
        pt.name = formatCoordLabel(pt.lat, pt.lng);
        pt.resolvedName = pt.name;
      }
      const returnToScreen1 = pickOriginScreen === 1;
      pickMapTarget = null;
      document.getElementById('draw-banner').style.display = 'none';
      autoSaveLastRoute();

      if (returnToScreen1) {
        goToScreen(1);
      } else {
        drawCirclesAndMarkersOnly(getValidAllPoints());
        markRouteNeedsRecalc({ checkConnections: true });
      }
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
      markRouteNeedsRecalc({ checkConnections: true });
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
    drawMode = null;
    drawSubMode = null;
    isRectEraseMode = false;
    if (window.Nav && window.Nav.setTempNorthUp) {
      window.Nav.setTempNorthUp(true);
    }

    updateDrawBannerState();
    document.getElementById('draw-mode-text').textContent = '地図をタップして前方の経由地を指定';
    document.getElementById('draw-banner').style.display = 'flex';
  }

  // --- 解禁エリア円 個別スライダー ---
  function openRadiusPopup(pt) {
    if (!FEATURE_FLAGS.enableUnlockCircles || currentScreen !== 2) return;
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
    if (!FEATURE_FLAGS.enableUnlockCircles || !selectedCirclePointId || currentScreen !== 2) return;
    const pt = findPointById(selectedCirclePointId);
    if (!pt) return;
    pt.radius = Number(val);
    document.getElementById('radius-val-label').textContent = `${(pt.radius / 1000).toFixed(1)} km`;

    drawCirclesAndMarkersOnly(getValidAllPoints());

    // スライダー操作時は本ルート計算を行わず、主要道接続判定（赤／緑）のみ更新
    if (sliderDebounceTimer) clearTimeout(sliderDebounceTimer);
    sliderDebounceTimer = setTimeout(async () => {
      await checkCirclesConnectionOnly();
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
    if (segCount === 0 && pendingDraftStrokes.length === 0) return;
    if (!confirm(`登録済みの手書き経由ルート（${segCount}区間）をすべて削除しますか？`)) return;
    state.handRoutes = [];
    pendingDraftStrokes = [];
    showAnchorMarkers = false;
    handRouteLayerGroup.clearLayers();
    draftLayerGroup.clearLayers();
    anchorMarkerLayerGroup.clearLayers();
    closeDrawModeModal();
    closeDrawEditSession({ discardPending: true });
    autoSaveLastRoute();
    if (currentScreen === 2) {
      markRouteNeedsRecalc();
    } else if (currentScreen === 3) {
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

  function isSegmentPendingResnapOrReverse(seg) {
    if (!seg) return false;
    if (seg.pendingReverse === true || seg.pendingResnap === true) return true;
    return Array.isArray(seg.anchors) && seg.anchors.some(a => a && (a.pendingReverse === true || a.pendingResnap === true));
  }

  function hasPendingAnchorChanges() {
    return (state.handRoutes || []).some(hr =>
      (hr.segments || []).some(seg => isSegmentPendingResnapOrReverse(seg))
    );
  }

  function hasPendingDrawChanges() {
    return pendingDraftStrokes.length > 0 || hasPendingAnchorChanges();
  }

  function redrawDraftLayer() {
    draftLayerGroup.clearLayers();

    pendingDraftStrokes.forEach(draft => {
      if (!draft || !Array.isArray(draft.rawLatLngs) || draft.rawLatLngs.length < 2) return;
      const mode = normalizeMode(draft.mode);
      if (mode === 'major_hwy') {
        L.polyline(draft.rawLatLngs, {
          pane: 'draftPane',
          color: '#ffffff',
          weight: 10,
          opacity: 0.9,
          dashArray: '8, 8',
          lineCap: 'round',
          lineJoin: 'round',
          interactive: false
        }).addTo(draftLayerGroup);
        L.polyline(draft.rawLatLngs, {
          pane: 'draftPane',
          color: '#06b6d4',
          weight: 6,
          opacity: 0.96,
          dashArray: '8, 8',
          lineCap: 'round',
          lineJoin: 'round',
          interactive: false
        }).addTo(draftLayerGroup);
      } else {
        const color = mode === 'major_no_hwy' ? '#f97316' : '#16a34a';
        L.polyline(draft.rawLatLngs, {
          pane: 'draftPane',
          color,
          weight: 6.5,
          opacity: 0.94,
          dashArray: '8, 8',
          lineCap: 'round',
          lineJoin: 'round',
          interactive: false
        }).addTo(draftLayerGroup);
      }
    });
  }

  function updateDrawBannerState() {
    const modeTextEl = document.getElementById('draw-mode-text');
    const actionsEl = document.querySelector('#draw-banner .draw-banner-actions');
    const penBtn = document.getElementById('btn-draw-pen');
    const rectBtn = document.getElementById('btn-rect-erase');
    const commitBtn = document.getElementById('btn-draw-commit');
    const cancelBtn = document.getElementById('btn-draw-cancel');

    if (drawMode) {
      const pending = hasPendingDrawChanges();
      if (actionsEl) actionsEl.classList.add('draw-edit-grid');
      if (penBtn) {
        penBtn.style.display = 'inline-block';
        penBtn.classList.toggle('active', drawSubMode === 'draw');
      }
      if (rectBtn) {
        rectBtn.style.display = 'inline-block';
        rectBtn.classList.toggle('active', drawSubMode === 'erase');
      }
      if (commitBtn) {
        commitBtn.style.display = 'inline-block';
        commitBtn.textContent = pending ? '吸着' : '完了';
        commitBtn.classList.toggle('has-pending', pending);
      }
      if (cancelBtn) {
        cancelBtn.style.display = 'none';
      }
      if (modeTextEl) {
        if (drawSubMode === 'erase') {
          modeTextEl.textContent = '【範囲修正】消したい部分を四角で囲む';
        } else if (drawSubMode === 'draw') {
          const mLabel = getHandModeLabel(drawMode);
          modeTextEl.textContent = `【${mLabel}】なぞって仮線を追加（複数可）`;
        } else {
          modeTextEl.textContent = pending
            ? '地図移動・矢印タップ可 →「吸着」で一括計算'
            : '矢印タップで向き反転／追加編集または「完了」';
        }
      }
    } else {
      if (actionsEl) actionsEl.classList.remove('draw-edit-grid');
      if (penBtn) {
        penBtn.style.display = 'none';
        penBtn.classList.remove('active');
      }
      if (rectBtn) {
        rectBtn.style.display = 'none';
        rectBtn.classList.remove('active');
      }
      if (commitBtn) {
        commitBtn.style.display = 'none';
        commitBtn.classList.remove('has-pending');
      }
      if (cancelBtn) {
        cancelBtn.style.display = 'inline-block';
        cancelBtn.textContent = '中止';
      }
    }
  }

  function setDrawSubMode(nextSubMode) {
    const validSub = nextSubMode === 'draw' || nextSubMode === 'erase' || nextSubMode === 'inspect'
      ? nextSubMode
      : null;

    if (validSub && !drawMode) {
      const lastHr = state.handRoutes[state.handRoutes.length - 1];
      const lastSeg = lastHr && Array.isArray(lastHr.segments) ? lastHr.segments[lastHr.segments.length - 1] : null;
      drawMode = normalizeMode(lastSeg ? lastSeg.mode : 'major_no_hwy');
    }

    drawSubMode = validSub;
    isRectEraseMode = validSub === 'erase';
    isDrawing = false;
    rawPixelPoints = [];
    rectStartPx = null;
    rectEndPx = null;

    const canvas = document.getElementById('draw-canvas');
    const stage = document.getElementById('map-stage');
    if (canvas) {
      const ctx = canvas.getContext('2d');
      ctx.clearRect(0, 0, canvas.width, canvas.height);
      if (validSub === 'draw' || validSub === 'erase') {
        canvas.width = (stage && stage.clientWidth) ? stage.clientWidth : 375;
        canvas.height = (stage && stage.clientHeight) ? stage.clientHeight : 812;
        canvas.style.display = 'block';
        map.dragging.disable();
        map.touchZoom.disable();
      } else {
        canvas.style.display = 'none';
        map.dragging.enable();
        map.touchZoom.enable();
      }
    }

    updateDrawBannerState();
  }

  function startDrawCanvas(mode) {
    drawMode = normalizeMode(mode);
    showAnchorMarkers = true;

    if (currentScreen === 3 && window.Nav && window.Nav.setTempNorthUp) {
      window.Nav.setTempNorthUp(true);
    }

    const banner = document.getElementById('draw-banner');
    if (banner) banner.style.display = 'flex';
    setDrawSubMode('draw');
    redrawDraftLayer();
    drawAnchorMarkersOnly();
  }

  function toggleRectEraseMode() {
    if (!drawMode) return;
    setDrawSubMode(drawSubMode === 'erase' ? 'inspect' : 'erase');
  }

  function closeDrawEditSession({ discardPending = false } = {}) {
    if (discardPending) {
      pendingDraftStrokes = [];
      draftLayerGroup.clearLayers();
      (state.handRoutes || []).forEach(hr => {
        (hr.segments || []).forEach(seg => {
          seg.pendingReverse = false;
          seg.pendingResnap = false;
          if (Array.isArray(seg.anchors)) {
            seg.anchors.forEach(a => {
              if (a) {
                a.pendingReverse = false;
                a.pendingResnap = false;
              }
            });
          }
        });
      });
    }
    drawMode = null;
    drawSubMode = null;
    isRectEraseMode = false;
    isDrawing = false;
    rawPixelPoints = [];
    rectStartPx = null;
    rectEndPx = null;
    map.dragging.enable();
    map.touchZoom.enable();
    const canvas = document.getElementById('draw-canvas');
    if (canvas) {
      const ctx = canvas.getContext('2d');
      ctx.clearRect(0, 0, canvas.width, canvas.height);
      canvas.style.display = 'none';
    }
    updateDrawBannerState();
    const banner = document.getElementById('draw-banner');
    if (banner) banner.style.display = 'none';
    if (currentScreen === 3 && window.Nav && window.Nav.setTempNorthUp) {
      window.Nav.setTempNorthUp(false);
    }
    drawAnchorMarkersOnly();
  }

  function cancelInteractiveMode(allowReturnToScreen1 = true) {
    const wasPickFromScreen1 = allowReturnToScreen1 && Boolean(pickMapTarget && pickOriginScreen === 1);
    const wasPickOrAdd = Boolean(pickMapTarget || addWpOnMapClick);

    pickMapTarget = null;
    navAddWpOnMapClick = false;
    closeDrawEditSession({ discardPending: true });

    if (wasPickFromScreen1) {
      goToScreen(1);
    } else if (wasPickOrAdd && currentScreen === 2) {
      drawCirclesAndMarkersOnly(getValidAllPoints());
    }
  }

  const drawCanvas = document.getElementById('draw-canvas');
  const drawCtx = drawCanvas.getContext('2d');

  function getTouchPos(e) {
    const rect = drawCanvas.getBoundingClientRect();
    const touch = (e.touches && e.touches[0]) || (e.changedTouches && e.changedTouches[0]) || e;
    return { x: touch.clientX - rect.left, y: touch.clientY - rect.top };
  }

  function drawRectPreview() {
    drawCtx.clearRect(0, 0, drawCanvas.width, drawCanvas.height);
    if (!rectStartPx || !rectEndPx) return;
    const x = Math.min(rectStartPx.x, rectEndPx.x);
    const y = Math.min(rectStartPx.y, rectEndPx.y);
    const w = Math.abs(rectEndPx.x - rectStartPx.x);
    const h = Math.abs(rectEndPx.y - rectStartPx.y);
    drawCtx.save();
    drawCtx.fillStyle = 'rgba(220, 38, 38, 0.22)';
    drawCtx.strokeStyle = '#dc2626';
    drawCtx.lineWidth = 2.5;
    drawCtx.setLineDash([6, 4]);
    drawCtx.fillRect(x, y, w, h);
    drawCtx.strokeRect(x, y, w, h);
    drawCtx.restore();
  }

  drawCanvas.addEventListener('touchstart', (e) => {
    if (!drawMode || (drawSubMode !== 'draw' && drawSubMode !== 'erase')) return;
    e.preventDefault();
    isDrawing = true;
    const pos = getTouchPos(e);
    if (isRectEraseMode) {
      rectStartPx = pos;
      rectEndPx = pos;
      drawRectPreview();
    } else {
      rawPixelPoints = [pos];
    }
  }, { passive: false });

  drawCanvas.addEventListener('touchmove', (e) => {
    if (!isDrawing) return;
    e.preventDefault();
    const pos = getTouchPos(e);
    if (isRectEraseMode) {
      rectEndPx = pos;
      drawRectPreview();
    } else {
      rawPixelPoints.push(pos);
      redrawTempStroke();
    }
  }, { passive: false });

  drawCanvas.addEventListener('touchcancel', () => {
    isDrawing = false;
    rawPixelPoints = [];
    rectStartPx = null;
    rectEndPx = null;
    drawCtx.clearRect(0, 0, drawCanvas.width, drawCanvas.height);
  });

  drawCanvas.addEventListener('mousedown', (e) => {
    if (!drawMode || (drawSubMode !== 'draw' && drawSubMode !== 'erase')) return;
    isDrawing = true;
    const pos = getTouchPos(e);
    if (isRectEraseMode) {
      rectStartPx = pos;
      rectEndPx = pos;
      drawRectPreview();
    } else {
      rawPixelPoints = [pos];
    }
  });

  drawCanvas.addEventListener('mousemove', (e) => {
    if (!isDrawing) return;
    const pos = getTouchPos(e);
    if (isRectEraseMode) {
      rectEndPx = pos;
      drawRectPreview();
    } else {
      rawPixelPoints.push(pos);
      redrawTempStroke();
    }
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
      drawCtx.strokeStyle = '#06b6d4';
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

  function projectPointToPolyline(lat, lng, polyPts) {
    if (!Array.isArray(polyPts) || polyPts.length < 2) {
      return { dist: Infinity, segIdx: 0, t: 0, projLat: lat, projLng: lng };
    }
    let best = { dist: Infinity, segIdx: 0, t: 0, projLat: lat, projLng: lng };
    for (let i = 0; i < polyPts.length - 1; i++) {
      const seg = Routing.pointToSegmentMeters(lat, lng, polyPts[i][0], polyPts[i][1], polyPts[i + 1][0], polyPts[i + 1][1]);
      if (seg.dist < best.dist) {
        best = {
          dist: seg.dist,
          segIdx: i,
          t: seg.t,
          projLat: Number(seg.projLat.toFixed(6)),
          projLng: Number(seg.projLng.toFixed(6))
        };
      }
    }
    return best;
  }

  function filterAnchorsForPolyline(origAnchors, polyPts, rawMode) {
    const mode = normalizeMode(rawMode);
    if (mode !== 'major_hwy' && mode !== 'major_no_hwy') return [];
    if (!Array.isArray(polyPts) || polyPts.length < 2) return [];
    const norm = normalizeSegmentAnchors(origAnchors, mode);
    const startPt = polyPts[0];
    const endPt = polyPts[polyPts.length - 1];
    const hwDefault = mode === 'major_hwy' ? 'motorway' : ((norm[0] && norm[0].highway) || 'primary');

    const kept = [];
    for (const a of norm) {
      const proj = projectPointToPolyline(a.lat, a.lng, polyPts);
      if (proj.dist > 45) continue;
      // カット断面の外側（切り落とした側）に残っていたアンカーが端点で拾われるのを防止
      const atClippedStart = proj.segIdx === 0 && proj.t <= 0.001;
      const atClippedEnd = proj.segIdx === polyPts.length - 2 && proj.t >= 0.999;
      if ((atClippedStart || atClippedEnd) && proj.dist > 15) continue;

      kept.push({
        ...a,
        lat: proj.dist > 2 ? proj.projLat : a.lat,
        lng: proj.dist > 2 ? proj.projLng : a.lng
      });
    }

    const inheritedRev = kept.some(x => x.pendingReverse === true);
    const inheritedResnap = Boolean(inheritedRev || kept.some(x => x.pendingResnap === true));

    if (kept.length === 0 || Routing.haversineMeters(kept[0].lat, kept[0].lng, startPt[0], startPt[1]) > 120) {
      const hStart = getTangentAtEnd(polyPts, false);
      kept.unshift({
        lat: startPt[0],
        lng: startPt[1],
        heading: typeof hStart === 'number' ? hStart : 0,
        highway: hwDefault,
        snapped: true,
        isFiller: false,
        pendingReverse: inheritedRev,
        pendingResnap: inheritedResnap
      });
    }
    const lastKept = kept[kept.length - 1];
    if (!lastKept || Routing.haversineMeters(lastKept.lat, lastKept.lng, endPt[0], endPt[1]) > 120) {
      const hEnd = getTangentAtEnd(polyPts, true);
      if (Routing.haversineMeters(kept[0].lat, kept[0].lng, endPt[0], endPt[1]) >= 20 || kept.length === 1) {
        kept.push({
          lat: endPt[0],
          lng: endPt[1],
          heading: typeof hEnd === 'number' ? hEnd : 0,
          highway: hwDefault,
          snapped: true,
          isFiller: false,
          pendingReverse: inheritedRev,
          pendingResnap: inheritedResnap
        });
      }
    }
    return kept;
  }

  function sliceSegmentsBefore(segments, hit) {
    const out = [];
    for (let i = 0; i < hit.sIdx; i++) {
      const mode = normalizeMode(segments[i].mode);
      out.push({
        id: segments[i].id,
        mode,
        latlngs: [...segments[i].latlngs],
        anchors: normalizeSegmentAnchors(segments[i].anchors, mode)
      });
    }
    const targetSeg = segments[hit.sIdx];
    if (targetSeg) {
      const slicedPts = cleanPolylineCoords(
        [...targetSeg.latlngs.slice(0, hit.pIdx + 1), hit.projLatLng],
        1.5
      );
      if (slicedPts.length >= 2) {
        const mode = normalizeMode(targetSeg.mode);
        out.push({
          id: targetSeg.id + '_head',
          mode,
          latlngs: slicedPts,
          anchors: filterAnchorsForPolyline(targetSeg.anchors, slicedPts, mode)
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
        const mode = normalizeMode(targetSeg.mode);
        out.push({
          id: targetSeg.id + '_tail',
          mode,
          latlngs: slicedPts,
          anchors: filterAnchorsForPolyline(targetSeg.anchors, slicedPts, mode)
        });
      }
    }
    for (let i = hit.sIdx + 1; i < segments.length; i++) {
      const mode = normalizeMode(segments[i].mode);
      out.push({
        id: segments[i].id,
        mode,
        latlngs: [...segments[i].latlngs],
        anchors: normalizeSegmentAnchors(segments[i].anchors, mode)
      });
    }
    return out;
  }

  function getSnapThresholdMeters(lat, zoom) {
    const metersPerPixel = (156543.03392 * Math.cos((lat * Math.PI) / 180)) / Math.pow(2, zoom);
    const tapToleranceM = metersPerPixel * 28;
    return Math.max(250, Math.min(1800, tapToleranceM));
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
  async function mergeOrReplaceHandRoute(rawModeUsed, rawLatLngs, matchedLatLngs, zoom, matchedAnchors = []) {
    const modeUsed = normalizeMode(rawModeUsed);
    normalizeAllHandRoutes();

    const newSeg = {
      id: nextUid('seg'),
      mode: modeUsed,
      latlngs: cleanPolylineCoords(matchedLatLngs, 1.5),
      anchors: normalizeSegmentAnchors(matchedAnchors, modeUsed)
    };
    if (newSeg.latlngs.length < 2) return;

    if (state.handRoutes.length === 0) {
      const created = rebuildHandRouteFlattened({
        id: nextUid('hr'),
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
        id: nextUid('hr'),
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
      const orderedAnchors = isForward
        ? newSeg.anchors
        : [...newSeg.anchors].reverse().map(a => ({ ...a, heading: ((a.heading + 180) % 360 + 360) % 360 }));
      const midSeg = { id: newSeg.id, mode: modeUsed, latlngs: orderedPts, anchors: orderedAnchors };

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

  // --- 四角エリアによる手書きルート即時削除・先端/終端カット・中間2本分断（通信なし同期処理） ---
  const MIN_ERASE_REMAINING_METERS = 50;

  function isPointInBBox(pt, bbox) {
    return pt[0] >= bbox.minLat && pt[0] <= bbox.maxLat && pt[1] >= bbox.minLng && pt[1] <= bbox.maxLng;
  }

  function clipSegmentIntervalInBBox(a, b, bbox) {
    let t0 = 0;
    let t1 = 1;
    const dx = b[1] - a[1];
    const dy = b[0] - a[0];
    const checks = [
      [-dx, a[1] - bbox.minLng],
      [dx, bbox.maxLng - a[1]],
      [-dy, a[0] - bbox.minLat],
      [dy, bbox.maxLat - a[0]]
    ];
    for (const [p, q] of checks) {
      if (Math.abs(p) < 1e-12) {
        if (q < 0) return null;
      } else {
        const r = q / p;
        if (p < 0) {
          if (r > t1) return null;
          if (r > t0) t0 = r;
        } else {
          if (r < t0) return null;
          if (r < t1) t1 = r;
        }
      }
    }
    return t0 <= t1 ? { t0, t1 } : null;
  }

  function segmentIntersectsBBox(a, b, bbox) {
    if (isPointInBBox(a, bbox) || isPointInBBox(b, bbox)) return true;
    return clipSegmentIntervalInBBox(a, b, bbox) !== null;
  }

  function polylineTouchesBBox(pts, bbox) {
    if (!Array.isArray(pts) || pts.length === 0 || !bbox) return false;
    for (let i = 0; i < pts.length; i++) {
      if (isPointInBBox(pts[i], bbox)) return true;
    }
    for (let i = 0; i < pts.length - 1; i++) {
      if (segmentIntersectsBBox(pts[i], pts[i + 1], bbox)) return true;
    }
    return false;
  }

  function getTangentAtEnd(pts, fromEnd = true) {
    if (!pts || pts.length < 2) return null;
    if (fromEnd) {
      let idx = pts.length - 2;
      while (idx > 0 && Routing.haversineMeters(pts[idx][0], pts[idx][1], pts[pts.length - 1][0], pts[pts.length - 1][1]) < 80) {
        idx--;
      }
      return Routing.bearingDeg(pts[idx][0], pts[idx][1], pts[pts.length - 1][0], pts[pts.length - 1][1]);
    }
    let idx = 1;
    while (idx < pts.length - 1 && Routing.haversineMeters(pts[0][0], pts[0][1], pts[idx][0], pts[idx][1]) < 80) {
      idx++;
    }
    return Routing.bearingDeg(pts[0][0], pts[0][1], pts[idx][0], pts[idx][1]);
  }

  function applyRectEraseToHandRoutesSync(bbox) {
    normalizeAllHandRoutes();
    if (state.handRoutes.length === 0) return false;

    let anyModified = false;
    const nextHandRoutes = [];

    const flushChain = (chainSegs, preferredId = null) => {
      if (!chainSegs || chainSegs.length === 0) return;
      const trimmed = [...chainSegs];
      while (trimmed.length > 0 && typeof trimmed[0].id === 'string' && trimmed[0].id.startsWith('seg_bridge_')) {
        trimmed.shift();
      }
      while (trimmed.length > 0 && typeof trimmed[trimmed.length - 1].id === 'string' && trimmed[trimmed.length - 1].id.startsWith('seg_bridge_')) {
        trimmed.pop();
      }
      if (trimmed.length === 0) return;
      const rebuilt = rebuildHandRouteFlattened({
        id: preferredId || nextUid('hr'),
        segments: trimmed
      });
      if (rebuilt && Routing.polylineLengthMeters(rebuilt.latlngs) >= MIN_ERASE_REMAINING_METERS) {
        nextHandRoutes.push(rebuilt);
      }
    };

    for (const hr of state.handRoutes) {
      let currentChain = [];
      let usedOriginalHrId = false;
      const takeHrId = () => {
        if (!usedOriginalHrId) {
          usedOriginalHrId = true;
          return hr.id;
        }
        return nextUid('hr');
      };

      for (const seg of (hr.segments || [])) {
        const pts = seg.latlngs || [];
        if (pts.length < 2) continue;

        const hits = [];
        for (let i = 0; i < pts.length - 1; i++) {
          const clip = clipSegmentIntervalInBBox(pts[i], pts[i + 1], bbox);
          if (clip) {
            hits.push({ idx: i, t0: clip.t0, t1: clip.t1 });
          }
        }

        if (hits.length === 0) {
          currentChain.push(seg);
          continue;
        }

        anyModified = true;
        const firstHit = hits[0];
        const lastHit = hits[hits.length - 1];

        // 最初の進入点より前の部分（50m未満の切れ端は破棄）
        let beforePts = [];
        const startInside = isPointInBBox(pts[0], bbox) || (firstHit.idx === 0 && firstHit.t0 <= 1e-6);
        if (!startInside) {
          const a = pts[firstHit.idx];
          const b = pts[firstHit.idx + 1];
          const entryPt = [
            Number((a[0] + (b[0] - a[0]) * firstHit.t0).toFixed(6)),
            Number((a[1] + (b[1] - a[1]) * firstHit.t0).toFixed(6))
          ];
          const candBefore = cleanPolylineCoords([...pts.slice(0, firstHit.idx + 1), entryPt], 1.5);
          if (candBefore.length >= 2 && Routing.polylineLengthMeters(candBefore) >= MIN_ERASE_REMAINING_METERS) {
            beforePts = candBefore;
          }
        }

        // 最後の脱出点より後の部分（50m未満の切れ端は破棄）
        let afterPts = [];
        const endInside = isPointInBBox(pts[pts.length - 1], bbox) || (lastHit.idx === pts.length - 2 && lastHit.t1 >= 1 - 1e-6);
        if (!endInside) {
          const a = pts[lastHit.idx];
          const b = pts[lastHit.idx + 1];
          const exitPt = [
            Number((a[0] + (b[0] - a[0]) * lastHit.t1).toFixed(6)),
            Number((a[1] + (b[1] - a[1]) * lastHit.t1).toFixed(6))
          ];
          const candAfter = cleanPolylineCoords([exitPt, ...pts.slice(lastHit.idx + 1)], 1.5);
          if (candAfter.length >= 2 && Routing.polylineLengthMeters(candAfter) >= MIN_ERASE_REMAINING_METERS) {
            afterPts = candAfter;
          }
        }

        if (beforePts.length >= 2) {
          currentChain.push({
            id: nextUid('seg'),
            mode: seg.mode,
            latlngs: beforePts,
            anchors: filterAnchorsForPolyline(seg.anchors, beforePts, seg.mode)
          });
        }
        // 消去箇所でチェーンを一旦確定して分断（空中直線ワープを防止し独立した handRoute にする）
        if (currentChain.length > 0) {
          flushChain(currentChain, takeHrId());
          currentChain = [];
        }

        if (afterPts.length >= 2) {
          currentChain.push({
            id: nextUid('seg'),
            mode: seg.mode,
            latlngs: afterPts,
            anchors: filterAnchorsForPolyline(seg.anchors, afterPts, seg.mode)
          });
        }
      }

      if (currentChain.length > 0) {
        flushChain(currentChain, takeHrId());
      }
    }

    if (anyModified) {
      state.handRoutes = nextHandRoutes;
    }
    return anyModified;
  }

  function finishRectErase() {
    if (!isDrawing || !isRectEraseMode) return;
    isDrawing = false;
    const p1 = rectStartPx;
    const p2 = rectEndPx;
    rectStartPx = null;
    rectEndPx = null;
    drawCtx.clearRect(0, 0, drawCanvas.width, drawCanvas.height);

    if (!p1 || !p2 || Math.hypot(p2.x - p1.x, p2.y - p1.y) < 12) return;

    const ll1 = map.containerPointToLatLng([Math.min(p1.x, p2.x), Math.min(p1.y, p2.y)]);
    const ll2 = map.containerPointToLatLng([Math.max(p1.x, p2.x), Math.max(p1.y, p2.y)]);
    const bbox = {
      minLat: Math.min(ll1.lat, ll2.lat),
      maxLat: Math.max(ll1.lat, ll2.lat),
      minLng: Math.min(ll1.lng, ll2.lng),
      maxLng: Math.max(ll1.lng, ll2.lng)
    };

    // 1. 未吸着の仮線（pendingDraftStrokes）と交差・包含する場合は即削除
    let draftModified = false;
    if (pendingDraftStrokes.length > 0) {
      const beforeCount = pendingDraftStrokes.length;
      pendingDraftStrokes = pendingDraftStrokes.filter(
        draft => !polylineTouchesBBox(draft.rawLatLngs, bbox)
      );
      draftModified = pendingDraftStrokes.length !== beforeCount;
    }

    // 2. 確定済みの手書きルート（state.handRoutes）も保留せず通信なしで即時カット・分断
    const confirmedModified = applyRectEraseToHandRoutesSync(bbox);

    if (draftModified || confirmedModified) {
      drawHandRoutesOnly();
      redrawDraftLayer();
      updateDrawBannerState();
      autoSaveLastRoute();

      if (confirmedModified) {
        if (currentScreen === 2) {
          markRouteNeedsRecalc();
        } else if (currentScreen === 3) {
          shouldFitBoundsNextRender = false;
          renderAllMapElements();
        }
      }
    } else {
      redrawDraftLayer();
      updateDrawBannerState();
    }
  }

  function finishStroke() {
    if (!isDrawing) return;
    if (isRectEraseMode) {
      finishRectErase();
      return;
    }
    isDrawing = false;
    const modeUsed = normalizeMode(drawMode);
    const pointsCopy = [...rawPixelPoints];
    const currentZoom = map.getZoom();
    rawPixelPoints = [];
    drawCtx.clearRect(0, 0, drawCanvas.width, drawCanvas.height);

    let rawPxLen = 0;
    for (let i = 1; i < pointsCopy.length; i++) {
      rawPxLen += Math.hypot(pointsCopy[i].x - pointsCopy[i - 1].x, pointsCopy[i].y - pointsCopy[i - 1].y);
    }
    if (pointsCopy.length < 2 || rawPxLen < 10) return;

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
    if (sampledRaw.length < 2) return;

    pendingDraftStrokes.push({
      id: 'draft_' + Date.now() + '_' + Math.floor(Math.random() * 1000),
      mode: modeUsed,
      rawLatLngs: sampledRaw,
      zoom: currentZoom
    });

    redrawDraftLayer();
    updateDrawBannerState();
  }

  async function handleDrawBannerPrimaryAction() {
    if (isCommittingDrawChanges) return;

    // 未計算の変更がない状態で「完了」を押した場合：編集バナーとキャンバスを閉じて戻る（画面②の向きマークは維持）
    if (!hasPendingDrawChanges()) {
      closeDrawEditSession({ discardPending: false });
      return;
    }

    isCommittingDrawChanges = true;
    const spinner = document.getElementById('routing-spinner');
    if (spinner) {
      spinner.textContent = '⏳ 手書きルートを一括吸着中...';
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

      const useHighways = Boolean(state.options && state.options.useHighways === true);

      // 1. 反転予約（pendingReverse）または再吸着予約（pendingResnap）がある各セグメント：
      //    既存ルート座標（seg.latlngs）および隣接ブリッジ（seg_bridge_...）を一旦破棄し、アンカー配列のみから本線車線へゼロベース再接続
      normalizeAllHandRoutes();
      for (const hr of state.handRoutes) {
        if (!Array.isArray(hr.segments) || hr.segments.length === 0) continue;
        const targetIndices = new Set();
        hr.segments.forEach((s, idx) => {
          if (isSegmentPendingResnapOrReverse(s)) {
            targetIndices.add(idx);
          }
        });
        if (targetIndices.size === 0) continue;

        // 失敗時の安全な復旧用バックアップ（復旧時は pendingReverse:false, pendingResnap:false に戻す）
        const backupSegments = hr.segments.map(s => ({
          id: s.id,
          mode: s.mode,
          pendingReverse: false,
          pendingResnap: false,
          latlngs: Array.isArray(s.latlngs) ? s.latlngs.map(p => [p[0], p[1]]) : [],
          anchors: normalizeSegmentAnchors(s.anchors, s.mode, { resetPending: true })
        }));

        const coreSegs = [];
        const coreTargetEntries = [];
        hr.segments.forEach((s, idx) => {
          const isBridge = typeof s.id === 'string' && s.id.startsWith('seg_bridge_');
          if (isBridge && (targetIndices.has(idx - 1) || targetIndices.has(idx + 1))) {
            return;
          }
          if (targetIndices.has(idx)) {
            const shouldReverseDir = Boolean(
              s.pendingReverse || (Array.isArray(s.anchors) && s.anchors.some(a => a && a.pendingReverse))
            );
            coreTargetEntries.push({ coreIdx: coreSegs.length, reverseDirection: shouldReverseDir });
            coreSegs.push({
              id: s.id,
              mode: s.mode,
              pendingReverse: false,
              pendingResnap: false,
              latlngs: [], // 旧Uターン座標を破棄
              anchors: (s.anchors || []).map(a => ({ ...a }))
            });
          } else {
            coreSegs.push(s);
          }
        });

        let failedReason = null;
        for (const entry of coreTargetEntries) {
          const seg = coreSegs[entry.coreIdx];
          const anchorsOnly = (seg.anchors || []).map(a => ({
            lat: a.lat,
            lng: a.lng,
            heading: a.heading,
            highway: a.highway || '',
            snapped: Boolean(a.snapped),
            isFiller: Boolean(a.isFiller),
            pendingReverse: entry.reverseDirection,
            pendingResnap: true
          }));

          const res = await Routing.resnapAndRerouteHandAnchors(
            anchorsOnly,
            seg.mode,
            useHighways,
            map.getZoom(),
            { reverseDirection: entry.reverseDirection }
          );
          if (res && res.ok && Array.isArray(res.latlngs) && res.latlngs.length >= 2) {
            seg.latlngs = cleanPolylineCoords(res.latlngs, 1.5);
            seg.anchors = normalizeSegmentAnchors(res.anchors, seg.mode, { resetPending: true });
            seg.pendingReverse = false;
            seg.pendingResnap = false;
          } else {
            failedReason = (res && res.reason) || '本線車線へのルート再接続に失敗しました。';
            break;
          }
        }

        if (failedReason) {
          hr.segments = backupSegments;
          rebuildHandRouteFlattened(hr);
          alert(failedReason);
          continue;
        }

        if (coreSegs.length > 1) {
          const restitched = [];
          for (let k = 0; k < coreSegs.length; k++) {
            const curr = coreSegs[k];
            if (restitched.length > 0) {
              const prev = restitched[restitched.length - 1];
              const prevEnd = prev.latlngs[prev.latlngs.length - 1];
              const currStart = curr.latlngs[0];
              const gapM = Routing.haversineMeters(prevEnd[0], prevEnd[1], currStart[0], currStart[1]);
              if (gapM > 22 && gapM <= 3500) {
                const bridge = await buildBridgeSegmentIfNeeded(prevEnd, currStart, prev.mode, curr.mode, curr.mode);
                if (bridge) restitched.push(bridge);
              }
            }
            restitched.push(curr);
          }
          hr.segments = restitched;
        } else {
          hr.segments = coreSegs;
        }
        rebuildHandRouteFlattened(hr);
      }

      // 2. 仮線（pendingDraftStrokes）は自動逆転補正を行わず、なぞった方向のまま順番に matchHandStroke -> mergeOrReplaceHandRoute で吸着・結合
      if (pendingDraftStrokes.length > 0) {
        const draftsToProcess = [...pendingDraftStrokes];
        pendingDraftStrokes = [];
        for (const draft of draftsToProcess) {
          try {
            const rawStroke = draft.rawLatLngs;
            const matchRes = await Routing.matchHandStroke(rawStroke, draft.mode, useHighways, draft.zoom);
            if (!matchRes || !matchRes.ok) {
              alert((matchRes && matchRes.reason) || '道路へのルート吸着に失敗しました。');
              continue;
            }
            await mergeOrReplaceHandRoute(
              draft.mode,
              rawStroke,
              matchRes.latlngs,
              draft.zoom,
              matchRes.anchors || []
            );
          } catch (err) {
            console.warn('[App] Draft stroke snap error:', err);
            alert('道路へのルート吸着中にエラーが発生しました。');
          }
        }
      }

      draftLayerGroup.clearLayers();
      showAnchorMarkers = currentScreen === 2;
      drawHandRoutesOnly();
      autoSaveLastRoute();

      if (currentScreen === 2) {
        markRouteNeedsRecalc();
        setDrawSubMode('inspect');
      } else if (currentScreen === 3) {
        closeDrawEditSession({ discardPending: true });
        shouldFitBoundsNextRender = false;
        await renderAllMapElements();
      } else {
        updateDrawBannerState();
      }
    } finally {
      isCommittingDrawChanges = false;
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

  function closeNavMenu() {
    const dd = document.getElementById('nav-menu-dropdown');
    const btn = document.getElementById('btn-nav-menu');
    if (dd) dd.style.display = 'none';
    if (btn) btn.setAttribute('aria-expanded', 'false');
  }

  function toggleNavMenu() {
    if (currentScreen !== 3) {
      closeNavMenu();
      return;
    }
    const dd = document.getElementById('nav-menu-dropdown');
    const btn = document.getElementById('btn-nav-menu');
    if (!dd) return;
    const isOpen = dd.style.display !== 'none';
    dd.style.display = isOpen ? 'none' : 'flex';
    if (btn) btn.setAttribute('aria-expanded', isOpen ? 'false' : 'true');
  }

  function toggleTestSimBar() {
    const panel = document.getElementById('test-sim-container');
    const app = document.getElementById('app');
    if (panel) {
      const isOpen = panel.classList.toggle('open');
      if (app) app.classList.toggle('sim-bar-open', isOpen);
    }
  }

  // --- GoogleマップURL / 座標 目的地読込（URLクエリ連携 ＆ 画面①貼付対応） ---
  function applyGoogleMapsDestText(rawText, { showAlertOnInvalid = false, allowPlainSearch = false } = {}) {
    const text = String(rawText || '').trim();
    if (!text) return false;
    const parsed = Routing.parseGoogleMapsInput ? Routing.parseGoogleMapsInput(text) : { ok: false };

    if (parsed && parsed.isShortUrl) {
      alert(parsed.message || '短縮URLはブラウザ単体で展開できません。iPhoneショートカット経由で共有するか、Googleマップ上で座標をコピーして貼り付けてください。');
      return true;
    }

    if (parsed && parsed.ok) {
      if (typeof parsed.lat === 'number' && typeof parsed.lng === 'number' && Number.isFinite(parsed.lat) && Number.isFinite(parsed.lng)) {
        state.dest.lat = parsed.lat;
        state.dest.lng = parsed.lng;
        state.dest.name = parsed.name;
        state.dest.resolvedName = parsed.name;
        state.dest.connected = true;
        const destInput = document.getElementById('input-dest-name');
        if (destInput) destInput.value = parsed.name;
        lastSearchedQueryByTarget.dest = parsed.name;
        closeSearchDropdown('dest');
        autoSaveLastRoute();
        return true;
      }
      if (parsed.needsSearch && parsed.name) {
        state.dest.name = parsed.name;
        state.dest.resolvedName = '';
        state.dest.lat = null;
        state.dest.lng = null;
        const destInput = document.getElementById('input-dest-name');
        if (destInput) destInput.value = parsed.name;
        lastSearchedQueryByTarget.dest = '';
        autoSaveLastRoute();
        triggerInlinePlaceSearch('dest', parsed.name);
        return true;
      }
    }

    if (allowPlainSearch) {
      state.dest.name = text;
      const destInput = document.getElementById('input-dest-name');
      if (destInput) destInput.value = text;
      lastSearchedQueryByTarget.dest = '';
      autoSaveLastRoute();
      triggerInlinePlaceSearch('dest', text);
      return true;
    }

    if (showAlertOnInvalid) {
      alert('GoogleマップのURLまたは緯度経度を読み取れませんでした。座標または完全なGoogleマップURLを貼り付けてください。');
    }
    return false;
  }

  async function pasteGoogleMapsDest() {
    let text = '';
    try {
      if (navigator.clipboard && typeof navigator.clipboard.readText === 'function') {
        text = (await navigator.clipboard.readText()) || '';
      }
    } catch (e) {
      text = '';
    }
    if (!text.trim()) {
      const prompted = window.prompt('GoogleマップのURLまたは座標を貼り付けてください');
      if (prompted === null) return;
      text = prompted;
    }
    if (!text.trim()) return;
    applyGoogleMapsDestText(text, { showAlertOnInvalid: true, allowPlainSearch: true });
  }

  function applyDestinationFromUrlQuery() {
    if (!window.location || !window.location.search) return;
    let params;
    try {
      params = new URLSearchParams(window.location.search);
    } catch (e) {
      return;
    }

    const gmapParam = params.get('gmap') || params.get('dest');
    const latParam = params.get('lat');
    const lngParam = params.get('lng');
    const nameParam = params.get('name');

    let handled = false;
    if (gmapParam && gmapParam.trim()) {
      handled = applyGoogleMapsDestText(gmapParam, { showAlertOnInvalid: false, allowPlainSearch: true });
    } else if (latParam !== null && lngParam !== null) {
      const lat = parseFloat(latParam);
      const lng = parseFloat(lngParam);
      if (Number.isFinite(lat) && Number.isFinite(lng) && lat >= -90 && lat <= 90 && lng >= -180 && lng <= 180) {
        const fLat = Number(lat.toFixed(6));
        const fLng = Number(lng.toFixed(6));
        const label = (nameParam && nameParam.trim()) || `Googleマップ指定 (${fLat.toFixed(4)}, ${fLng.toFixed(4)})`;
        state.dest.lat = fLat;
        state.dest.lng = fLng;
        state.dest.name = label;
        state.dest.resolvedName = label;
        state.dest.connected = true;
        const destInput = document.getElementById('input-dest-name');
        if (destInput) destInput.value = label;
        lastSearchedQueryByTarget.dest = label;
        autoSaveLastRoute();
        handled = true;
      }
    }

    if (handled && window.history && typeof window.history.replaceState === 'function') {
      try {
        window.history.replaceState(null, '', window.location.pathname + (window.location.hash || ''));
      } catch (e) {}
    }
  }

  // --- 初期化 ---
  document.getElementById('input-start-name').addEventListener('change', (e) => {
    state.start.name = e.target.value;
    autoSaveLastRoute();
    triggerInlinePlaceSearch('start', e.target.value);
  });
  document.getElementById('input-start-name').addEventListener('keydown', (e) => {
    if (e.key === 'Enter') {
      e.preventDefault();
      state.start.name = e.target.value;
      triggerInlinePlaceSearch('start', e.target.value);
    }
  });
  document.getElementById('input-dest-name').addEventListener('paste', (e) => {
    const pasted = (e.clipboardData || window.clipboardData)
      ? (e.clipboardData || window.clipboardData).getData('text')
      : '';
    if (!pasted) return;
    const parsed = Routing.parseGoogleMapsInput ? Routing.parseGoogleMapsInput(pasted) : { ok: false };
    if (parsed && (parsed.ok || parsed.isShortUrl)) {
      e.preventDefault();
      applyGoogleMapsDestText(pasted, { showAlertOnInvalid: false, allowPlainSearch: false });
    }
  });
  document.getElementById('input-dest-name').addEventListener('change', (e) => {
    if (applyGoogleMapsDestText(e.target.value, { showAlertOnInvalid: false, allowPlainSearch: false })) {
      return;
    }
    state.dest.name = e.target.value;
    autoSaveLastRoute();
    triggerInlinePlaceSearch('dest', e.target.value);
  });
  document.getElementById('input-dest-name').addEventListener('keydown', (e) => {
    if (e.key === 'Enter') {
      e.preventDefault();
      if (applyGoogleMapsDestText(e.target.value, { showAlertOnInvalid: false, allowPlainSearch: false })) {
        return;
      }
      state.dest.name = e.target.value;
      triggerInlinePlaceSearch('dest', e.target.value);
    }
  });

  document.addEventListener('click', () => {
    closeNavMenu();
  });

  syncUnlockCircleFeatureUI();
  renderScreen1Lists();
  applyDestinationFromUrlQuery();
  setCurrentLocationAsStart(true);

  return {
    goToScreen,
    confirmAndGoToScreen2,
    handleScreen2PrimaryButton,
    closeSearchDropdown,
    openExternalUrl,
    restoreLastRoute,
    handleMemorySlotTap,
    closeMemoryModal,
    saveMemoryFromModal,
    loadMemoryFromModal,
    loadReversedMemoryFromModal,
    setCurrentLocationAsStart,
    pasteGoogleMapsDest,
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
    setDrawSubMode,
    handleDrawBannerPrimaryAction,
    toggleRectEraseMode,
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
    toggleNavMenu,
    closeNavMenu,
    toggleTestSimBar,
    redrawRoutePolylineOnly,
    getState: () => state,
    getEditSessionState: () => ({
      drawMode,
      drawSubMode,
      showAnchorMarkers,
      pendingDraftStrokes,
      draftLayerGroup,
      anchorMarkerLayerGroup
    }),
    getMapContext: () => ({
      map,
      carLayerGroup,
      currentScreen,
      isDrawingMode: Boolean(drawMode && (drawSubMode === 'draw' || drawSubMode === 'erase')),
      isAddingWaypoint: Boolean(addWpOnMapClick || navAddWpOnMapClick || pickMapTarget)
    })
  };
})();