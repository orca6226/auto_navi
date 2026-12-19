/**
 * nav.js
 * 実機GPS追従、安定化ヘディングアップ回転（先読み方位＋低速ロック）、交差点通過後ズーム維持、音声チャイム、緊急復帰、室内走行デモ
 */
window.Nav = (() => {
  let audioCtx = null;
  let isMuted = false;
  let wakeLock = null;

  let watchId = null;
  let simTimer = null;
  let simSpeedMultiplier = 1;
  let simDistM = 0;
  let isNavigating = false;
  let headingUp = true;
  let tempNorthUp = false;

  let carMarker = null;
  let currentPos = null; // { lat, lng, heading, speedMps, accuracy }
  let smoothedHeading = 0;
  let displayHeading = 0; // CSS回転用の連続累積角度（0/360°跨ぎの逆回転防止）
  let lastHeadingUpApplied = null;
  let pendingTargetZoom = null;

  // カスタムパン・追従一時停止（6秒操作なしで自動復帰）
  const FOLLOW_RESUME_DELAY_MS = 6000;
  let isUserPanning = false;
  let isCustomPanning = false;
  let panLastX = 0;
  let panLastY = 0;
  let panMoved = false;
  let followResumeTimer = null;
  let customPanBound = false;
  let mapPanEventsBound = false;

  // ルート進捗管理
  let activeLatLngs = [];
  let activeMeta = [];
  let activeSteps = [];
  let cumDistM = [];
  let totalRouteM = 0;
  let closestRouteIdx = 0;

  let alerted150StepIdx = -1;
  let alerted30StepIdx = -1;
  let offRouteStreak = 0;
  let hasPlayedRedAlert = false;
  let hasEnteredRoute = false;
  let hasArrived = false;
  let isInitialProgressEval = false;
  let suppressInitialChimeUntil = 0;
  let activeCrossings = [];
  let alertedCrossingKeys = new Set();
  let crossingTimers = [];
  let isAutoTurnZoomed = false;
  let activeZoomStepIdx = -1;
  let turnZoomHoldUntilTime = 0;
  let manualOverridePhase = null;

  const BASE_ZOOM = 15;
  const TURN_ZOOM = 17;
  const SIM_STEP_ADVANCE_M = 25;
  const SIM_BASE_INTERVAL_MS = 650;
  const SIM_SPEED_STEPS = [1, 1.5, 2];

  // --- Web Audio API 2音チャイム（iOS Safari向け無音アンロック対応） ---
  function ensureAudioContext() {
    if (!audioCtx) {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (AC) audioCtx = new AC();
    }
    if (audioCtx && audioCtx.state === 'suspended') {
      audioCtx.resume().catch(() => {});
    }
  }

  function unlockAudio() {
    ensureAudioContext();
    if (!audioCtx) return;
    try {
      const buf = audioCtx.createBuffer(1, 1, 22050);
      const src = audioCtx.createBufferSource();
      src.buffer = buf;
      src.connect(audioCtx.destination);
      src.start(0);
    } catch (e) {}
  }

  function playChime(type) {
    if (isMuted) return;
    ensureAudioContext();
    if (!audioCtx) return;

    const now = audioCtx.currentTime;
    const isYellow = type === 'yellow';
    const isCrossing = type === 'crossing';
    const notes = isYellow ? [392.00, 293.66] : [587.33, 880.00];
    const peakGain = isYellow ? 0.65 : 0.85;
    const repeatCount = isYellow ? 2 : (isCrossing ? 1 : 3);
    const repeatIntervalSec = isYellow ? 0.55 : 0.72;

    for (let r = 0; r < repeatCount; r++) {
      const setStart = now + r * repeatIntervalSec;
      notes.forEach((freq, idx) => {
        const t = setStart + idx * 0.18;
        const osc = audioCtx.createOscillator();
        const gain = audioCtx.createGain();
        osc.type = 'triangle';
        osc.frequency.setValueAtTime(freq, t);
        gain.gain.setValueAtTime(0.001, t);
        gain.gain.exponentialRampToValueAtTime(peakGain, t + 0.03);
        gain.gain.exponentialRampToValueAtTime(0.001, t + 0.42);
        osc.connect(gain);
        gain.connect(audioCtx.destination);
        osc.start(t);
        osc.stop(t + 0.45);
      });
    }
  }

  function toggleMute() {
    isMuted = !isMuted;
    const btn = document.getElementById('btn-mute');
    if (btn) {
      btn.textContent = isMuted ? '🔇' : '🔔';
      btn.setAttribute('aria-label', isMuted ? '消音中（タップで音ON）' : '音ON（タップで消音）');
    }
    if (!isMuted) playChime('yellow');
  }

  // --- Wake Lock（画面スリープ防止：iOS他アプリ復帰時の自動再取得含む） ---
  async function requestWakeLock() {
    try {
      if ('wakeLock' in navigator && document.visibilityState === 'visible') {
        if (wakeLock && !wakeLock.released) return;
        const lock = await navigator.wakeLock.request('screen');
        wakeLock = lock;
        lock.addEventListener('release', () => {
          if (wakeLock === lock) wakeLock = null;
        });
      }
    } catch (e) {}
  }

  function releaseWakeLock() {
    if (wakeLock) {
      const lock = wakeLock;
      wakeLock = null;
      lock.release().catch(() => {});
    }
  }

  function handleForegroundWakeLock() {
    if (isNavigating && document.visibilityState === 'visible') {
      requestWakeLock();
    }
  }

  document.addEventListener('visibilitychange', handleForegroundWakeLock);
  window.addEventListener('pageshow', handleForegroundWakeLock);
  window.addEventListener('focus', handleForegroundWakeLock);

  // --- ルートデータの同期 ---
  function setRouteData(latlngs, roadMeta, steps) {
    activeLatLngs = latlngs || [];
    activeMeta = roadMeta || [];
    activeSteps = steps || [];
    cumDistM = [0];
    for (let i = 1; i < activeLatLngs.length; i++) {
      const d = Routing.haversineMeters(
        activeLatLngs[i - 1][0],
        activeLatLngs[i - 1][1],
        activeLatLngs[i][0],
        activeLatLngs[i][1]
      );
      cumDistM.push(cumDistM[i - 1] + d);
    }
    totalRouteM = cumDistM.length > 0 ? cumDistM[cumDistM.length - 1] : 0;
    alerted150StepIdx = -1;
    alerted30StepIdx = -1;
    offRouteStreak = 0;
    hasPlayedRedAlert = false;
    hasEnteredRoute = false;
    hasArrived = false;
    isInitialProgressEval = false;
    suppressInitialChimeUntil = 0;
    alertedCrossingKeys = new Set();
    clearCrossingAlert();
    isAutoTurnZoomed = false;
    activeZoomStepIdx = -1;
    turnZoomHoldUntilTime = 0;
  }

  function setLevelCrossings(crossings) {
    activeCrossings = Array.isArray(crossings) ? crossings : [];
    alertedCrossingKeys = new Set();
  }

  function clearCrossingAlert() {
    if (crossingTimers.length > 0) {
      crossingTimers.forEach(t => clearTimeout(t));
      crossingTimers = [];
    }
    const app = document.getElementById('app');
    if (app) app.classList.remove('nav-crossing-orange');
  }

  function triggerCrossingAlert() {
    clearCrossingAlert();
    const app = document.getElementById('app');
    if (!app) return;

    // 0.0秒：オレンジ枠 ON ＋ 三角波1回目
    app.classList.add('nav-crossing-orange');
    playChime('crossing');

    // 1.0秒：オレンジ枠 OFF
    crossingTimers.push(setTimeout(() => {
      app.classList.remove('nav-crossing-orange');
    }, 1000));

    // 2.0秒：オレンジ枠 ON ＋ 三角波2回目
    crossingTimers.push(setTimeout(() => {
      if (app.classList.contains('mode-screen-4')) return;
      app.classList.add('nav-crossing-orange');
      playChime('crossing');
    }, 2000));

    // 3.0秒：オレンジ枠 OFF（演出完了）
    crossingTimers.push(setTimeout(() => {
      app.classList.remove('nav-crossing-orange');
      crossingTimers = [];
    }, 3000));
  }

  function updateGmapRecoveryLabel(isDirectDest) {
    const span = document.querySelector('#s4-recover-box .btn-gmap-huge span');
    if (span) {
      span.textContent = isDirectDest ? '目的地へ直接ルート案内' : '元のルート上の主要道へ復帰';
    }
  }

  function getPointAtRouteDistance(distM) {
    if (!activeLatLngs || activeLatLngs.length === 0) return null;
    if (distM <= 0) return activeLatLngs[0];
    if (distM >= totalRouteM) return activeLatLngs[activeLatLngs.length - 1];

    let idx = 0;
    while (idx < cumDistM.length - 2 && cumDistM[idx + 1] < distM) {
      idx++;
    }
    const segStart = cumDistM[idx];
    const segEnd = cumDistM[idx + 1] || segStart + 1;
    const ratio = Math.max(0, Math.min(1, (distM - segStart) / Math.max(1, segEnd - segStart)));
    const a = activeLatLngs[idx];
    const b = activeLatLngs[idx + 1] || a;
    return [
      a[0] + (b[0] - a[0]) * ratio,
      a[1] + (b[1] - a[1]) * ratio
    ];
  }

  function getLookaheadBearingOnRoute(progressM, lookaheadM = 45) {
    if (!activeLatLngs || activeLatLngs.length < 2) return null;
    const p1 = getPointAtRouteDistance(progressM);
    const p2 = getPointAtRouteDistance(Math.min(totalRouteM, progressM + lookaheadM));
    if (!p1 || !p2) return null;
    if (Routing.haversineMeters(p1[0], p1[1], p2[0], p2[1]) < 5) return null;
    return Routing.bearingDeg(p1[0], p1[1], p2[0], p2[1]);
  }

  // --- 自車マーカー描画 ＆ 安定化ヘディングアップ回転 ---
  function createCarIcon(deg) {
    return L.divIcon({
      className: '',
      html: `<div style="width:36px;height:36px;transform:rotate(${deg.toFixed(1)}deg);display:flex;align-items:center;justify-content:center;">
        <svg width="32" height="32" viewBox="0 0 32 32">
          <polygon points="16,2 28,28 16,22 4,28" fill="#111827" stroke="#ffffff" stroke-width="2.5" stroke-linejoin="round"/>
        </svg>
      </div>`,
      iconSize: [36, 36],
      iconAnchor: [18, 18]
    });
  }

  function syncDisplayHeading(reset = false) {
    if (reset) {
      displayHeading = smoothedHeading;
      return;
    }
    const normDisplay = ((displayHeading % 360) + 360) % 360;
    const step = Routing.angleDiffDeg(normDisplay, smoothedHeading);
    displayHeading += step;
  }

  function syncMapDragging(map, shouldRotate, isDrawingMode) {
    if (!map || !map.dragging) return;
    if (isDrawingMode || shouldRotate) {
      map.dragging.disable();
    } else {
      map.dragging.enable();
    }
  }

  function clearFollowResumeTimer() {
    if (followResumeTimer !== null) {
      clearTimeout(followResumeTimer);
      followResumeTimer = null;
    }
  }

  function pauseAutoFollow() {
    isUserPanning = true;
    clearFollowResumeTimer();
  }

  function scheduleFollowResume() {
    clearFollowResumeTimer();
    followResumeTimer = setTimeout(() => {
      followResumeTimer = null;
      if (!isNavigating) return;
      isUserPanning = false;
      const ctx = window.App ? window.App.getMapContext() : null;
      if (ctx && (ctx.currentScreen === 3 || ctx.currentScreen === 4)) {
        syncDisplayHeading(false);
        updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode, true);
      }
    }, FOLLOW_RESUME_DELAY_MS);
  }

  function isInteractivePanTarget(target) {
    if (!target || typeof target.closest !== 'function') return false;
    return Boolean(target.closest(
      'button, input, select, textarea, a, .nav-menu-dropdown, #top-right-tools, #s3-top-left-status, #s3-bottom-left-tools, #nav-bottom-dock, #draw-banner, #gps-badge, #radius-popup, .modal-backdrop'
    ));
  }

  function canStartCustomPan(target) {
    if (!isNavigating) return false;
    const ctx = window.App ? window.App.getMapContext() : null;
    if (!ctx || (ctx.currentScreen !== 3 && ctx.currentScreen !== 4)) return false;
    if (!headingUp || tempNorthUp || ctx.isDrawingMode || ctx.isAddingWaypoint) return false;
    const menuDd = document.getElementById('nav-menu-dropdown');
    if (menuDd && menuDd.style.display !== 'none') return false;
    if (isInteractivePanTarget(target)) return false;
    return true;
  }

  function bindCustomPanEvents() {
    if (customPanBound) return;
    const stage = document.getElementById('map-stage');
    if (!stage) return;
    customPanBound = true;

    const startDrag = (clientX, clientY, target) => {
      if (!canStartCustomPan(target)) return false;
      isCustomPanning = true;
      panLastX = clientX;
      panLastY = clientY;
      panMoved = false;
      return true;
    };

    const moveDrag = (clientX, clientY) => {
      if (!isCustomPanning) return false;
      const ctx = window.App ? window.App.getMapContext() : null;
      if (!ctx || !ctx.map || (ctx.currentScreen !== 3 && ctx.currentScreen !== 4) || !headingUp || tempNorthUp || ctx.isDrawingMode || ctx.isAddingWaypoint) {
        isCustomPanning = false;
        return false;
      }
      const screenDx = clientX - panLastX;
      const screenDy = clientY - panLastY;
      panLastX = clientX;
      panLastY = clientY;
      if (!panMoved && Math.hypot(screenDx, screenDy) < 2) return false;
      if (!panMoved) {
        panMoved = true;
        pauseAutoFollow();
      }
      const rad = (displayHeading * Math.PI) / 180;
      const cos = Math.cos(rad);
      const sin = Math.sin(rad);
      const mapDx = screenDx * cos - screenDy * sin;
      const mapDy = screenDx * sin + screenDy * cos;
      if (typeof ctx.map.panBy === 'function') {
        ctx.map.panBy([-mapDx, -mapDy], { animate: false });
      }
      return true;
    };

    const endDrag = () => {
      if (!isCustomPanning) return;
      const didMove = panMoved;
      isCustomPanning = false;
      panMoved = false;
      if (didMove) {
        scheduleFollowResume();
      }
    };

    stage.addEventListener('touchstart', (e) => {
      if (!e.touches || e.touches.length !== 1) {
        // 2本指ピンチ等はカスタムパンを発動しない
        if (isCustomPanning) {
          isCustomPanning = false;
          if (panMoved) {
            panMoved = false;
            scheduleFollowResume();
          }
        }
        return;
      }
      const t = e.touches[0];
      startDrag(t.clientX, t.clientY, e.target);
    }, { passive: true });

    stage.addEventListener('touchmove', (e) => {
      if (!isCustomPanning) return;
      if (!e.touches || e.touches.length !== 1) {
        isCustomPanning = false;
        if (panMoved) {
          panMoved = false;
          scheduleFollowResume();
        }
        return;
      }
      const t = e.touches[0];
      if (moveDrag(t.clientX, t.clientY) && e.cancelable) {
        e.preventDefault();
      }
    }, { passive: false });

    stage.addEventListener('touchend', endDrag, { passive: true });
    stage.addEventListener('touchcancel', endDrag, { passive: true });

    stage.addEventListener('mousedown', (e) => {
      if (e.button !== 0) return;
      startDrag(e.clientX, e.clientY, e.target);
    });
    window.addEventListener('mousemove', (e) => {
      if (!isCustomPanning) return;
      moveDrag(e.clientX, e.clientY);
    });
    window.addEventListener('mouseup', endDrag);
  }

  function bindMapPanEvents(map) {
    if (mapPanEventsBound || !map || typeof map.on !== 'function') return;
    mapPanEventsBound = true;
    map.on('dragstart', () => {
      if (!isNavigating) return;
      const ctx = window.App ? window.App.getMapContext() : null;
      if (!ctx || (ctx.currentScreen !== 3 && ctx.currentScreen !== 4) || ctx.isDrawingMode) return;
      pauseAutoFollow();
    });
    map.on('dragend', () => {
      if (isNavigating && isUserPanning) {
        scheduleFollowResume();
      }
    });
    map.on('zoomstart', () => {
      if (isNavigating && isUserPanning) {
        clearFollowResumeTimer();
      }
    });
    map.on('zoomend', () => {
      if (isNavigating && isUserPanning) {
        scheduleFollowResume();
      }
    });
  }

  function computeCenteredTargetLatLng(map, lat, lng, shouldRotate, zoom) {
    if (!shouldRotate || typeof map.project !== 'function' || typeof map.unproject !== 'function') {
      return [lat, lng];
    }
    const stage = document.getElementById('map-stage');
    const stageHeight = (stage && stage.clientHeight) || window.innerHeight || 812;
    const offsetPx = stageHeight * 0.15;
    const rad = (smoothedHeading * Math.PI) / 180;
    const carPx = map.project([lat, lng], zoom);
    const shifted = map.unproject(
      [carPx.x + Math.sin(rad) * offsetPx, carPx.y - Math.cos(rad) * offsetPx],
      zoom
    );
    return [shifted.lat, shifted.lng];
  }

  function updateCarAndRotation(map, carLayerGroup, screenNum, isDrawingMode, forceInvalidate = false, targetZoom = null) {
    if (!currentPos || !map || !carLayerGroup) return;

    const app = document.getElementById('app');
    const wrap = document.getElementById('map-rotate-wrap');
    const shouldRotate = (screenNum === 3 || screenNum === 4) && headingUp && !tempNorthUp && !isDrawingMode;

    syncMapDragging(map, shouldRotate, isDrawingMode);

    const icon = createCarIcon(smoothedHeading);
    if (!carMarker) {
      carMarker = L.marker([currentPos.lat, currentPos.lng], { icon, zIndexOffset: 1000 }).addTo(carLayerGroup);
    } else {
      carMarker.setLatLng([currentPos.lat, currentPos.lng]);
      carMarker.setIcon(icon);
    }

    // ユーザーの手動スワイプ・追従一時停止中は地図移動・自動ズーム・回転を保留
    if (isUserPanning && (screenNum === 3 || screenNum === 4) && !isDrawingMode && !forceInvalidate) {
      if (targetZoom !== null) {
        pendingTargetZoom = targetZoom;
      }
      return;
    }

    const hadHeadingUpClass = app.classList.contains('heading-up');
    const needsInvalidate = forceInvalidate || hadHeadingUpClass !== shouldRotate || lastHeadingUpApplied !== shouldRotate;

    if (shouldRotate) {
      if (!hadHeadingUpClass) {
        syncDisplayHeading(true);
      }
      app.classList.add('heading-up');
      wrap.style.transform = `rotate(${(-displayHeading).toFixed(1)}deg)`;
    } else {
      app.classList.remove('heading-up');
      wrap.style.transform = 'rotate(0deg)';
    }

    if (needsInvalidate) {
      lastHeadingUpApplied = shouldRotate;
      map.invalidateSize({ animate: false });
    }

    if (screenNum === 3 || screenNum === 4) {
      const currentZoom = typeof map.getZoom === 'function' ? map.getZoom() : BASE_ZOOM;
      const requestedZoom = targetZoom !== null ? targetZoom : pendingTargetZoom;
      pendingTargetZoom = null;

      let zoom = currentZoom;
      if (requestedZoom !== null) {
        zoom = requestedZoom === TURN_ZOOM ? Math.max(currentZoom, TURN_ZOOM) : requestedZoom;
      }

      const zoomChanged = zoom !== currentZoom;
      const targetCenter = computeCenteredTargetLatLng(map, currentPos.lat, currentPos.lng, shouldRotate, zoom);
      if (needsInvalidate || zoomChanged) {
        map.setView(targetCenter, zoom, { animate: false });
      } else {
        map.panTo(targetCenter, { animate: true, duration: 0.4 });
      }
    }
  }

  function toggleHeadingMode() {
    headingUp = !headingUp;
    isUserPanning = false;
    isCustomPanning = false;
    clearFollowResumeTimer();
    const btn = document.getElementById('btn-heading-mode');
    if (btn) btn.textContent = headingUp ? '🧭 進行方向上' : '🧭 北上固定';
    const ctx = window.App ? window.App.getMapContext() : null;
    if (ctx) {
      updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode, true);
    }
  }

  function setTempNorthUp(enabled) {
    tempNorthUp = Boolean(enabled);
    const ctx = window.App ? window.App.getMapContext() : null;
    if (ctx) {
      updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode, true);
    }
  }

  // --- ナビ開始・終了 ---
  async function start(startPoint) {
    unlockAudio();
    await requestWakeLock();
    isNavigating = true;
    tempNorthUp = false;
    manualOverridePhase = null;
    isAutoTurnZoomed = false;
    activeZoomStepIdx = -1;
    turnZoomHoldUntilTime = 0;
    offRouteStreak = 0;
    hasPlayedRedAlert = false;
    hasEnteredRoute = false;
    hasArrived = false;
    isInitialProgressEval = true;
    suppressInitialChimeUntil = Date.now() + 3000;
    alerted150StepIdx = -1;
    alerted30StepIdx = -1;
    alertedCrossingKeys = new Set();
    clearCrossingAlert();
    updateGmapRecoveryLabel(false);
    lastHeadingUpApplied = null;
    pendingTargetZoom = null;
    isUserPanning = false;
    isCustomPanning = false;
    clearFollowResumeTimer();

    if (activeLatLngs.length >= 2) {
      const initBearing = getLookaheadBearingOnRoute(0, 50);
      smoothedHeading = initBearing !== null
        ? initBearing
        : Routing.bearingDeg(activeLatLngs[0][0], activeLatLngs[0][1], activeLatLngs[1][0], activeLatLngs[1][1]);
    }
    syncDisplayHeading(true);
    currentPos = {
      lat: startPoint.lat,
      lng: startPoint.lng,
      heading: smoothedHeading,
      speedMps: 0,
      accuracy: 10
    };

    const ctx = window.App.getMapContext();
    bindCustomPanEvents();
    bindMapPanEvents(ctx.map);
    const evalRes = evaluateProgress(currentPos.lat, currentPos.lng, currentPos.accuracy);
    const initZoom = (evalRes && evalRes.targetZoom) || BASE_ZOOM;
    updateCarAndRotation(ctx.map, ctx.carLayerGroup, 3, false, true, initZoom);
    startGpsWatch();
  }

  function stop() {
    isNavigating = false;
    tempNorthUp = false;
    manualOverridePhase = null;
    isAutoTurnZoomed = false;
    activeZoomStepIdx = -1;
    turnZoomHoldUntilTime = 0;
    lastHeadingUpApplied = null;
    pendingTargetZoom = null;
    isUserPanning = false;
    isCustomPanning = false;
    hasEnteredRoute = false;
    hasArrived = false;
    isInitialProgressEval = false;
    suppressInitialChimeUntil = 0;
    alertedCrossingKeys = new Set();
    clearCrossingAlert();
    updateGmapRecoveryLabel(false);
    clearFollowResumeTimer();
    stopGpsWatch();
    stopSimDrive();
    releaseWakeLock();

    const ctx = window.App ? window.App.getMapContext() : null;
    if (ctx && ctx.map && !ctx.isDrawingMode) {
      syncMapDragging(ctx.map, false, false);
    }

    const app = document.getElementById('app');
    app.classList.remove('heading-up', 'nav-yellow', 'nav-green', 'nav-crossing-orange');
    const wrap = document.getElementById('map-rotate-wrap');
    if (wrap) wrap.style.transform = 'rotate(0deg)';
    if (carMarker) {
      carMarker.remove();
      carMarker = null;
    }
  }

  // --- 実機GPS watchPosition ---
  function startGpsWatch() {
    stopGpsWatch();
    const badge = document.getElementById('gps-badge');
    if (!navigator.geolocation) {
      if (badge) badge.textContent = 'GPS非対応';
      return;
    }
    if (badge) badge.textContent = 'GPS測位中...';

    watchId = navigator.geolocation.watchPosition(
      (pos) => {
        if (simTimer) return;
        const { latitude, longitude, heading, speed, accuracy } = pos.coords;
        onNewPosition(latitude, longitude, heading, speed, accuracy, false);
      },
      (err) => {
        if (!badge) return;
        if (err.code === 1) {
          badge.textContent = 'GPS許可オフ(設定確認)';
        } else {
          badge.textContent = `GPS待機(${err.code})`;
        }
      },
      { enableHighAccuracy: true, maximumAge: 1000, timeout: 10000 }
    );
  }

  function stopGpsWatch() {
    if (watchId !== null && navigator.geolocation) {
      navigator.geolocation.clearWatch(watchId);
      watchId = null;
    }
  }

  function formatSimSpeedBadge() {
    const label = simSpeedMultiplier === 2 ? '2倍' : `${simSpeedMultiplier.toFixed(1)}倍`;
    return `デモ走行 ${label}`;
  }

  function onNewPosition(lat, lng, rawHeading, speedMps, accuracy, isSim = false, forceInvalidate = false) {
    if (!isNavigating) return;

    let routeLookaheadHeading = null;
    let targetZoom = null;
    if (!manualOverridePhase) {
      const evalRes = evaluateProgress(lat, lng, accuracy || 15);
      if (evalRes) {
        routeLookaheadHeading = evalRes.heading;
        targetZoom = evalRes.targetZoom;
      }
    }

    let targetHeading = smoothedHeading;
    const effectiveSpeed = speedMps || 0;

    if (isSim && typeof routeLookaheadHeading === 'number') {
      targetHeading = routeLookaheadHeading;
    } else if (!isSim && effectiveSpeed < 2.2) {
      targetHeading = smoothedHeading;
    } else if (typeof routeLookaheadHeading === 'number') {
      targetHeading = routeLookaheadHeading;
    } else if (typeof rawHeading === 'number' && !Number.isNaN(rawHeading) && effectiveSpeed >= 2.2) {
      targetHeading = rawHeading;
    } else if (currentPos) {
      const movedM = Routing.haversineMeters(currentPos.lat, currentPos.lng, lat, lng);
      if (movedM > 12) {
        targetHeading = Routing.bearingDeg(currentPos.lat, currentPos.lng, lat, lng);
      }
    }

    const diff = Routing.angleDiffDeg(smoothedHeading, targetHeading);
    if (Math.abs(diff) >= 4) {
      const factor = isSim ? 0.28 : 0.35;
      const maxStep = isSim ? 18 : 24;
      const stepDeg = Math.max(-maxStep, Math.min(maxStep, diff * factor));
      smoothedHeading = (smoothedHeading + stepDeg + 360) % 360;
      syncDisplayHeading(false);
    }

    currentPos = {
      lat,
      lng,
      heading: smoothedHeading,
      speedMps: effectiveSpeed,
      accuracy: accuracy || 15
    };

    const badge = document.getElementById('gps-badge');
    if (badge) {
      if (isSim || simTimer) {
        badge.textContent = formatSimSpeedBadge();
      } else {
        const kmh = Math.round(effectiveSpeed * 3.6);
        badge.textContent = `GPS ±${Math.round(accuracy || 0)}m / ${kmh}km/h`;
      }
    }

    const ctx = window.App.getMapContext();
    updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode, forceInvalidate, targetZoom);
  }

  // --- ルート追従判定（通常 → 黄色接近 → 赤逸脱） ---
  function evaluateProgress(lat, lng, accuracy) {
    if (activeLatLngs.length < 2) return { heading: null, targetZoom: null };

    let bestDist = Infinity;
    let bestSegIdx = 0;
    let bestT = 0;

    for (let i = 0; i < activeLatLngs.length - 1; i++) {
      const a = activeLatLngs[i];
      const b = activeLatLngs[i + 1];
      const seg = Routing.pointToSegmentMeters(lat, lng, a[0], a[1], b[0], b[1]);
      if (seg.dist < bestDist) {
        bestDist = seg.dist;
        bestSegIdx = i;
        bestT = seg.t;
      }
    }

    closestRouteIdx = bestSegIdx;
    const segLen = cumDistM[bestSegIdx + 1] - cumDistM[bestSegIdx];
    const progressM = cumDistM[bestSegIdx] + segLen * bestT;
    const remainM = Math.max(0, totalRouteM - progressM);

    const ctx = window.App.getMapContext();
    const app = document.getElementById('app');
    const nowMs = Date.now();
    const suppressChimeNow = isInitialProgressEval || nowMs < suppressInitialChimeUntil;
    isInitialProgressEval = false;

    const mainEl = document.getElementById('s3-turn-main');
    const subEl = document.getElementById('s3-turn-sub');
    const remainEl = document.getElementById('s3-remain');

    // 0. 目的地到着（緑枠）＆ 到着後の離脱（赤枠）判定（通常の逸脱判定より先に評価）
    const appState = window.App && window.App.getState ? window.App.getState() : null;
    const stateDestPt = appState && appState.dest &&
      typeof appState.dest.lat === 'number' && typeof appState.dest.lng === 'number' &&
      Number.isFinite(appState.dest.lat) && Number.isFinite(appState.dest.lng)
      ? [appState.dest.lat, appState.dest.lng]
      : null;
    const routeEndPt = activeLatLngs[activeLatLngs.length - 1];
    const distToStateDestM = stateDestPt ? Routing.haversineMeters(lat, lng, stateDestPt[0], stateDestPt[1]) : Infinity;
    const distToRouteEndM = routeEndPt ? Routing.haversineMeters(lat, lng, routeEndPt[0], routeEndPt[1]) : Infinity;
    const distToDestM = Math.min(distToStateDestM, distToRouteEndM);

    if (distToDestM <= 30) {
      hasArrived = true;
      hasEnteredRoute = true;
      offRouteStreak = 0;
      hasPlayedRedAlert = false;
      if (ctx.currentScreen === 4) {
        window.App.goToScreen(3);
      }
      app.classList.remove('nav-yellow');
      app.classList.add('nav-green');
      if (mainEl) mainEl.textContent = '目的地に到着';
      if (subEl) subEl.textContent = '終了ボタンでナビを終了';
      if (remainEl) remainEl.textContent = '0.0km';
      return { heading: null, targetZoom: null };
    }

    if (hasArrived) {
      const departDistM = Number.isFinite(distToStateDestM) ? distToStateDestM : distToRouteEndM;
      if (departDistM >= 65) {
        app.classList.remove('nav-green', 'nav-yellow');
        clearCrossingAlert();
        updateGmapRecoveryLabel(true);
        if (ctx.currentScreen !== 4) {
          window.App.goToScreen(4);
        }
        if (!hasPlayedRedAlert) {
          playChime('red');
          hasPlayedRedAlert = true;
        }
      }
      return { heading: null, targetZoom: null };
    }

    app.classList.remove('nav-green');
    updateGmapRecoveryLabel(false);

    // 1. 逸脱（コースアウト）判定（一度でも正規ルート35m以内に入った後のみ発動）
    if (bestDist <= 35) {
      hasEnteredRoute = true;
      offRouteStreak = 0;
      hasPlayedRedAlert = false;
      if (ctx.currentScreen === 4) {
        window.App.goToScreen(3);
      }
    } else if (hasEnteredRoute && accuracy <= 75 && bestDist > 50) {
      offRouteStreak++;
      if (offRouteStreak >= 2 || bestDist > 75) {
        clearCrossingAlert();
        updateGmapRecoveryLabel(false);
        if (ctx.currentScreen !== 4) {
          window.App.goToScreen(4);
        }
        if (!hasPlayedRedAlert) {
          playChime('red');
          hasPlayedRedAlert = true;
        }
        return { heading: null, targetZoom: null };
      }
    }

    // 1.5. 踏切100m手前通知（未通知の踏切に入ったらオレンジ点滅＋三角波2回）
    for (let i = 0; i < activeCrossings.length; i++) {
      const c = activeCrossings[i];
      const remToCrossM = c.distFromStartM - progressM;
      if (remToCrossM > 0 && remToCrossM <= 100) {
        const cKey = `${c.id || i}_${Math.round(c.distFromStartM)}`;
        if (!alertedCrossingKeys.has(cKey)) {
          alertedCrossingKeys.add(cKey);
          if (!suppressChimeNow) {
            triggerCrossingAlert();
          }
        }
      }
    }

    // 2. 次の案内ステップ検索（通過直後に切り替わるよう distFromStartM > progressM で判定）
    let nextStepIdx = activeSteps.findIndex(s => s.distFromStartM > progressM);
    if (nextStepIdx < 0) nextStepIdx = activeSteps.length - 1;
    const nextStep = activeSteps[nextStepIdx] || {
      distFromStartM: totalRouteM,
      action: '直進維持',
      roadName: ''
    };

    const distToTurnM = Math.max(0, nextStep.distFromStartM - progressM);
    const distLabel =
      distToTurnM >= 1000
        ? `${(distToTurnM / 1000).toFixed(1)}km先`
        : `${Math.max(10, Math.round(distToTurnM / 10) * 10)}m先`;

    if (mainEl) {
      mainEl.textContent =
        distToTurnM <= 25 && nextStep.action === '目的地に到着'
          ? '目的地周辺に到着'
          : `${distLabel} ${nextStep.action}`;
    }
    if (subEl) {
      subEl.textContent = nextStep.roadName ? `${nextStep.roadName}（幹線優先）` : '主要道路優先ルート走行中';
    }
    if (remainEl) {
      remainEl.textContent = `${(remainM / 1000).toFixed(1)}km`;
    }

    // 3. 黄色枠（300m手前開始／通過直後解除）・自動ズーム（150m手前開始／通過後3秒解除）・チャイム（150m＆30m）
    const isFinalArrival = nextStep.action === '目的地に到着' && distToTurnM <= 150;
    const isApproachingYellow = (distToTurnM <= 300 && distToTurnM > 0) || isFinalArrival;
    const isApproachingZoom = (distToTurnM <= 150 && distToTurnM > 0) || isFinalArrival;

    if (isApproachingYellow) {
      app.classList.add('nav-yellow');
    } else {
      app.classList.remove('nav-yellow');
    }

    if (isApproachingZoom && alerted150StepIdx !== nextStepIdx) {
      if (!suppressChimeNow) {
        playChime('yellow');
      }
      alerted150StepIdx = nextStepIdx;
      if (distToTurnM <= 30) {
        alerted30StepIdx = nextStepIdx;
      }
    } else if (isApproachingZoom && distToTurnM <= 30 && alerted30StepIdx !== nextStepIdx) {
      if (!suppressChimeNow) {
        playChime('yellow');
      }
      alerted30StepIdx = nextStepIdx;
    }

    if (isApproachingZoom) {
      if (activeZoomStepIdx !== nextStepIdx) {
        activeZoomStepIdx = nextStepIdx;
        turnZoomHoldUntilTime = 0;
      }
    } else if (activeZoomStepIdx !== -1) {
      const activeStep = activeSteps[activeZoomStepIdx];
      if (!activeStep) {
        activeZoomStepIdx = -1;
        turnZoomHoldUntilTime = 0;
      } else if (progressM >= activeStep.distFromStartM) {
        if (turnZoomHoldUntilTime === 0) {
          turnZoomHoldUntilTime = nowMs + 3000;
        }
      } else if (activeStep.distFromStartM - progressM > 160) {
        activeZoomStepIdx = -1;
        turnZoomHoldUntilTime = 0;
      }
    }

    const shouldKeepTurnZoom =
      isApproachingZoom ||
      (activeZoomStepIdx !== -1 && (turnZoomHoldUntilTime === 0 || nowMs < turnZoomHoldUntilTime));

    let targetZoom = null;
    if (shouldKeepTurnZoom) {
      if (!isAutoTurnZoomed) {
        targetZoom = TURN_ZOOM;
        isAutoTurnZoomed = true;
      }
    } else if (isAutoTurnZoomed) {
      targetZoom = BASE_ZOOM;
      isAutoTurnZoomed = false;
      activeZoomStepIdx = -1;
      turnZoomHoldUntilTime = 0;
    }

    const heading = bestDist <= 35 ? getLookaheadBearingOnRoute(progressM, 45) : null;
    return { heading, targetZoom };
  }

  // --- 室内テスト切替（通常 / 接近 / 逸脱） ---
  function setManualPhase(phase) {
    stopSimDrive();
    manualOverridePhase = phase === 'auto' ? null : phase;
    isUserPanning = false;
    isCustomPanning = false;
    clearFollowResumeTimer();
    pendingTargetZoom = null;
    const app = document.getElementById('app');
    const ctx = window.App.getMapContext();

    if (phase === 'normal') {
      hasArrived = false;
      clearCrossingAlert();
      window.App.goToScreen(3);
      app.classList.remove('nav-yellow', 'nav-green');
      document.getElementById('s3-turn-main').textContent = '1.2km先 直進維持';
      document.getElementById('s3-turn-sub').textContent = '通常走行中（白黒シンプル表示）';
      isAutoTurnZoomed = false;
      activeZoomStepIdx = -1;
      turnZoomHoldUntilTime = 0;
      if (currentPos) {
        updateCarAndRotation(ctx.map, ctx.carLayerGroup, 3, false, true, BASE_ZOOM);
      } else {
        ctx.map.setView(ctx.map.getCenter(), BASE_ZOOM, { animate: false });
      }
    } else if (phase === 'yellow') {
      hasArrived = false;
      clearCrossingAlert();
      window.App.goToScreen(3);
      app.classList.remove('nav-green');
      app.classList.add('nav-yellow');
      document.getElementById('s3-turn-main').textContent = '100m先 右折';
      document.getElementById('s3-turn-sub').textContent = '交差点一時拡大中（黄色＋2音チャイム）';
      isAutoTurnZoomed = true;
      if (currentPos) {
        updateCarAndRotation(ctx.map, ctx.carLayerGroup, 3, false, true, TURN_ZOOM);
      } else {
        ctx.map.setView(ctx.map.getCenter(), TURN_ZOOM, { animate: false });
      }
      playChime('yellow');
    } else if (phase === 'red') {
      clearCrossingAlert();
      window.App.goToScreen(4);
      if (currentPos) {
        updateCarAndRotation(ctx.map, ctx.carLayerGroup, 4, false, true);
      } else {
        syncMapDragging(ctx.map, headingUp && !tempNorthUp, false);
      }
      playChime('red');
    }
  }

  // --- 室内走行デモ（自動GPSシミュレーション・1.0/1.5/2倍速切替） ---
  function runSimStep(isFirstStep = false) {
    if (!isNavigating || activeLatLngs.length < 2) {
      stopSimDrive();
      return;
    }
    simDistM = isFirstStep
      ? Math.min(totalRouteM, SIM_STEP_ADVANCE_M)
      : Math.min(totalRouteM, simDistM + SIM_STEP_ADVANCE_M);

    const posPt = getPointAtRouteDistance(simDistM) || activeLatLngs[0];
    const lookaheadHeading = getLookaheadBearingOnRoute(simDistM, 45);
    if (isFirstStep && typeof lookaheadHeading === 'number') {
      smoothedHeading = lookaheadHeading;
      syncDisplayHeading(true);
    }
    onNewPosition(posPt[0], posPt[1], lookaheadHeading, 13.9, 5, true, isFirstStep);

    if (simDistM >= totalRouteM) {
      stopSimDrive();
    }
  }

  function startSimTimer() {
    if (simTimer) {
      clearInterval(simTimer);
      simTimer = null;
    }
    const intervalMs = Math.round(SIM_BASE_INTERVAL_MS / simSpeedMultiplier);
    simTimer = setInterval(() => runSimStep(false), intervalMs);
  }

  function cycleSimSpeed() {
    if (!simTimer) return; // 通常GPS測位時は無効
    const idx = SIM_SPEED_STEPS.indexOf(simSpeedMultiplier);
    simSpeedMultiplier = SIM_SPEED_STEPS[(idx + 1) % SIM_SPEED_STEPS.length];
    const badge = document.getElementById('gps-badge');
    if (badge) badge.textContent = formatSimSpeedBadge();
    startSimTimer();
  }

  function toggleSimDrive() {
    if (simTimer) {
      stopSimDrive();
      return;
    }
    if (activeLatLngs.length < 2) {
      alert('ルートが計算されていません。');
      return;
    }

    manualOverridePhase = null;
    isUserPanning = false;
    isCustomPanning = false;
    hasEnteredRoute = true; // 走行デモはルート上スタートのため即座に逸脱判定可能
    hasArrived = false;
    isInitialProgressEval = false;
    suppressInitialChimeUntil = 0;
    alertedCrossingKeys = new Set();
    clearCrossingAlert();
    updateGmapRecoveryLabel(false);
    clearFollowResumeTimer();
    pendingTargetZoom = null;
    if (!isNavigating) isNavigating = true;
    const ctx = window.App ? window.App.getMapContext() : null;
    if (ctx && ctx.map) {
      bindCustomPanEvents();
      bindMapPanEvents(ctx.map);
    }
    if (ctx && ctx.currentScreen !== 3) {
      window.App.goToScreen(3);
    }

    simSpeedMultiplier = 1;
    simDistM = 0;

    const btn = document.getElementById('btn-sim-drive');
    if (btn) {
      btn.textContent = '■ 停止';
      btn.classList.add('running');
    }
    const badge = document.getElementById('gps-badge');
    if (badge) {
      badge.classList.add('sim-active');
      badge.textContent = formatSimSpeedBadge();
    }

    startSimTimer();
    runSimStep(true); // 開始直後の1ステップ目は待ち時間なく即時描画
  }

  function stopSimDrive() {
    const wasRunning = Boolean(simTimer);
    if (simTimer) {
      clearInterval(simTimer);
      simTimer = null;
    }
    const btn = document.getElementById('btn-sim-drive');
    if (btn) {
      btn.textContent = '▶ 走行デモ';
      btn.classList.remove('running');
    }
    const badge = document.getElementById('gps-badge');
    if (badge) {
      badge.classList.remove('sim-active');
      if (wasRunning && isNavigating) {
        badge.textContent = 'GPS測位中...';
      }
    }
  }

  // --- 画面④：Googleマップへピンポイント復帰地点を渡して起動 ---
  function findRecoveryTargetOnRoute(aheadMeters = 700) {
    if (!activeLatLngs || activeLatLngs.length === 0) return null;
    const baseDist = cumDistM[closestRouteIdx] || 0;
    const targetDist = Math.min(totalRouteM, baseDist + aheadMeters);

    let targetIdx = closestRouteIdx;
    for (let i = closestRouteIdx; i < cumDistM.length; i++) {
      targetIdx = i;
      if (cumDistM[i] >= targetDist) break;
    }

    for (let j = targetIdx; j < Math.min(activeLatLngs.length, targetIdx + 12); j++) {
      const m = activeMeta[j];
      if (m && /^(motorway|trunk|primary|secondary|tertiary)/.test(m.highway || '')) {
        targetIdx = j;
        break;
      }
    }
    return { index: targetIdx, latlng: activeLatLngs[targetIdx] };
  }

  function launchGoogleMapsRecovery() {
    const state = window.App.getState();
    const hasStateDest =
      state &&
      state.dest &&
      typeof state.dest.lat === 'number' &&
      typeof state.dest.lng === 'number' &&
      Number.isFinite(state.dest.lat) &&
      Number.isFinite(state.dest.lng);

    let destLat;
    let destLng;
    if (hasArrived && hasStateDest) {
      // 到着後の離脱による赤枠時は、ルート上の手前点ではなく目的地座標を直接指定
      destLat = state.dest.lat;
      destLng = state.dest.lng;
    } else {
      const target = findRecoveryTargetOnRoute(700);
      destLat = target ? target.latlng[0] : (hasStateDest ? state.dest.lat : '');
      destLng = target ? target.latlng[1] : (hasStateDest ? state.dest.lng : '');
    }

    let url = `https://www.google.com/maps/dir/?api=1&destination=${destLat},${destLng}&travelmode=driving`;
    if (currentPos) {
      url += `&origin=${currentPos.lat},${currentPos.lng}`;
    }
    if (window.App && window.App.openExternalUrl) {
      window.App.openExternalUrl(url, true);
    } else {
      window.location.href = url;
    }
  }

  // --- 画面④：「解禁」ボタンによる自作リルート ---
  async function triggerFreeModeReroute() {
    const state = window.App.getState();
    const origin = currentPos ? [currentPos.lat, currentPos.lng] : [state.start.lat, state.start.lng];
    const target = findRecoveryTargetOnRoute(650);
    if (!target) {
      setManualPhase('normal');
      return;
    }

    const spinner = document.getElementById('routing-spinner');
    if (spinner) {
      spinner.textContent = '⏳ 解禁モードで主要道への復帰ルートを計算中...';
      spinner.style.display = 'block';
    }

    try {
      const useHighways = Boolean(state.options && state.options.useHighways === true);
      const leg = await Routing.computeFreeReroute(origin, target.latlng, useHighways);
      const tailLatLngs = activeLatLngs.slice(target.index + 1);
      const tailMeta = activeMeta.slice(target.index + 1);

      const newLatLngs = [...leg.latlngs, ...tailLatLngs];
      const newMeta = [...(leg.roadMeta || []), ...tailMeta];
      const newSteps = Routing.buildTurnSteps(newLatLngs, newMeta);

      state.autoRouteLatLngs = newLatLngs;
      state.routeMeta = newMeta;
      state.routeSteps = newSteps;

      setRouteData(newLatLngs, newMeta, newSteps);
      window.App.redrawRoutePolylineOnly();

      manualOverridePhase = null;
      offRouteStreak = 0;
      hasPlayedRedAlert = false;
      hasEnteredRoute = true;
      hasArrived = false;
      isInitialProgressEval = false;
      suppressInitialChimeUntil = 0;
      updateGmapRecoveryLabel(false);
      isUserPanning = false;
      isCustomPanning = false;
      clearFollowResumeTimer();
      pendingTargetZoom = null;
      window.App.goToScreen(3);
      const evalRes = evaluateProgress(origin[0], origin[1], currentPos ? currentPos.accuracy : 10);
      const rerouteZoom = (evalRes && evalRes.targetZoom) || BASE_ZOOM;
      const ctx = window.App.getMapContext();
      if (ctx) {
        updateCarAndRotation(ctx.map, ctx.carLayerGroup, 3, false, true, rerouteZoom);
      }
    } catch (e) {
      alert('リルート計算に失敗しました。Googleマップ復帰をお使いください。');
    } finally {
      if (spinner) {
        spinner.textContent = '⏳ 幹線道路ルートを計算中...';
        spinner.style.display = 'none';
      }
    }
  }

  function refreshDisplay() {
    const ctx = window.App ? window.App.getMapContext() : null;
    if (ctx) {
      updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode);
    }
  }

  return {
    toggleMute,
    toggleHeadingMode,
    setTempNorthUp,
    refreshDisplay,
    setRouteData,
    setLevelCrossings,
    triggerCrossingAlert,
    start,
    stop,
    setManualPhase,
    toggleSimDrive,
    cycleSimSpeed,
    launchGoogleMapsRecovery,
    triggerFreeModeReroute,
    getCurrentPos: () => currentPos
  };
})();
