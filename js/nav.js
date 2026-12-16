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
  let isNavigating = false;
  let headingUp = true;
  let tempNorthUp = false;

  let carMarker = null;
  let currentPos = null; // { lat, lng, heading, speedMps, accuracy }
  let smoothedHeading = 0;
  let lastHeadingUpApplied = null;

  // ルート進捗管理
  let activeLatLngs = [];
  let activeMeta = [];
  let activeSteps = [];
  let cumDistM = [];
  let totalRouteM = 0;
  let closestRouteIdx = 0;

  let lastAlertedStepIdx = -1;
  let offRouteStreak = 0;
  let hasPlayedRedAlert = false;
  let isAutoTurnZoomed = false;
  let activeZoomStepIdx = -1;
  let turnZoomHoldUntilDistM = 0;
  let turnZoomHoldUntilTime = 0;
  let manualOverridePhase = null;

  const BASE_ZOOM = 15;
  const TURN_ZOOM = 17;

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
    const notes = type === 'yellow' ? [587.33, 880.00] : [392.00, 293.66];
    notes.forEach((freq, idx) => {
      const osc = audioCtx.createOscillator();
      const gain = audioCtx.createGain();
      osc.type = 'sine';
      osc.frequency.setValueAtTime(freq, now + idx * 0.18);
      gain.gain.setValueAtTime(0.001, now + idx * 0.18);
      gain.gain.exponentialRampToValueAtTime(0.26, now + idx * 0.18 + 0.03);
      gain.gain.exponentialRampToValueAtTime(0.001, now + idx * 0.18 + 0.42);
      osc.connect(gain);
      gain.connect(audioCtx.destination);
      osc.start(now + idx * 0.18);
      osc.stop(now + idx * 0.18 + 0.45);
    });
  }

  function toggleMute() {
    isMuted = !isMuted;
    const btn = document.getElementById('btn-mute');
    if (btn) btn.textContent = isMuted ? '🔇 消音' : '🔔 音ON';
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
    lastAlertedStepIdx = -1;
    offRouteStreak = 0;
    hasPlayedRedAlert = false;
    isAutoTurnZoomed = false;
    activeZoomStepIdx = -1;
    turnZoomHoldUntilDistM = 0;
    turnZoomHoldUntilTime = 0;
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

  function updateCarAndRotation(map, carLayerGroup, screenNum, isDrawingMode) {
    if (!currentPos || !map || !carLayerGroup) return;

    const app = document.getElementById('app');
    const wrap = document.getElementById('map-rotate-wrap');
    const shouldRotate = screenNum === 3 && headingUp && !tempNorthUp && !isDrawingMode;

    if (shouldRotate) {
      app.classList.add('heading-up');
      wrap.style.transform = `rotate(${(-smoothedHeading).toFixed(1)}deg)`;
    } else {
      app.classList.remove('heading-up');
      wrap.style.transform = 'rotate(0deg)';
    }

    if (lastHeadingUpApplied !== shouldRotate) {
      lastHeadingUpApplied = shouldRotate;
      map.invalidateSize({ animate: false });
    }

    const icon = createCarIcon(smoothedHeading);
    if (!carMarker) {
      carMarker = L.marker([currentPos.lat, currentPos.lng], { icon, zIndexOffset: 1000 }).addTo(carLayerGroup);
    } else {
      carMarker.setLatLng([currentPos.lat, currentPos.lng]);
      carMarker.setIcon(icon);
    }

    if (screenNum === 3 || screenNum === 4) {
      map.panTo([currentPos.lat, currentPos.lng], { animate: true, duration: 0.4 });
    }
  }

  function toggleHeadingMode() {
    headingUp = !headingUp;
    const btn = document.getElementById('btn-heading-mode');
    if (btn) btn.textContent = headingUp ? '🧭 進行方向上' : '🧭 北上固定';
    const ctx = window.App ? window.App.getMapContext() : null;
    if (ctx) {
      updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode);
    }
  }

  function setTempNorthUp(enabled) {
    tempNorthUp = Boolean(enabled);
    const ctx = window.App ? window.App.getMapContext() : null;
    if (ctx) {
      updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode);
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
    turnZoomHoldUntilDistM = 0;
    turnZoomHoldUntilTime = 0;
    offRouteStreak = 0;
    hasPlayedRedAlert = false;
    lastAlertedStepIdx = -1;
    lastHeadingUpApplied = null;

    if (activeLatLngs.length >= 2) {
      const initBearing = getLookaheadBearingOnRoute(0, 50);
      smoothedHeading = initBearing !== null
        ? initBearing
        : Routing.bearingDeg(activeLatLngs[0][0], activeLatLngs[0][1], activeLatLngs[1][0], activeLatLngs[1][1]);
    }
    currentPos = {
      lat: startPoint.lat,
      lng: startPoint.lng,
      heading: smoothedHeading,
      speedMps: 0,
      accuracy: 10
    };

    const ctx = window.App.getMapContext();
    ctx.map.setView([currentPos.lat, currentPos.lng], BASE_ZOOM);
    updateCarAndRotation(ctx.map, ctx.carLayerGroup, 3, false);
    evaluateProgress(currentPos.lat, currentPos.lng, currentPos.accuracy);
    startGpsWatch();
  }

  function stop() {
    isNavigating = false;
    tempNorthUp = false;
    manualOverridePhase = null;
    isAutoTurnZoomed = false;
    activeZoomStepIdx = -1;
    lastHeadingUpApplied = null;
    stopGpsWatch();
    stopSimDrive();
    releaseWakeLock();

    const app = document.getElementById('app');
    app.classList.remove('heading-up', 'nav-yellow');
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

  function onNewPosition(lat, lng, rawHeading, speedMps, accuracy, isSim = false) {
    if (!isNavigating) return;

    let routeLookaheadHeading = null;
    if (!manualOverridePhase) {
      routeLookaheadHeading = evaluateProgress(lat, lng, accuracy || 15);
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
      const kmh = Math.round(effectiveSpeed * 3.6);
      badge.textContent = simTimer ? `デモ走行 ${kmh}km/h` : `GPS ±${Math.round(accuracy || 0)}m / ${kmh}km/h`;
    }

    const ctx = window.App.getMapContext();
    updateCarAndRotation(ctx.map, ctx.carLayerGroup, ctx.currentScreen, ctx.isDrawingMode);
  }

  // --- ルート追従判定（通常 → 黄色接近 → 赤逸脱） ---
  function evaluateProgress(lat, lng, accuracy) {
    if (activeLatLngs.length < 2) return null;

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

    // 1. 逸脱（コースアウト）判定
    if (accuracy <= 75 && bestDist > 50) {
      offRouteStreak++;
      if (offRouteStreak >= 2 || bestDist > 75) {
        if (ctx.currentScreen !== 4) {
          window.App.goToScreen(4);
        }
        if (!hasPlayedRedAlert) {
          playChime('red');
          hasPlayedRedAlert = true;
        }
        return null;
      }
    } else if (bestDist <= 35) {
      offRouteStreak = 0;
      hasPlayedRedAlert = false;
      if (ctx.currentScreen === 4) {
        window.App.goToScreen(3);
      }
    }

    // 2. 次の案内ステップ検索
    let nextStepIdx = activeSteps.findIndex(s => s.distFromStartM > progressM - 10);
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

    const mainEl = document.getElementById('s3-turn-main');
    const subEl = document.getElementById('s3-turn-sub');
    const remainEl = document.getElementById('s3-remain');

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

    // 3. 曲がり角接近（300m以内）：黄色背景 ＋ 交差点通過後95m・9秒間まで拡大維持 ＋ 2音チャイム1回
    const isFinalArrival = nextStep.action === '目的地に到着' && distToTurnM <= 150;
    const isApproachingTurn = (distToTurnM <= 300 && distToTurnM > 0) || isFinalArrival;

    if (isApproachingTurn) {
      app.classList.add('nav-yellow');
      activeZoomStepIdx = nextStepIdx;
      turnZoomHoldUntilDistM = Math.max(turnZoomHoldUntilDistM, nextStep.distFromStartM + 95);
      turnZoomHoldUntilTime = Math.max(turnZoomHoldUntilTime, Date.now() + 9000);

      if (lastAlertedStepIdx !== nextStepIdx) {
        playChime('yellow');
        lastAlertedStepIdx = nextStepIdx;
      }
    } else {
      app.classList.remove('nav-yellow');
    }

    const shouldKeepTurnZoom =
      isApproachingTurn ||
      (activeZoomStepIdx !== -1 && (progressM < turnZoomHoldUntilDistM || Date.now() < turnZoomHoldUntilTime));

    if (shouldKeepTurnZoom) {
      if (!isAutoTurnZoomed) {
        if (ctx.map.getZoom() < TURN_ZOOM) {
          ctx.map.setZoom(TURN_ZOOM);
        }
        isAutoTurnZoomed = true;
      }
    } else if (isAutoTurnZoomed) {
      ctx.map.setZoom(BASE_ZOOM);
      isAutoTurnZoomed = false;
      activeZoomStepIdx = -1;
      turnZoomHoldUntilDistM = 0;
      turnZoomHoldUntilTime = 0;
    }

    return bestDist <= 35 ? getLookaheadBearingOnRoute(progressM, 45) : null;
  }

  // --- 室内テスト切替（通常 / 接近 / 逸脱） ---
  function setManualPhase(phase) {
    stopSimDrive();
    manualOverridePhase = phase === 'auto' ? null : phase;
    const app = document.getElementById('app');
    const ctx = window.App.getMapContext();

    if (phase === 'normal') {
      window.App.goToScreen(3);
      app.classList.remove('nav-yellow');
      document.getElementById('s3-turn-main').textContent = '1.2km先 直進維持';
      document.getElementById('s3-turn-sub').textContent = '通常走行中（白黒シンプル表示）';
      isAutoTurnZoomed = false;
      activeZoomStepIdx = -1;
      ctx.map.setZoom(BASE_ZOOM);
    } else if (phase === 'yellow') {
      window.App.goToScreen(3);
      app.classList.add('nav-yellow');
      document.getElementById('s3-turn-main').textContent = '100m先 右折';
      document.getElementById('s3-turn-sub').textContent = '交差点一時拡大中（黄色＋2音チャイム）';
      isAutoTurnZoomed = true;
      ctx.map.setZoom(TURN_ZOOM);
      playChime('yellow');
    } else if (phase === 'red') {
      window.App.goToScreen(4);
      playChime('red');
    }
  }

  // --- 室内走行デモ（自動GPSシミュレーション） ---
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
    window.App.goToScreen(3);
    const btn = document.getElementById('btn-sim-drive');
    if (btn) {
      btn.textContent = '■ 停止';
      btn.classList.add('running');
    }

    let simDistM = 0;
    const stepAdvanceM = 25;

    simTimer = setInterval(() => {
      simDistM += stepAdvanceM;
      if (simDistM >= totalRouteM) {
        simDistM = totalRouteM;
        stopSimDrive();
      }
      const posPt = getPointAtRouteDistance(simDistM) || activeLatLngs[0];
      const lookaheadHeading = getLookaheadBearingOnRoute(simDistM, 45);
      onNewPosition(posPt[0], posPt[1], lookaheadHeading, 13.9, 5, true);
    }, 650);
  }

  function stopSimDrive() {
    if (simTimer) {
      clearInterval(simTimer);
      simTimer = null;
    }
    const btn = document.getElementById('btn-sim-drive');
    if (btn) {
      btn.textContent = '▶ 走行デモ';
      btn.classList.remove('running');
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
    const target = findRecoveryTargetOnRoute(700);
    const state = window.App.getState();
    const destLat = target ? target.latlng[0] : state.dest.lat;
    const destLng = target ? target.latlng[1] : state.dest.lng;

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
      const ctx = window.App.getMapContext();
      if (ctx && ctx.map) {
        ctx.map.setZoom(BASE_ZOOM);
      }
      window.App.goToScreen(3);
      evaluateProgress(origin[0], origin[1], currentPos ? currentPos.accuracy : 10);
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
    start,
    stop,
    setManualPhase,
    toggleSimDrive,
    launchGoogleMapsRecovery,
    triggerFreeModeReroute,
    getCurrentPos: () => currentPos
  };
})();
