/**
 * routing.js
 * 自動車専用・幹線道路優先ルーティング（道路種別限定＋道幅/車線/制限速度ハイブリッド除外＋一般県道ペナルティ強化）、
 * トポロジカルグラフ圧縮による高速A*探索、解禁円境界・進行順自動挿入、
 * 手書き3モード（major_no_hwy / major_hwy / unlock）最小アンカー抽出＋道路ランク重み付け吸着＋Valhalla滑らか整形
 */
window.Routing = (() => {
  const OVERPASS_ENDPOINTS = [
    'https://overpass-api.de/api/interpreter',
    'https://overpass.kumi.systems/api/interpreter',
    'https://maps.mail.ru/osm/tools/overpass/api/interpreter',
    'https://overpass.private.coffee/api/interpreter'
  ];

  let preferredOverpassIdx = 0;
  const overpassCache = new Map();
  const MAX_CACHE_ENTRIES = 36;

  // 主要道路（一般県道クラスの tertiary までを幹線ネットワークに含める）
  const MAJOR_HIGHWAYS_WITH_HWY = 'motorway|motorway_link|trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link';
  const MAJOR_HIGHWAYS_NO_HWY = 'trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link';

  // 解禁円の内側でのみ許可する一般道（歩行者優先道路 living_street や農道 track、私道 service は除外）
  const LOCAL_HIGHWAYS = 'unclassified|residential';

  // 解禁モード手書き・緊急リルート用（生活道路・施設アクセスは許容しつつ歩道/農道は除外）
  const FREE_HIGHWAYS_WITH_HWY = `${MAJOR_HIGHWAYS_WITH_HWY}|unclassified|residential|service`;
  const FREE_HIGHWAYS_NO_HWY = `${MAJOR_HIGHWAYS_NO_HWY}|unclassified|residential|service`;

  // 道路種別ごとの想定速度(m/s)と回避ペナルティ倍率
  // tertiary / tertiary_link は実質1.5車線の狭路ショートカットを防ぐため重く設定しつつ通行候補には残す
  const ROAD_PROFILE = {
    motorway:       { speed: 22.2, penalty: 0.80 },
    motorway_link:  { speed: 13.9, penalty: 0.90 },
    trunk:          { speed: 16.7, penalty: 0.95 },
    trunk_link:     { speed: 12.5, penalty: 1.00 },
    primary:        { speed: 13.9, penalty: 1.05 },
    primary_link:   { speed: 11.1, penalty: 1.10 },
    secondary:      { speed: 11.7, penalty: 1.20 },
    secondary_link: { speed:  9.7, penalty: 1.25 },
    tertiary:       { speed:  9.5, penalty: 3.20 },
    tertiary_link:  { speed:  8.5, penalty: 3.40 },
    unclassified:   { speed:  6.9, penalty: 4.50 },
    residential:    { speed:  5.5, penalty: 8.50 },
    service:        { speed:  4.5, penalty: 10.00 }
  };

  // --- 道幅・車線数・制限速度タグによる狭路判定（ハイブリッド除外フィルター） ---
  function parseWidthMeters(raw) {
    if (!raw) return null;
    const str = String(raw).trim().toLowerCase();
    const m = str.match(/^([0-9]+(?:\.[0-9]+)?)\s*(m|cm|ft)?$/);
    if (!m) return null;
    const val = parseFloat(m[1]);
    if (!Number.isFinite(val)) return null;
    if (m[2] === 'cm') return val / 100;
    if (m[2] === 'ft') return val * 0.3048;
    return val;
  }

  function parseMaxSpeedKmh(raw) {
    if (!raw) return null;
    const str = String(raw).trim().toLowerCase();
    const m = str.match(/^([0-9]+(?:\.[0-9]+)?)(?:\s*km\/?h)?$/);
    if (!m) return null;
    const val = parseFloat(m[1]);
    return Number.isFinite(val) ? val : null;
  }

  function isNarrowOrRestrictedRoad(tags, { allowTightFreeMode = false } = {}) {
    if (!tags) return false;

    if (
      tags.access === 'private' ||
      tags.access === 'no' ||
      tags.access === 'customers' ||
      tags.access === 'agricultural' ||
      tags.access === 'forestry' ||
      tags.motor_vehicle === 'no' ||
      tags.motor_vehicle === 'private'
    ) {
      return true;
    }

    const widthM = parseWidthMeters(tags.width || tags.est_width);
    const minWidth = allowTightFreeMode ? 3.3 : 4.0;
    if (widthM !== null && widthM > 0 && widthM < minWidth) {
      return true;
    }

    const speedKmh = parseMaxSpeedKmh(tags.maxspeed);
    const minSpeed = allowTightFreeMode ? 20 : 30;
    if (speedKmh !== null && speedKmh > 0 && speedKmh <= minSpeed) {
      return true;
    }

    const oneway = tags.oneway;
    const isOneWay = oneway === 'yes' || oneway === '1' || oneway === 'true' || tags.junction === 'roundabout';
    if (!isOneWay && tags.lanes !== undefined) {
      const lanesNum = parseInt(String(tags.lanes), 10);
      if (Number.isFinite(lanesNum) && lanesNum === 1 && !allowTightFreeMode) {
        return true;
      }
    }

    return false;
  }

  // --- 測地計算ユーティリティ ---
  function toRad(deg) {
    return (deg * Math.PI) / 180;
  }

  function toDeg(rad) {
    return (rad * 180) / Math.PI;
  }

  function haversineMeters(lat1, lng1, lat2, lng2) {
    const R = 6371000;
    const dLat = toRad(lat2 - lat1);
    const dLng = toRad(lng2 - lng1);
    const a =
      Math.sin(dLat / 2) ** 2 +
      Math.cos(toRad(lat1)) * Math.cos(toRad(lat2)) * Math.sin(dLng / 2) ** 2;
    return 2 * R * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a));
  }

  function bearingDeg(lat1, lng1, lat2, lng2) {
    const y = Math.sin(toRad(lng2 - lng1)) * Math.cos(toRad(lat2));
    const x =
      Math.cos(toRad(lat1)) * Math.sin(toRad(lat2)) -
      Math.sin(toRad(lat1)) * Math.cos(toRad(lat2)) * Math.cos(toRad(lng2 - lng1));
    return (toDeg(Math.atan2(y, x)) + 360) % 360;
  }

  function angleDiffDeg(fromDeg, toDegVal) {
    return ((toDegVal - fromDeg + 540) % 360) - 180;
  }

  function pointToSegmentMeters(pLat, pLng, aLat, aLng, bLat, bLng) {
    const cosLat = Math.cos(toRad(pLat));
    const mPerDegLat = 111320;
    const mPerDegLng = 111320 * cosLat;

    const ax = (aLng - pLng) * mPerDegLng;
    const ay = (aLat - pLat) * mPerDegLat;
    const bx = (bLng - pLng) * mPerDegLng;
    const by = (bLat - pLat) * mPerDegLat;

    const dx = bx - ax;
    const dy = by - ay;
    const len2 = dx * dx + dy * dy;
    let t = 0;
    if (len2 > 1e-6) {
      t = Math.max(0, Math.min(1, -(ax * dx + ay * dy) / len2));
    }
    const projX = ax + t * dx;
    const projY = ay + t * dy;
    const dist = Math.hypot(projX, projY);
    const projLat = aLat + t * (bLat - aLat);
    const projLng = aLng + t * (bLng - aLng);
    return { dist, projLat, projLng, t };
  }

  function polylineLengthMeters(latlngs) {
    let total = 0;
    for (let i = 1; i < latlngs.length; i++) {
      total += haversineMeters(latlngs[i - 1][0], latlngs[i - 1][1], latlngs[i][0], latlngs[i][1]);
    }
    return total;
  }

  function decodePolyline(str, precision = 6) {
    let index = 0;
    let lat = 0;
    let lng = 0;
    const coordinates = [];
    const factor = Math.pow(10, precision);

    while (index < str.length) {
      let b, shift = 0, result = 0;
      do {
        b = str.charCodeAt(index++) - 63;
        result |= (b & 0x1f) << shift;
        shift += 5;
      } while (b >= 0x20);
      const dlat = (result & 1) ? ~(result >> 1) : (result >> 1);
      lat += dlat;

      shift = 0;
      result = 0;
      do {
        b = str.charCodeAt(index++) - 63;
        result |= (b & 0x1f) << shift;
        shift += 5;
      } while (b >= 0x20);
      const dlng = (result & 1) ? ~(result >> 1) : (result >> 1);
      lng += dlng;

      coordinates.push([lat / factor, lng / factor]);
    }
    return coordinates;
  }

  // --- 手書きモード正規化（旧データ 'major' -> 'major_no_hwy', 'free' -> 'unlock' 後方互換） ---
  function normalizeHandMode(rawMode) {
    if (rawMode === 'major_hwy') return 'major_hwy';
    if (rawMode === 'unlock' || rawMode === 'free') return 'unlock';
    return 'major_no_hwy';
  }

  // --- 手書きストロークから最小限のアンカー点（始点・最大1〜2屈曲点・終点）を抽出 ---
  function computeStrokeTangentBearing(points, idx, windowM = 220) {
    if (!points || points.length < 2) return 0;
    let backIdx = idx;
    let accBack = 0;
    while (backIdx > 0 && accBack < windowM) {
      accBack += haversineMeters(points[backIdx - 1][0], points[backIdx - 1][1], points[backIdx][0], points[backIdx][1]);
      backIdx--;
    }
    let fwdIdx = idx;
    let accFwd = 0;
    while (fwdIdx < points.length - 1 && accFwd < windowM) {
      accFwd += haversineMeters(points[fwdIdx][0], points[fwdIdx][1], points[fwdIdx + 1][0], points[fwdIdx + 1][1]);
      fwdIdx++;
    }
    if (backIdx === fwdIdx) {
      if (idx < points.length - 1) fwdIdx = idx + 1;
      else backIdx = Math.max(0, idx - 1);
    }
    return bearingDeg(points[backIdx][0], points[backIdx][1], points[fwdIdx][0], points[fwdIdx][1]);
  }

  function extractMinimalHandAnchors(rawLatLngs, rawMode, zoom = 12) {
    const mode = normalizeHandMode(rawMode);
    if (!Array.isArray(rawLatLngs)) return [];

    const valid = [];
    for (const p of rawLatLngs) {
      if (!Array.isArray(p) || p.length < 2) continue;
      const lat = Number(p[0]);
      const lon = Number(p[1]);
      if (!Number.isFinite(lat) || !Number.isFinite(lon)) continue;
      if (lat < -90 || lat > 90 || lon < -180 || lon > 180) continue;
      const pt = [Number(lat.toFixed(6)), Number(lon.toFixed(6))];
      if (valid.length === 0 || haversineMeters(valid[valid.length - 1][0], valid[valid.length - 1][1], pt[0], pt[1]) >= 12) {
        valid.push(pt);
      }
    }
    if (rawLatLngs.length >= 2 && valid.length === 1) {
      const lastRaw = rawLatLngs[rawLatLngs.length - 1];
      const lat = Number(lastRaw[0]);
      const lon = Number(lastRaw[1]);
      if (Number.isFinite(lat) && Number.isFinite(lon)) {
        valid.push([Number(lat.toFixed(6)), Number(lon.toFixed(6))]);
      }
    }
    if (valid.length < 2) return [];

    // 指の着地・離脱時の微小な折り返し（ヘアピン手ブレ）を除去
    const despiked = [valid[0]];
    for (let i = 1; i < valid.length - 1; i++) {
      const prev = despiked[despiked.length - 1];
      const curr = valid[i];
      const next = valid[i + 1];
      const d1 = haversineMeters(prev[0], prev[1], curr[0], curr[1]);
      const d2 = haversineMeters(curr[0], curr[1], next[0], next[1]);
      if (d1 < 95 || d2 < 95) {
        const b1 = bearingDeg(prev[0], prev[1], curr[0], curr[1]);
        const b2 = bearingDeg(curr[0], curr[1], next[0], next[1]);
        if (Math.abs(angleDiffDeg(b1, b2)) >= 135) {
          continue;
        }
      }
      despiked.push(curr);
    }
    despiked.push(valid[valid.length - 1]);

    const totalLenM = polylineLengthMeters(despiked);
    const minStrokeM = mode === 'unlock' ? 40 : 140;
    if (totalLenM < minStrokeM) return [];

    const centerLat = despiked[0][0];
    const metersPerPixel = (156543.03392 * Math.cos(toRad(centerLat))) / Math.pow(2, zoom);

    if (mode === 'unlock') {
      const dpEps = Math.max(35, Math.min(160, totalLenM * 0.045), metersPerPixel * 9);
      const dp = douglasPeucker(despiked, dpEps);
      const minGapM = Math.max(75, totalLenM * 0.11);

      const picked = [dp[0]];
      for (let i = 1; i < dp.length - 1; i++) {
        const prev = picked[picked.length - 1];
        const cand = dp[i];
        if (
          haversineMeters(prev[0], prev[1], cand[0], cand[1]) >= minGapM &&
          haversineMeters(cand[0], cand[1], dp[dp.length - 1][0], dp[dp.length - 1][1]) >= minGapM * 0.7
        ) {
          picked.push(cand);
        }
      }
      picked.push(dp[dp.length - 1]);

      // 最大6点（始点＋最大4コーナー＋終点）に制限
      let finalPts = picked;
      if (picked.length > 6) {
        finalPts = [picked[0]];
        const step = (picked.length - 1) / 5;
        for (let k = 1; k < 5; k++) {
          finalPts.push(picked[Math.round(k * step)]);
        }
        finalPts.push(picked[picked.length - 1]);
      }

      return finalPts.map(pt => {
        let nearestIdx = 0;
        let bestD = Infinity;
        for (let j = 0; j < despiked.length; j++) {
          const d = haversineMeters(pt[0], pt[1], despiked[j][0], despiked[j][1]);
          if (d < bestD) {
            bestD = d;
            nearestIdx = j;
          }
        }
        return {
          lat: pt[0],
          lng: pt[1],
          bearing: computeStrokeTangentBearing(despiked, nearestIdx, 70)
        };
      });
    }

    // 主要道路モード（major_no_hwy / major_hwy）：直線に近い軌跡は「始点・終点」のみ、大きく曲がる軌跡でも途中の屈曲点は最大2点まで
    const dpEps = Math.max(380, totalLenM * 0.075, metersPerPixel * 24);
    const dp = douglasPeucker(despiked, dpEps);
    const startPt = despiked[0];
    const endPt = despiked[despiked.length - 1];
    const minAnchorGapM = Math.max(700, totalLenM * 0.18);

    const interiorCandidates = [];
    for (let i = 1; i < dp.length - 1; i++) {
      const pPrev = dp[i - 1];
      const pCurr = dp[i];
      const pNext = dp[i + 1];

      const dFromStart = haversineMeters(startPt[0], startPt[1], pCurr[0], pCurr[1]);
      const dToEnd = haversineMeters(pCurr[0], pCurr[1], endPt[0], endPt[1]);
      if (dFromStart < minAnchorGapM || dToEnd < minAnchorGapM) continue;

      const b1 = bearingDeg(pPrev[0], pPrev[1], pCurr[0], pCurr[1]);
      const b2 = bearingDeg(pCurr[0], pCurr[1], pNext[0], pNext[1]);
      const turnAngle = Math.abs(angleDiffDeg(b1, b2));
      const chordSeg = pointToSegmentMeters(pCurr[0], pCurr[1], startPt[0], startPt[1], endPt[0], endPt[1]);

      if (turnAngle < 22 && chordSeg.dist < Math.max(480, totalLenM * 0.10)) {
        continue;
      }

      let rawIdx = 0;
      let bestD = Infinity;
      for (let j = 0; j < despiked.length; j++) {
        const d = haversineMeters(pCurr[0], pCurr[1], despiked[j][0], despiked[j][1]);
        if (d < bestD) {
          bestD = d;
          rawIdx = j;
        }
      }

      interiorCandidates.push({
        pt: pCurr,
        rawIdx,
        importance: chordSeg.dist * (1 + turnAngle / 45)
      });
    }

    interiorCandidates.sort((a, b) => b.importance - a.importance);
    const chosenInteriors = [];
    for (const cand of interiorCandidates) {
      if (chosenInteriors.length >= 2) break;
      const tooClose = chosenInteriors.some(
        c => haversineMeters(c.pt[0], c.pt[1], cand.pt[0], cand.pt[1]) < minAnchorGapM
      );
      if (!tooClose) {
        chosenInteriors.push(cand);
      }
    }
    chosenInteriors.sort((a, b) => a.rawIdx - b.rawIdx);

    const anchorEntries = [
      { pt: startPt, rawIdx: 0 },
      ...chosenInteriors,
      { pt: endPt, rawIdx: despiked.length - 1 }
    ];

    return anchorEntries.map(entry => ({
      lat: entry.pt[0],
      lng: entry.pt[1],
      bearing: computeStrokeTangentBearing(despiked, entry.rawIdx, 240)
    }));
  }

  // --- 地図の尺度（ズームレベル）とストローク長に応じた動的間引き（解禁モード・一般ルート用） ---
  function computeScaleAdaptiveSpacingMeters(pointsLatLng, zoom = 12) {
    const centerLat = pointsLatLng[0][0];
    const metersPerPixel = (156543.03392 * Math.cos(toRad(centerLat))) / Math.pow(2, zoom);
    const zoomBasedM = metersPerPixel * 26;
    const totalStrokeM = polylineLengthMeters(pointsLatLng);
    const lengthBasedM = totalStrokeM / 16;
    return Math.round(Math.max(120, zoomBasedM, lengthBasedM));
  }

  function douglasPeucker(points, epsilonM) {
    if (points.length <= 2) return points;
    let maxDist = -1;
    let index = 0;
    const start = points[0];
    const end = points[points.length - 1];

    for (let i = 1; i < points.length - 1; i++) {
      const seg = pointToSegmentMeters(points[i][0], points[i][1], start[0], start[1], end[0], end[1]);
      if (seg.dist > maxDist) {
        maxDist = seg.dist;
        index = i;
      }
    }

    if (maxDist > epsilonM) {
      const left = douglasPeucker(points.slice(0, index + 1), epsilonM);
      const right = douglasPeucker(points.slice(index), epsilonM);
      return left.slice(0, -1).concat(right);
    }
    return [start, end];
  }

  function simplifyHandStrokeByScale(pointsLatLng, zoom = 12, maxPoints = 20) {
    if (!Array.isArray(pointsLatLng)) return [];

    const valid = [];
    for (const p of pointsLatLng) {
      if (!Array.isArray(p) || p.length < 2) continue;
      const lat = Number(p[0]);
      const lon = Number(p[1]);
      if (!Number.isFinite(lat) || !Number.isFinite(lon)) continue;
      if (lat < -90 || lat > 90 || lon < -180 || lon > 180) continue;
      valid.push([Number(lat.toFixed(6)), Number(lon.toFixed(6))]);
    }
    if (valid.length <= 2) return valid;

    const minSpacingM = computeScaleAdaptiveSpacingMeters(valid, zoom);
    const dpSimplified = douglasPeucker(valid, minSpacingM * 0.35);

    const spaced = [dpSimplified[0]];
    for (let i = 1; i < dpSimplified.length - 1; i++) {
      const prev = spaced[spaced.length - 1];
      const d = haversineMeters(prev[0], prev[1], dpSimplified[i][0], dpSimplified[i][1]);
      if (d >= minSpacingM) {
        spaced.push(dpSimplified[i]);
      }
    }
    const last = dpSimplified[dpSimplified.length - 1];
    const lastPrev = spaced[spaced.length - 1];
    if (haversineMeters(lastPrev[0], lastPrev[1], last[0], last[1]) < Math.min(80, minSpacingM * 0.3) && spaced.length > 1) {
      spaced[spaced.length - 1] = last;
    } else {
      spaced.push(last);
    }

    if (spaced.length <= maxPoints) return spaced;

    const thinned = [spaced[0]];
    const innerSlots = maxPoints - 2;
    const step = (spaced.length - 2) / (innerSlots + 1);
    for (let k = 1; k <= innerSlots; k++) {
      const idx = Math.min(spaced.length - 2, Math.max(1, Math.round(k * step)));
      const candidate = spaced[idx];
      if (haversineMeters(thinned[thinned.length - 1][0], thinned[thinned.length - 1][1], candidate[0], candidate[1]) >= 30) {
        thinned.push(candidate);
      }
    }
    thinned.push(spaced[spaced.length - 1]);
    return thinned;
  }

  // --- Overpass API 通信（メモリキャッシュ・ミラー自動フォールバック付） ---
  function setOverpassCache(key, data) {
    if (overpassCache.has(key)) {
      overpassCache.delete(key);
    } else if (overpassCache.size >= MAX_CACHE_ENTRIES) {
      const oldestKey = overpassCache.keys().next().value;
      overpassCache.delete(oldestKey);
    }
    overpassCache.set(key, data);
  }

  async function fetchOverpass(query, timeoutMs = 11000) {
    const cacheKey = query.replace(/\s+/g, ' ').trim();
    if (overpassCache.has(cacheKey)) {
      return overpassCache.get(cacheKey);
    }

    let lastErr = null;
    const total = OVERPASS_ENDPOINTS.length;

    for (let attempt = 0; attempt < total; attempt++) {
      const idx = (preferredOverpassIdx + attempt) % total;
      const endpoint = OVERPASS_ENDPOINTS[idx];
      const controller = new AbortController();
      const timer = setTimeout(() => controller.abort(), timeoutMs);

      try {
        const res = await fetch(endpoint, {
          method: 'POST',
          headers: { 'Content-Type': 'application/x-www-form-urlencoded; charset=UTF-8' },
          body: 'data=' + encodeURIComponent(query),
          signal: controller.signal
        });
        clearTimeout(timer);

        if (res.ok) {
          const json = await res.json();
          if (json && Array.isArray(json.elements)) {
            preferredOverpassIdx = idx;
            setOverpassCache(cacheKey, json);
            return json;
          }
          lastErr = new Error(`Invalid Overpass JSON from ${endpoint}`);
          continue;
        }

        lastErr = new Error(`HTTP ${res.status} (${endpoint})`);
      } catch (err) {
        clearTimeout(timer);
        lastErr = err;
      }
    }

    throw lastErr || new Error('All Overpass API endpoints failed');
  }

  // --- 住所・施設名検索（国土地理院 + Nominatim 並列検索） ---
  async function searchPlaces(queryText) {
    const q = (queryText || '').trim();
    if (!q) return [];

    const gsiUrl = `https://msearch.gsi.go.jp/address-search/AddressSearch?q=${encodeURIComponent(q)}`;
    const nomUrl = `https://nominatim.openstreetmap.org/search?format=json&countrycodes=jp&accept-language=ja&limit=6&q=${encodeURIComponent(q)}`;

    const [gsiRes, nomRes] = await Promise.allSettled([
      fetch(gsiUrl).then(r => (r.ok ? r.json() : [])),
      fetch(nomUrl).then(r => (r.ok ? r.json() : []))
    ]);

    const results = [];
    if (nomRes.status === 'fulfilled' && Array.isArray(nomRes.value)) {
      nomRes.value.forEach(item => {
        const lat = Number(item.lat);
        const lng = Number(item.lon);
        if (Number.isFinite(lat) && Number.isFinite(lng)) {
          const parts = (item.display_name || '').split(',').map(s => s.trim());
          results.push({
            title: parts[0] || q,
            subtitle: parts.slice(1, 4).join(' '),
            lat: Number(lat.toFixed(6)),
            lng: Number(lng.toFixed(6)),
            source: 'OSM'
          });
        }
      });
    }

    if (gsiRes.status === 'fulfilled' && Array.isArray(gsiRes.value)) {
      gsiRes.value.slice(0, 5).forEach(item => {
        const coords = item.geometry && item.geometry.coordinates;
        if (Array.isArray(coords) && coords.length >= 2) {
          const lng = Number(coords[0]);
          const lat = Number(coords[1]);
          const title = (item.properties && item.properties.title) || q;
          const dup = results.some(r => haversineMeters(r.lat, r.lng, lat, lng) < 80);
          if (!dup) {
            results.push({
              title,
              subtitle: '国土地理院 住所検索',
              lat: Number(lat.toFixed(6)),
              lng: Number(lng.toFixed(6)),
              source: 'GSI'
            });
          }
        }
      });
    }

    return results.slice(0, 8);
  }

  // --- 解禁エリアの主要道路接続チェック（一般県道tertiary含め＋狭路タグ除外＋未設定座標ガード） ---
  async function checkAllPointsMajorConnection(points, useHighways = true) {
    if (!points || points.length === 0) return;
    const validPoints = points.filter(
      pt => pt && typeof pt.lat === 'number' && typeof pt.lng === 'number' && Number.isFinite(pt.lat) && Number.isFinite(pt.lng)
    );
    if (validPoints.length === 0) return;
    const majorRegex = useHighways ? MAJOR_HIGHWAYS_WITH_HWY : MAJOR_HIGHWAYS_NO_HWY;

    const subQueries = validPoints
      .map(pt => `way(around:${pt.radius},${pt.lat.toFixed(5)},${pt.lng.toFixed(5)})["highway"~"^(${majorRegex})$"]["access"!~"^(private|no)$"];`)
      .join('\n');
    const query = `[out:json][timeout:10];(\n${subQueries}\n);out tags geom;`;

    try {
      const data = await fetchOverpass(query, 10000);
      const ways = (data.elements || []).filter(el => {
        if (el.type !== 'way' || !Array.isArray(el.geometry)) return false;
        return !isNarrowOrRestrictedRoad(el.tags, { allowTightFreeMode: false });
      });

      validPoints.forEach(pt => {
        let bestDist = Infinity;
        let bestNode = null;
        for (const w of ways) {
          for (let i = 0; i < w.geometry.length - 1; i++) {
            const a = w.geometry[i];
            const b = w.geometry[i + 1];
            const seg = pointToSegmentMeters(pt.lat, pt.lng, a.lat, a.lon, b.lat, b.lon);
            if (seg.dist < bestDist) {
              bestDist = seg.dist;
              bestNode = [Number(seg.projLat.toFixed(6)), Number(seg.projLng.toFixed(6))];
            }
          }
        }
        pt.connected = bestDist <= pt.radius;
        pt.nearestMajorPoint = pt.connected ? bestNode : null;
      });
    } catch (e) {
      validPoints.forEach(pt => {
        pt.connected = pt.radius >= 800;
        pt.nearestMajorPoint = null;
      });
    }
  }

  // --- 最小ヒープ（高速A*探索用） ---
  class MinHeap {
    constructor() {
      this.items = [];
    }
    push(node, priority) {
      this.items.push({ node, priority });
      this._bubbleUp(this.items.length - 1);
    }
    pop() {
      const top = this.items[0];
      const end = this.items.pop();
      if (this.items.length > 0) {
        this.items[0] = end;
        this._sinkDown(0);
      }
      return top;
    }
    get size() {
      return this.items.length;
    }
    _bubbleUp(idx) {
      const item = this.items[idx];
      while (idx > 0) {
        const parentIdx = (idx - 1) >> 1;
        const parent = this.items[parentIdx];
        if (item.priority >= parent.priority) break;
        this.items[parentIdx] = item;
        this.items[idx] = parent;
        idx = parentIdx;
      }
    }
    _sinkDown(idx) {
      const len = this.items.length;
      const item = this.items[idx];
      while (true) {
        let left = (idx << 1) + 1;
        let right = left + 1;
        let swap = null;
        if (left < len && this.items[left].priority < item.priority) {
          swap = left;
        }
        if (right < len && this.items[right].priority < (swap === null ? item.priority : this.items[swap].priority)) {
          swap = right;
        }
        if (swap === null) break;
        this.items[idx] = this.items[swap];
        this.items[swap] = item;
        idx = swap;
      }
    }
  }

  // --- Overpass JSON から有向重み付き道路グラフを構築（一般道は解禁円の内側のみ許可） ---
  function isInsideAnyUnlockCircle(lat, lng, unlockCircles) {
    if (!unlockCircles || unlockCircles.length === 0) return false;
    return unlockCircles.some(c => haversineMeters(lat, lng, c.lat, c.lng) <= (c.radius || 1000) + 150);
  }

  function buildGraphFromOverpass(
    elements,
    { isMajorOnlyGraph = false, allowTightFreeMode = false, unlockCircles = null, penalizeMotorway = false, favorMotorway = false } = {}
  ) {
    const nodes = new Map();
    const adj = new Map();

    function ensureNode(id, lat, lng) {
      if (!nodes.has(id)) {
        nodes.set(id, { lat, lng });
        adj.set(id, []);
      }
    }

    for (const el of elements) {
      if (el.type === 'node') {
        ensureNode(el.id, el.lat, el.lon);
      }
    }

    for (const el of elements) {
      if (el.type !== 'way' || !Array.isArray(el.nodes) || el.nodes.length < 2) continue;
      const tags = el.tags || {};
      const hw = tags.highway;
      if (!hw || !ROAD_PROFILE[hw]) continue;
      if (isNarrowOrRestrictedRoad(tags, { allowTightFreeMode })) continue;

      const isLocalRoad = hw === 'unclassified' || hw === 'residential' || hw === 'service';
      const profile = ROAD_PROFILE[hw];
      let penalty = isMajorOnlyGraph ? profile.penalty : Math.min(profile.penalty, 2.2);
      if (penalizeMotorway && hw === 'motorway') {
        penalty = 4.8;
      } else if (favorMotorway && (hw === 'motorway' || hw === 'motorway_link')) {
        penalty = hw === 'motorway' ? 0.55 : 0.70;
      }
      const roadName = tags.ref || tags.name || '';
      const oneway = tags.oneway;
      const isRoundabout = tags.junction === 'roundabout';
      const forwardOnly = oneway === 'yes' || oneway === '1' || oneway === 'true' || isRoundabout;
      const reverseOnly = oneway === '-1';

      for (let i = 0; i < el.nodes.length - 1; i++) {
        const u = el.nodes[i];
        const v = el.nodes[i + 1];
        const nu = nodes.get(u);
        const nv = nodes.get(v);
        if (!nu || !nv) continue;

        if (isMajorOnlyGraph && isLocalRoad && Array.isArray(unlockCircles)) {
          if (!isInsideAnyUnlockCircle(nu.lat, nu.lng, unlockCircles) && !isInsideAnyUnlockCircle(nv.lat, nv.lng, unlockCircles)) {
            continue;
          }
        }

        const dist = haversineMeters(nu.lat, nu.lng, nv.lat, nv.lng);
        const baseSec = dist / profile.speed;
        const cost = baseSec * penalty;

        if (!reverseOnly) {
          adj.get(u).push({ to: v, cost, dist, highway: hw, roadName, viaCoords: null });
        }
        if (!forwardOnly) {
          adj.get(v).push({ to: u, cost, dist, highway: hw, roadName, viaCoords: null });
        }
      }
    }

    return { nodes, adj };
  }

  // --- トポロジカルグラフ圧縮（途中の直線・カーブ頂点を統合しA*探索を高速化） ---
  function contractGraph(graph, protectedNodeIds) {
    const { nodes, adj } = graph;
    const inSources = new Map();
    for (const [u, edges] of adj.entries()) {
      for (const e of edges) {
        if (!inSources.has(e.to)) inSources.set(e.to, new Set());
        inSources.get(e.to).add(u);
      }
    }

    let contractedCount = 0;
    for (const [midId, outEdges] of adj.entries()) {
      if (protectedNodeIds && protectedNodeIds.has(midId)) continue;
      const inSet = inSources.get(midId);
      if (!inSet) continue;

      const neighborIds = new Set(inSet);
      for (const e of outEdges) neighborIds.add(e.to);
      if (neighborIds.size !== 2) continue;

      const [u, v] = Array.from(neighborIds);
      if (u === v || u === midId || v === midId) continue;

      const midPt = nodes.get(midId);
      if (!midPt) continue;

      const uEdges = adj.get(u) || [];
      const uToMidIdx = uEdges.findIndex(e => e.to === midId);
      const midToV = outEdges.find(e => e.to === v);

      const vEdges = adj.get(v) || [];
      const vToMidIdx = vEdges.findIndex(e => e.to === midId);
      const midToU = outEdges.find(e => e.to === u);

      const canForward = uToMidIdx !== -1 && midToV && uEdges[uToMidIdx].highway === midToV.highway && uEdges[uToMidIdx].roadName === midToV.roadName;
      const canBackward = vToMidIdx !== -1 && midToU && vEdges[vToMidIdx].highway === midToU.highway && vEdges[vToMidIdx].roadName === midToU.roadName;

      if ((uToMidIdx !== -1 || midToV) && !canForward) continue;
      if ((vToMidIdx !== -1 || midToU) && !canBackward) continue;

      if (canForward) {
        const e1 = uEdges[uToMidIdx];
        const mergedVia = [
          ...(e1.viaCoords || []),
          [midPt.lat, midPt.lng],
          ...(midToV.viaCoords || [])
        ];
        uEdges[uToMidIdx] = {
          to: v,
          cost: e1.cost + midToV.cost,
          dist: e1.dist + midToV.dist,
          highway: e1.highway,
          roadName: e1.roadName,
          viaCoords: mergedVia
        };
        inSources.get(v).delete(midId);
        inSources.get(v).add(u);
      }

      if (canBackward) {
        const e1 = vEdges[vToMidIdx];
        const mergedVia = [
          ...(e1.viaCoords || []),
          [midPt.lat, midPt.lng],
          ...(midToU.viaCoords || [])
        ];
        vEdges[vToMidIdx] = {
          to: u,
          cost: e1.cost + midToU.cost,
          dist: e1.dist + midToU.dist,
          highway: e1.highway,
          roadName: e1.roadName,
          viaCoords: mergedVia
        };
        inSources.get(u).delete(midId);
        inSources.get(u).add(v);
      }

      adj.set(midId, []);
      inSources.delete(midId);
      contractedCount++;
    }

    return contractedCount;
  }

  function findNearestConnectedNodes(graph, lat, lng, maxDistM = 3500, limit = 10) {
    const candidates = [];
    for (const [id, pt] of graph.nodes.entries()) {
      const edges = graph.adj.get(id);
      if (!edges || edges.length === 0) continue;
      const d = haversineMeters(lat, lng, pt.lat, pt.lng);
      if (d <= maxDistM) {
        candidates.push({ id, dist: d, pt });
      }
    }
    candidates.sort((a, b) => a.dist - b.dist);
    return candidates.slice(0, limit);
  }

  function runAStarMulti(graph, startCandidates, goalCandidates, goalCenterLatLng) {
    if (!startCandidates || startCandidates.length === 0 || !goalCandidates || goalCandidates.length === 0) {
      return null;
    }

    const VGOAL = '__VIRTUAL_GOAL__';
    const goalCostMap = new Map();
    goalCandidates.forEach(c => {
      const exitCost = (c.dist / 6.0) * 3.5;
      goalCostMap.set(c.id, exitCost);
    });

    const gScore = new Map();
    const cameFrom = new Map();
    const edgeUsed = new Map();
    const open = new MinHeap();
    const closed = new Set();

    startCandidates.forEach(c => {
      const entryCost = (c.dist / 6.0) * 3.5;
      gScore.set(c.id, entryCost);
      const h = (haversineMeters(c.pt.lat, c.pt.lng, goalCenterLatLng[0], goalCenterLatLng[1]) / 25) * 0.85;
      open.push(c.id, entryCost + h);
    });

    let expansions = 0;
    const MAX_EXPANSIONS = 160000;

    while (open.size > 0) {
      const { node: current } = open.pop();
      if (current === VGOAL) {
        const nodeChain = [];
        const edgeChain = [];
        let curr = cameFrom.get(VGOAL);
        while (curr !== undefined) {
          nodeChain.push(curr);
          const e = edgeUsed.get(curr);
          if (e) edgeChain.push(e);
          curr = cameFrom.get(curr);
        }
        nodeChain.reverse();
        edgeChain.reverse();

        const latlngs = [];
        const roadMeta = [];
        let totalDist = 0;

        for (let i = 0; i < nodeChain.length; i++) {
          const pt = graph.nodes.get(nodeChain[i]);
          if (i === 0) {
            latlngs.push([pt.lat, pt.lng]);
            const firstEdge = edgeChain[0];
            roadMeta.push({
              highway: firstEdge ? firstEdge.highway : '',
              roadName: firstEdge ? firstEdge.roadName : ''
            });
          } else {
            const e = edgeChain[i - 1];
            totalDist += e ? e.dist : 0;
            const metaObj = {
              highway: e ? e.highway : '',
              roadName: e ? e.roadName : ''
            };
            if (e && Array.isArray(e.viaCoords)) {
              for (const vc of e.viaCoords) {
                latlngs.push([vc[0], vc[1]]);
                roadMeta.push(metaObj);
              }
            }
            latlngs.push([pt.lat, pt.lng]);
            roadMeta.push(metaObj);
          }
        }

        return { latlngs, distanceMeters: totalDist, roadMeta };
      }

      if (closed.has(current)) continue;
      closed.add(current);

      if (++expansions > MAX_EXPANSIONS) break;

      const curG = gScore.get(current);

      if (goalCostMap.has(current)) {
        const tentativeGoalG = curG + goalCostMap.get(current);
        const prevGoalG = gScore.get(VGOAL);
        if (prevGoalG === undefined || tentativeGoalG < prevGoalG) {
          gScore.set(VGOAL, tentativeGoalG);
          cameFrom.set(VGOAL, current);
          open.push(VGOAL, tentativeGoalG);
        }
      }

      const neighbors = graph.adj.get(current) || [];
      for (const edge of neighbors) {
        if (closed.has(edge.to)) continue;
        const tentativeG = curG + edge.cost;
        const prevG = gScore.get(edge.to);
        if (prevG === undefined || tentativeG < prevG) {
          gScore.set(edge.to, tentativeG);
          cameFrom.set(edge.to, current);
          edgeUsed.set(edge.to, edge);
          const nPt = graph.nodes.get(edge.to);
          const h = (haversineMeters(nPt.lat, nPt.lng, goalCenterLatLng[0], goalCenterLatLng[1]) / 25) * 0.85;
          open.push(edge.to, tentativeG + h);
        }
      }
    }
    return null;
  }

  // --- 地域区間（<=130km）向け：Overpass 幹線優先 A* ルーティング ---
  async function routeViaOverpassAStar(fromPt, toPt, unlockCircles, useHighways, freeMode = false, icConnector = null) {
    const minLat = Math.min(fromPt[0], toPt[0]);
    const maxLat = Math.max(fromPt[0], toPt[0]);
    const minLng = Math.min(fromPt[1], toPt[1]);
    const maxLng = Math.max(fromPt[1], toPt[1]);

    const distKm = haversineMeters(fromPt[0], fromPt[1], toPt[0], toPt[1]) / 1000;
    const pad = Math.max(0.04, Math.min(0.28, distKm * 0.0045 + 0.025));
    const bbox = `${(minLat - pad).toFixed(4)},${(minLng - pad).toFixed(4)},${(maxLat + pad).toFixed(4)},${(maxLng + pad).toFixed(4)}`;

    const majorRegex = useHighways ? MAJOR_HIGHWAYS_WITH_HWY : MAJOR_HIGHWAYS_NO_HWY;
    const freeRegex = useHighways ? FREE_HIGHWAYS_WITH_HWY : FREE_HIGHWAYS_NO_HWY;

    const icConnectorQueries = [];
    if (!useHighways && icConnector) {
      if (icConnector.fromHwyPt) {
        icConnectorQueries.push(
          `way(around:4500,${icConnector.fromHwyPt[0].toFixed(4)},${icConnector.fromHwyPt[1].toFixed(4)})["highway"~"^(motorway|motorway_link)$"]["access"!~"^(private|no)$"];`
        );
      }
      if (icConnector.toHwyPt) {
        icConnectorQueries.push(
          `way(around:4500,${icConnector.toHwyPt[0].toFixed(4)},${icConnector.toHwyPt[1].toFixed(4)})["highway"~"^(motorway|motorway_link)$"]["access"!~"^(private|no)$"];`
        );
      }
    }

    let queryBody = '';
    if (freeMode) {
      queryBody = `way(${bbox})["highway"~"^(${freeRegex})$"]["access"!~"^(private|no)$"];`;
    } else {
      const circleQueries = (unlockCircles || [])
        .map(c => `way(around:${c.radius},${c.lat.toFixed(4)},${c.lng.toFixed(4)})["highway"~"^(${LOCAL_HIGHWAYS})$"]["access"!~"^(private|no)$"];`)
        .join('\n');
      queryBody = `
        way(${bbox})["highway"~"^(${majorRegex})$"]["access"!~"^(private|no)$"];
        ${circleQueries}
        ${icConnectorQueries.join('\n')}
      `;
    }

    const query = `[out:json][timeout:12];(\n${queryBody}\n);out tags;>;out skel qt;`;
    const data = await fetchOverpass(query, 12000);
    const graph = buildGraphFromOverpass(data.elements || [], {
      isMajorOnlyGraph: !freeMode,
      allowTightFreeMode: freeMode,
      unlockCircles: freeMode ? null : unlockCircles,
      penalizeMotorway: !useHighways && icConnectorQueries.length > 0
    });

    const snapLimit = freeMode ? 2000 : 3500;
    const startCandidates = findNearestConnectedNodes(graph, fromPt[0], fromPt[1], snapLimit, 10);
    const goalCandidates = findNearestConnectedNodes(graph, toPt[0], toPt[1], snapLimit, 10);
    if (startCandidates.length === 0 || goalCandidates.length === 0) return null;

    const protectedIds = new Set([
      ...startCandidates.map(c => c.id),
      ...goalCandidates.map(c => c.id)
    ]);
    contractGraph(graph, protectedIds);

    const path = runAStarMulti(graph, startCandidates, goalCandidates, toPt);
    if (!path || path.latlngs.length < 2) return null;

    const latlngs = [...path.latlngs];
    const roadMeta = [...path.roadMeta];
    if (haversineMeters(fromPt[0], fromPt[1], latlngs[0][0], latlngs[0][1]) > 15) {
      latlngs.unshift([fromPt[0], fromPt[1]]);
      roadMeta.unshift({ highway: 'approach', roadName: '出発アプローチ' });
    }
    if (haversineMeters(toPt[0], toPt[1], latlngs[latlngs.length - 1][0], latlngs[latlngs.length - 1][1]) > 15) {
      latlngs.push([toPt[0], toPt[1]]);
      roadMeta.push({ highway: 'approach', roadName: '到着アプローチ' });
    }

    const totalDist = polylineLengthMeters(latlngs);
    const estDurationSec = Math.round(totalDist / 12.5);
    return {
      latlngs,
      roadMeta,
      distanceMeters: totalDist,
      durationSec: estDurationSec,
      engine: freeMode ? '解禁A*探索' : '独自主要道A*'
    };
  }

  // --- 長距離（130km超）・フォールバック向け：Valhalla幹線優先API ---
  async function routeViaValhalla(
    pointsLatLng,
    useHighways = true,
    freeMode = false,
    minRoadClass = null,
    zoom = 12,
    alreadyFiltered = false
  ) {
    const cleanPoints = alreadyFiltered
      ? pointsLatLng
      : simplifyHandStrokeByScale(pointsLatLng, zoom, 18);
    if (cleanPoints.length < 2) {
      throw new Error('Valhalla: 有効な座標点が2点未満です');
    }

    const locations = cleanPoints.map((p, idx) => {
      const loc = {
        lat: p[0],
        lon: p[1],
        type: idx === 0 || idx === cleanPoints.length - 1 ? 'break' : 'through'
      };
      if (minRoadClass) {
        loc.search_filter = { min_road_class: minRoadClass };
      }
      return loc;
    });

    const autoOpts = {
      use_highways: useHighways ? 0.95 : 0.15,
      use_tolls: useHighways ? 0.85 : 0.0,
      use_roads: freeMode ? 0.5 : 0.05,
      use_tracks: 0.0,
      use_living_streets: 0.0,
      exclude_unpaved: freeMode ? 0 : 1,
      service_penalty: freeMode ? 300 : 2500,
      service_factor: freeMode ? 3.0 : 12.0,
      alley_factor: 12.0,
      driveway_factor: 12.0,
      maneuver_penalty: 25
    };

    const body = {
      locations,
      costing: 'auto',
      costing_options: {
        auto: autoOpts
      },
      directions_options: {
        units: 'kilometers',
        language: 'ja-JP'
      }
    };

    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), 11000);
    try {
      const res = await fetch('https://valhalla1.openstreetmap.de/route', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(body),
        signal: controller.signal
      });
      clearTimeout(timer);

      if (!res.ok) {
        const errBody = await res.text().catch(() => '');
        if (res.status === 400) {
          if (minRoadClass) {
            return await routeViaValhalla(cleanPoints, useHighways, freeMode, null, zoom, true);
          }
          if (cleanPoints.length > 8) {
            const sparser = [cleanPoints[0]];
            const step = (cleanPoints.length - 1) / 7;
            for (let k = 1; k < 7; k++) {
              sparser.push(cleanPoints[Math.round(k * step)]);
            }
            sparser.push(cleanPoints[cleanPoints.length - 1]);
            if (sparser.length < cleanPoints.length && sparser.length >= 2) {
              return await routeViaValhalla(sparser, useHighways, freeMode, null, Math.max(6, zoom - 2), true);
            }
          }
        }
        throw new Error(`Valhalla HTTP ${res.status}: ${errBody}`);
      }

      const data = await res.json();
      if (!data.trip || !Array.isArray(data.trip.legs) || data.trip.legs.length === 0) {
        throw new Error('Valhalla empty trip');
      }

      let allLatLngs = [];
      let allRoadMeta = [];
      let totalDistM = 0;
      let totalSec = 0;

      data.trip.legs.forEach(leg => {
        const coords = decodePolyline(leg.shape, 6);
        const legMeta = new Array(coords.length).fill(null).map(() => ({
          highway: freeMode ? 'unclassified' : 'primary',
          roadName: ''
        }));

        const maneuvers = leg.maneuvers || [];
        maneuvers.forEach(m => {
          const startIdx = Math.max(0, m.begin_shape_index || 0);
          const endIdx = Math.min(coords.length - 1, m.end_shape_index || startIdx);
          const roadName = Array.isArray(m.street_names) && m.street_names[0] ? m.street_names[0] : '';
          const hwGuess = m.highway ? 'motorway' : (freeMode ? 'unclassified' : 'primary');
          for (let k = startIdx; k <= endIdx; k++) {
            legMeta[k] = { highway: hwGuess, roadName };
          }
        });

        if (allLatLngs.length > 0 && coords.length > 0) {
          allLatLngs = allLatLngs.concat(coords.slice(1));
          allRoadMeta = allRoadMeta.concat(legMeta.slice(1));
        } else {
          allLatLngs = allLatLngs.concat(coords);
          allRoadMeta = allRoadMeta.concat(legMeta);
        }
        totalDistM += (leg.summary.length || 0) * 1000;
        totalSec += leg.summary.time || 0;
      });

      return {
        latlngs: allLatLngs,
        roadMeta: allRoadMeta,
        distanceMeters: totalDistM,
        durationSec: totalSec,
        engine: 'Valhalla幹線優先'
      };
    } catch (err) {
      clearTimeout(timer);
      throw err;
    }
  }

  // --- 最終フォールバック：OSRM ---
  async function routeViaOSRM(pointsLatLng, zoom = 12, alreadyFiltered = false) {
    const cleanPoints = alreadyFiltered
      ? pointsLatLng
      : simplifyHandStrokeByScale(pointsLatLng, zoom, 18);
    const coordsStr = cleanPoints.map(p => `${p[1]},${p[0]}`).join(';');
    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), 8000);
    try {
      const res = await fetch(
        `https://router.project-osrm.org/route/v1/driving/${coordsStr}?overview=full&geometries=geojson`,
        { signal: controller.signal }
      );
      clearTimeout(timer);
      if (!res.ok) throw new Error(`OSRM HTTP ${res.status}`);
      const data = await res.json();
      if (!data.routes || !data.routes[0]) throw new Error('OSRM empty');
      const r = data.routes[0];
      const latlngs = r.geometry.coordinates.map(c => [c[1], c[0]]);
      const roadMeta = latlngs.map(() => ({ highway: 'primary', roadName: '' }));
      return {
        latlngs,
        roadMeta,
        distanceMeters: r.distance,
        durationSec: r.duration,
        engine: 'OSRMフォールバック'
      };
    } catch (err) {
      clearTimeout(timer);
      throw err;
    }
  }

  // --- 手書きチェーンから区間配列（segments）を正規化取得 ---
  function getNormalizedHandSegments(hr) {
    if (Array.isArray(hr.segments) && hr.segments.length > 0) {
      return hr.segments
        .filter(s => s && Array.isArray(s.latlngs) && s.latlngs.length >= 2)
        .map(s => ({
          mode: normalizeHandMode(s.mode),
          latlngs: s.latlngs
        }));
    }
    if (Array.isArray(hr.latlngs) && hr.latlngs.length >= 2) {
      return [{ mode: normalizeHandMode(hr.mode), latlngs: hr.latlngs }];
    }
    return [];
  }

  // --- 進行順を自動判定して手書きルート（連続チェーン含む）を最適な区間へ挿入する ---
  function buildOrderedRouteSequence(state) {
    const basePoints = [
      { type: 'point', latlng: [state.start.lat, state.start.lng] },
      ...(state.waypoints || []).map(wp => ({ type: 'point', latlng: [wp.lat, wp.lng] })),
      { type: 'point', latlng: [state.dest.lat, state.dest.lng] }
    ];

    const validHandRoutes = (state.handRoutes || [])
      .map(hr => ({ hr, segments: getNormalizedHandSegments(hr) }))
      .filter(item => item.segments.length > 0);
    if (validHandRoutes.length === 0) return basePoints;

    const bucketByLeg = new Array(basePoints.length - 1).fill(null).map(() => []);

    validHandRoutes.forEach(({ hr, segments }) => {
      const flat = [];
      segments.forEach((s, idx) => {
        if (idx === 0) flat.push(...s.latlngs);
        else flat.push(...s.latlngs.slice(1));
      });
      if (flat.length < 2) return;

      const hrStart = flat[0];
      const hrEnd = flat[flat.length - 1];
      const hrMid = flat[Math.floor(flat.length / 2)];

      let bestLegIdx = 0;
      let bestScore = Infinity;
      let bestProgressT = 0;

      for (let i = 0; i < basePoints.length - 1; i++) {
        const a = basePoints[i].latlng;
        const b = basePoints[i + 1].latlng;
        const segMid = pointToSegmentMeters(hrMid[0], hrMid[1], a[0], a[1], b[0], b[1]);
        const segStart = pointToSegmentMeters(hrStart[0], hrStart[1], a[0], a[1], b[0], b[1]);
        const score = segMid.dist + segStart.dist * 0.5;
        if (score < bestScore) {
          bestScore = score;
          bestLegIdx = i;
          bestProgressT = segStart.t;
        }
      }

      const segA = basePoints[bestLegIdx].latlng;
      const segB = basePoints[bestLegIdx + 1].latlng;
      const distNormal =
        haversineMeters(segA[0], segA[1], hrStart[0], hrStart[1]) +
        haversineMeters(hrEnd[0], hrEnd[1], segB[0], segB[1]);
      const distReversed =
        haversineMeters(segA[0], segA[1], hrEnd[0], hrEnd[1]) +
        haversineMeters(hrStart[0], hrStart[1], segB[0], segB[1]);

      // 上下線分離の高速道路（major_hwy）や幹線は描画前に順方向補正済みのため無闇に反転しない（unlockのみ救済反転）
      const hasDividedMajor = segments.some(s => s.mode === 'major_hwy' || s.mode === 'major_no_hwy');
      const shouldReverse = !hasDividedMajor && distReversed + 300 < distNormal;

      const orderedSegments = shouldReverse
        ? [...segments].reverse().map(s => ({ mode: s.mode, latlngs: [...s.latlngs].reverse() }))
        : segments;

      const orderedFlat = [];
      orderedSegments.forEach((s, idx) => {
        if (idx === 0) orderedFlat.push(...s.latlngs);
        else orderedFlat.push(...s.latlngs.slice(1));
      });

      bucketByLeg[bestLegIdx].push({
        type: 'hand',
        id: hr.id,
        latlngs: orderedFlat,
        segments: orderedSegments,
        firstMode: orderedSegments[0].mode,
        lastMode: orderedSegments[orderedSegments.length - 1].mode,
        progressT: bestProgressT
      });
    });

    const sequence = [];
    for (let i = 0; i < basePoints.length - 1; i++) {
      sequence.push(basePoints[i]);
      const hands = bucketByLeg[i].sort((x, y) => x.progressT - y.progressT);
      hands.forEach(h => sequence.push(h));
    }
    sequence.push(basePoints[basePoints.length - 1]);
    return sequence;
  }

  // --- メインルート計算（進行順挿入＋手書きモード別IC進入/退出連動＋複数区間並列計算） ---
  async function computeMainRoute(state) {
    const useHighways = Boolean(state.options && state.options.useHighways === true);
    const unlockCircles = [state.start, ...(state.waypoints || []), state.dest].filter(Boolean);
    const sequence = buildOrderedRouteSequence(state);

    const legSpecs = [];
    let cursorPt = sequence[0].latlng;
    let prevHandLastMode = null;

    for (let i = 1; i < sequence.length; i++) {
      const target = sequence[i];
      const targetPt = target.type === 'hand' ? target.latlngs[0] : target.latlng;
      const straightM = haversineMeters(cursorPt[0], cursorPt[1], targetPt[0], targetPt[1]);

      const fromIsHwy = prevHandLastMode === 'major_hwy';
      const toIsHwy = target.type === 'hand' && target.firstMode === 'major_hwy';
      const icConnector = (fromIsHwy || toIsHwy)
        ? {
            fromHwyPt: fromIsHwy ? cursorPt : null,
            toHwyPt: toIsHwy ? targetPt : null
          }
        : null;

      legSpecs.push({
        fromPt: cursorPt,
        toPt: targetPt,
        needsRouting: straightM > 25,
        icConnector,
        handTarget: target.type === 'hand' ? target : null
      });

      if (target.type === 'hand') {
        cursorPt = target.latlngs[target.latlngs.length - 1];
        prevHandLastMode = target.lastMode;
      } else {
        cursorPt = target.latlng;
        prevHandLastMode = null;
      }
    }

    const legResults = await Promise.all(
      legSpecs.map(spec =>
        spec.needsRouting
          ? computeSingleLeg(spec.fromPt, spec.toPt, unlockCircles, useHighways, false, spec.icConnector)
          : Promise.resolve(null)
      )
    );

    const combinedLatLngs = [];
    const combinedMeta = [];
    const engineUsedSet = new Set();
    let totalDistanceM = 0;
    let totalDurationSec = 0;

    function appendSegment(latlngs, meta) {
      if (!latlngs || latlngs.length === 0) return;
      if (combinedLatLngs.length === 0) {
        latlngs.forEach((p, idx) => {
          combinedLatLngs.push(p);
          combinedMeta.push((meta && meta[idx]) || { highway: '', roadName: '' });
        });
      } else {
        for (let i = 1; i < latlngs.length; i++) {
          combinedLatLngs.push(latlngs[i]);
          combinedMeta.push((meta && meta[i]) || { highway: '', roadName: '' });
        }
      }
    }

    legSpecs.forEach((spec, idx) => {
      const legResult = legResults[idx];
      if (legResult) {
        appendSegment(legResult.latlngs, legResult.roadMeta);
        totalDistanceM += legResult.distanceMeters;
        totalDurationSec += legResult.durationSec;
        engineUsedSet.add(legResult.engine);
      }

      if (spec.handTarget) {
        const target = spec.handTarget;
        target.segments.forEach(seg => {
          const hwLabel =
            seg.mode === 'major_hwy'
              ? 'motorway'
              : seg.mode === 'major_no_hwy'
                ? 'trunk'
                : 'unclassified';
          const nameLabel =
            seg.mode === 'major_hwy'
              ? '手書き高速優先区間'
              : seg.mode === 'major_no_hwy'
                ? '手書き主要道(高速禁止)区間'
                : '手書き解禁区間';
          const estSpeedMps =
            seg.mode === 'major_hwy' ? 20.0 : seg.mode === 'major_no_hwy' ? 13.5 : 9.5;

          const segMeta = seg.latlngs.map(() => ({
            highway: hwLabel,
            roadName: nameLabel
          }));
          appendSegment(seg.latlngs, segMeta);
          const segDist = polylineLengthMeters(seg.latlngs);
          totalDistanceM += segDist;
          totalDurationSec += Math.round(segDist / estSpeedMps);
        });
      }
    });

    const steps = buildTurnSteps(combinedLatLngs, combinedMeta);

    return {
      latlngs: combinedLatLngs,
      roadMeta: combinedMeta,
      steps,
      distanceKm: Number((totalDistanceM / 1000).toFixed(1)),
      durationMin: Math.max(1, Math.round(totalDurationSec / 60)),
      engineLabel: Array.from(engineUsedSet).join(' + ') || '手書き指定ルート'
    };
  }

  async function computeSingleLeg(fromPt, toPt, unlockCircles, useHighways, freeMode, icConnector = null) {
    const legKm = haversineMeters(fromPt[0], fromPt[1], toPt[0], toPt[1]) / 1000;

    if (legKm <= 130) {
      try {
        const aStarRes = await routeViaOverpassAStar(fromPt, toPt, unlockCircles, useHighways, freeMode, icConnector);
        if (aStarRes) return aStarRes;
      } catch (e) {
        console.warn('[Routing] Overpass A* failed, falling back to Valhalla:', e.message);
      }
    }

    try {
      return await routeViaValhalla([fromPt, toPt], useHighways, freeMode, null, 8);
    } catch (e) {
      console.warn('[Routing] Valhalla failed, falling back to OSRM:', e.message);
    }

    try {
      return await routeViaOSRM([fromPt, toPt], 8);
    } catch (e) {
      const d = haversineMeters(fromPt[0], fromPt[1], toPt[0], toPt[1]);
      return {
        latlngs: [fromPt, toPt],
        roadMeta: [{ highway: 'offline', roadName: '' }, { highway: 'offline', roadName: '' }],
        distanceMeters: d,
        durationSec: Math.round(d / 11.1),
        engine: 'オフライン直線'
      };
    }
  }

  // --- 画面④「解禁」ボタン用：現在地から元ルート復帰点への解禁リルート ---
  async function computeFreeReroute(fromPt, targetPt, useHighways = true) {
    return await computeSingleLeg(fromPt, targetPt, [], useHighways, true);
  }

  // --- 道路ランク重み付け＋上下線分離（一方通行）進行方向判定によるアンカー吸着 ---
  function computeWeightedSnapCost(distM, hw, mode) {
    if (mode === 'major_no_hwy') {
      // 国道バイパス(trunk)最優先、一般国道(primary)次点、県道(secondary/tertiary)強ペナルティ、高速(motorway)対象外
      switch (hw) {
        case 'trunk':          return distM * 0.42;
        case 'trunk_link':     return distM * 0.62 + 35;
        case 'primary':        return distM * 0.62 + 25;
        case 'primary_link':   return distM * 0.78 + 55;
        case 'secondary':      return distM * 1.85 + 260;
        case 'secondary_link': return distM * 2.00 + 290;
        case 'tertiary':       return distM * 3.20 + 520;
        case 'tertiary_link':  return distM * 3.40 + 550;
        default:               return Infinity;
      }
    }
    if (mode === 'major_hwy') {
      // 高速道路(motorway/motorway_link)とIC周辺を最優先、並走一般道への誤吸着を強く抑止
      switch (hw) {
        case 'motorway':       return distM * 0.32;
        case 'motorway_link':  return distM * 0.44 + 20;
        case 'trunk':          return distM * 1.50 + 300;
        case 'trunk_link':     return distM * 1.55 + 310;
        case 'primary':        return distM * 1.80 + 380;
        case 'primary_link':   return distM * 1.90 + 400;
        case 'secondary':      return distM * 2.70 + 580;
        case 'secondary_link': return distM * 2.85 + 600;
        default:               return Infinity;
      }
    }
    // unlock（解禁モード）：細街路含め軌跡近傍へ素直に吸着
    if (hw === 'service') return distM * 1.15 + 35;
    return distM;
  }

  async function snapAnchorsWithRoadWeights(anchors, rawMode, zoom = 12) {
    const mode = normalizeHandMode(rawMode);
    if (!anchors || anchors.length === 0) return { snappedAnchors: [], matchedRoadCount: 0 };

    const centerLat = anchors[0].lat;
    const metersPerPixel = (156543.03392 * Math.cos(toRad(centerLat))) / Math.pow(2, zoom);

    const searchRadiusM =
      mode === 'major_hwy'
        ? Math.max(950, Math.min(2500, Math.round(metersPerPixel * 26)))
        : mode === 'major_no_hwy'
          ? Math.max(650, Math.min(1800, Math.round(metersPerPixel * 22)))
          : Math.max(220, Math.min(800, Math.round(metersPerPixel * 14)));

    const snapRegex =
      mode === 'major_no_hwy'
        ? MAJOR_HIGHWAYS_NO_HWY
        : mode === 'major_hwy'
          ? 'motorway|motorway_link|trunk|trunk_link|primary|primary_link|secondary|secondary_link'
          : FREE_HIGHWAYS_WITH_HWY;

    const aroundQueries = anchors
      .map(a => `way(around:${searchRadiusM},${a.lat.toFixed(5)},${a.lng.toFixed(5)})["highway"~"^(${snapRegex})$"]["access"!~"^(private|no)$"];`)
      .join('\n');
    const query = `[out:json][timeout:10];(\n${aroundQueries}\n);out tags geom;`;

    let ways = [];
    try {
      const data = await fetchOverpass(query, 10000);
      ways = (data.elements || []).filter(el => {
        if (el.type !== 'way' || !Array.isArray(el.geometry) || el.geometry.length < 2) return false;
        return !isNarrowOrRestrictedRoad(el.tags, { allowTightFreeMode: mode === 'unlock' });
      });
    } catch (err) {
      console.warn('[Routing] Anchor Overpass snap skipped, delegating snap to Valhalla:', err.message);
      return {
        snappedAnchors: anchors.map(a => ({
          lat: a.lat,
          lng: a.lng,
          heading: a.bearing,
          highway: '',
          snapped: false
        })),
        matchedRoadCount: -1
      };
    }

    if (ways.length === 0) {
      return { snappedAnchors: [], matchedRoadCount: 0 };
    }

    const snapped = [];
    let snappedCount = 0;

    for (const anchor of anchors) {
      let bestScore = Infinity;
      let bestMatch = null;

      for (const w of ways) {
        const tags = w.tags || {};
        const hw = tags.highway;
        if (mode === 'major_no_hwy' && (hw === 'motorway' || hw === 'motorway_link')) continue;

        const oneway = tags.oneway;
        const isRoundabout = tags.junction === 'roundabout';
        const forwardOnly = oneway === 'yes' || oneway === '1' || oneway === 'true' || isRoundabout;
        const reverseOnly = oneway === '-1';

        for (let i = 0; i < w.geometry.length - 1; i++) {
          const gA = w.geometry[i];
          const gB = w.geometry[i + 1];
          const seg = pointToSegmentMeters(anchor.lat, anchor.lng, gA.lat, gA.lon, gB.lat, gB.lon);
          if (seg.dist > searchRadiusM) continue;

          const rankCost = computeWeightedSnapCost(seg.dist, hw, mode);
          if (!Number.isFinite(rankCost)) continue;

          const segBearingFwd = bearingDeg(gA.lat, gA.lon, gB.lat, gB.lon);
          const segBearingRev = (segBearingFwd + 180) % 360;

          let travelBearing = segBearingFwd;
          let angDiff = 0;

          if (forwardOnly) {
            travelBearing = segBearingFwd;
            angDiff = Math.abs(angleDiffDeg(anchor.bearing, travelBearing));
            if (angDiff > 105) continue; // 上下線分離の逆走車線を完全除外
          } else if (reverseOnly) {
            travelBearing = segBearingRev;
            angDiff = Math.abs(angleDiffDeg(anchor.bearing, travelBearing));
            if (angDiff > 105) continue;
          } else {
            const dFwd = Math.abs(angleDiffDeg(anchor.bearing, segBearingFwd));
            const dRev = Math.abs(angleDiffDeg(anchor.bearing, segBearingRev));
            if (dFwd <= dRev) {
              travelBearing = segBearingFwd;
              angDiff = dFwd;
            } else {
              travelBearing = segBearingRev;
              angDiff = dRev;
            }
          }

          const dirPenalty = angDiff <= 35 ? angDiff * 0.6 : 21 + (angDiff - 35) * 3.6;
          const totalScore = rankCost + dirPenalty;

          if (totalScore < bestScore) {
            bestScore = totalScore;
            bestMatch = {
              lat: Number(seg.projLat.toFixed(6)),
              lng: Number(seg.projLng.toFixed(6)),
              heading: travelBearing,
              highway: hw,
              snapped: true
            };
          }
        }
      }

      if (bestMatch) {
        snappedCount++;
        const prev = snapped[snapped.length - 1];
        if (!prev || haversineMeters(prev.lat, prev.lng, bestMatch.lat, bestMatch.lng) >= 60) {
          snapped.push(bestMatch);
        }
      } else {
        snapped.push({
          lat: anchor.lat,
          lng: anchor.lng,
          heading: anchor.bearing,
          highway: '',
          snapped: false
        });
      }
    }

    return { snappedAnchors: snapped, matchedRoadCount: snappedCount };
  }

  // --- 吸着済みアンカー点同士をモード別設定の Valhalla で滑らかに接続 ---
  async function routeHandAnchorsViaValhalla(snappedAnchors, mode, baseUseHighways = false, useStrictSearchFilter = true) {
    const locations = snappedAnchors.map((a, idx) => {
      const loc = {
        lat: a.lat,
        lon: a.lng,
        type: idx === 0 || idx === snappedAnchors.length - 1 ? 'break' : 'through'
      };
      if (typeof a.heading === 'number' && Number.isFinite(a.heading) && useStrictSearchFilter) {
        loc.heading = Math.round(((a.heading % 360) + 360) % 360);
        loc.heading_tolerance = 65;
      }
      if (useStrictSearchFilter) {
        if (mode === 'major_no_hwy') {
          loc.search_filter = { max_road_class: 'trunk', min_road_class: 'tertiary' };
        } else if (mode === 'major_hwy') {
          loc.search_filter = { max_road_class: 'motorway', min_road_class: 'secondary' };
        }
      }
      return loc;
    });

    let autoOpts;
    if (mode === 'major_hwy') {
      autoOpts = {
        use_highways: 1.0,
        use_tolls: 1.0,
        use_roads: 0.05,
        use_tracks: 0.0,
        use_living_streets: 0.0,
        exclude_unpaved: 1,
        service_penalty: 2500,
        service_factor: 12.0,
        alley_factor: 12.0,
        driveway_factor: 12.0,
        maneuver_penalty: 25
      };
    } else if (mode === 'major_no_hwy') {
      autoOpts = {
        use_highways: 0.35,
        use_tolls: 0.0,
        use_roads: 0.05,
        use_tracks: 0.0,
        use_living_streets: 0.0,
        exclude_unpaved: 1,
        service_penalty: 2500,
        service_factor: 12.0,
        alley_factor: 12.0,
        driveway_factor: 12.0,
        maneuver_penalty: 30
      };
    } else {
      autoOpts = {
        use_highways: baseUseHighways ? 0.5 : 0.1,
        use_tolls: baseUseHighways ? 0.5 : 0.0,
        use_roads: 0.85,
        use_tracks: 0.0,
        use_living_streets: 0.4,
        exclude_unpaved: 0,
        service_penalty: 150,
        service_factor: 2.0,
        alley_factor: 2.0,
        driveway_factor: 3.0,
        maneuver_penalty: 10
      };
    }

    const body = {
      locations,
      costing: 'auto',
      costing_options: { auto: autoOpts },
      directions_options: { units: 'kilometers', language: 'ja-JP' }
    };

    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), 11000);
    try {
      const res = await fetch('https://valhalla1.openstreetmap.de/route', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(body),
        signal: controller.signal
      });
      clearTimeout(timer);

      if (!res.ok) {
        const errText = await res.text().catch(() => '');
        if (res.status === 400 && useStrictSearchFilter) {
          return await routeHandAnchorsViaValhalla(snappedAnchors, mode, baseUseHighways, false);
        }
        throw new Error(`Valhalla hand-route HTTP ${res.status}: ${errText}`);
      }

      const data = await res.json();
      if (!data.trip || !Array.isArray(data.trip.legs) || data.trip.legs.length === 0) {
        throw new Error('Valhalla hand-route empty trip');
      }

      let allLatLngs = [];
      let touchedMotorway = false;

      data.trip.legs.forEach(leg => {
        const coords = decodePolyline(leg.shape, 6);
        (leg.maneuvers || []).forEach(m => {
          const names = Array.isArray(m.street_names) ? m.street_names.join(' ') : '';
          if (m.toll || (m.highway && /自動車道|高速/.test(names))) {
            touchedMotorway = true;
          }
        });
        if (allLatLngs.length > 0 && coords.length > 0) {
          allLatLngs = allLatLngs.concat(coords.slice(1));
        } else {
          allLatLngs = allLatLngs.concat(coords);
        }
      });

      return { latlngs: allLatLngs, touchedMotorway };
    } catch (err) {
      clearTimeout(timer);
      throw err;
    }
  }

  // --- Overpass A* によるアンカー間フォールバック接続（高速禁止の厳密保証・Valhalla障害時用） ---
  async function routeHandAnchorsViaOverpassAStar(snappedAnchors, mode) {
    let minLat = Infinity, maxLat = -Infinity, minLng = Infinity, maxLng = -Infinity;
    snappedAnchors.forEach(a => {
      if (a.lat < minLat) minLat = a.lat;
      if (a.lat > maxLat) maxLat = a.lat;
      if (a.lng < minLng) minLng = a.lng;
      if (a.lng > maxLng) maxLng = a.lng;
    });

    const spanKm = haversineMeters(minLat, minLng, maxLat, maxLng) / 1000;
    if (spanKm > 110) return null;

    const pad = Math.max(0.025, Math.min(0.18, spanKm * 0.003 + 0.015));
    const bbox = `${(minLat - pad).toFixed(4)},${(minLng - pad).toFixed(4)},${(maxLat + pad).toFixed(4)},${(maxLng + pad).toFixed(4)}`;
    const regex =
      mode === 'major_no_hwy'
        ? MAJOR_HIGHWAYS_NO_HWY
        : mode === 'major_hwy'
          ? MAJOR_HIGHWAYS_WITH_HWY
          : FREE_HIGHWAYS_WITH_HWY;

    const query = `[out:json][timeout:11];way(${bbox})["highway"~"^(${regex})$"]["access"!~"^(private|no)$"];out tags;>;out skel qt;`;
    const data = await fetchOverpass(query, 11000);
    const graph = buildGraphFromOverpass(data.elements || [], {
      isMajorOnlyGraph: mode !== 'unlock',
      allowTightFreeMode: mode === 'unlock',
      favorMotorway: mode === 'major_hwy'
    });
    if (graph.nodes.size === 0) return null;

    const clusters = [];
    const protectedIds = new Set();
    for (const a of snappedAnchors) {
      const cands = findNearestConnectedNodes(graph, a.lat, a.lng, mode === 'unlock' ? 800 : 2000, 5);
      if (cands.length === 0) return null;
      clusters.push(cands);
      cands.forEach(c => protectedIds.add(c.id));
    }

    contractGraph(graph, protectedIds);

    const combined = [];
    for (let i = 0; i < clusters.length - 1; i++) {
      const fromC = clusters[i].map(c => ({ id: c.id, dist: c.dist, pt: c.pt }));
      const toC = clusters[i + 1].map(c => ({ id: c.id, dist: c.dist, pt: c.pt }));
      const seg = runAStarMulti(graph, fromC, toC, [snappedAnchors[i + 1].lat, snappedAnchors[i + 1].lng]);
      if (!seg || seg.latlngs.length < 2) return null;
      if (combined.length === 0) combined.push(...seg.latlngs);
      else combined.push(...seg.latlngs.slice(1));
    }
    return combined.length >= 2 ? combined : null;
  }

  // --- 四角エリア削除で分断された中間区間の両端を最寄り主要道へ再吸着し、モードに従って滑らか再接続 ---
  async function reconnectSplitSegment(entryPt, exitPt, entryBearing, exitBearing, rawMode, baseUseHighways = false, zoom = 13) {
    const mode = normalizeHandMode(rawMode);
    if (!entryPt || !exitPt) return null;

    const fallbackBearing = bearingDeg(entryPt[0], entryPt[1], exitPt[0], exitPt[1]);
    const anchors = [
      {
        lat: entryPt[0],
        lng: entryPt[1],
        bearing: typeof entryBearing === 'number' && Number.isFinite(entryBearing) ? entryBearing : fallbackBearing
      },
      {
        lat: exitPt[0],
        lng: exitPt[1],
        bearing: typeof exitBearing === 'number' && Number.isFinite(exitBearing) ? exitBearing : fallbackBearing
      }
    ];

    let snappedAnchors = anchors.map(a => ({ lat: a.lat, lng: a.lng, heading: a.bearing, highway: '', snapped: false }));
    try {
      const snapRes = await snapAnchorsWithRoadWeights(anchors, mode, Math.max(13, zoom));
      if (snapRes && Array.isArray(snapRes.snappedAnchors) && snapRes.snappedAnchors.length >= 2) {
        snappedAnchors = snapRes.snappedAnchors;
      }
    } catch (e) {}

    try {
      const valRes = await routeHandAnchorsViaValhalla(snappedAnchors, mode, baseUseHighways, true);
      if (valRes && Array.isArray(valRes.latlngs) && valRes.latlngs.length >= 2) {
        if (mode === 'major_no_hwy' && valRes.touchedMotorway) {
          try {
            const strictNoHwy = await routeHandAnchorsViaOverpassAStar(snappedAnchors, 'major_no_hwy');
            if (strictNoHwy && strictNoHwy.length >= 2) {
              return strictNoHwy;
            }
          } catch (eStrict) {}
        }
        return valRes.latlngs;
      }
    } catch (eVal) {
      console.warn('[Routing] reconnectSplitSegment Valhalla failed, falling back to Overpass A*:', eVal.message);
    }

    try {
      const aStarLatLngs = await routeHandAnchorsViaOverpassAStar(snappedAnchors, mode);
      if (aStarLatLngs && aStarLatLngs.length >= 2) {
        return aStarLatLngs;
      }
    } catch (eAStar) {}

    return [entryPt, exitPt];
  }

  // --- 異種モード結合時の継ぎ目（ICランプ〜一般国道等）を道路形状で滑らかに橋渡し ---
  async function computeTransitionBridge(ptA, ptB, modeA, modeB) {
    const d = haversineMeters(ptA[0], ptA[1], ptB[0], ptB[1]);
    if (d <= 22) return [ptA, ptB];
    const involvesHwy = normalizeHandMode(modeA) === 'major_hwy' || normalizeHandMode(modeB) === 'major_hwy';
    const involvesUnlock = normalizeHandMode(modeA) === 'unlock' || normalizeHandMode(modeB) === 'unlock';
    try {
      const res = await routeViaValhalla([ptA, ptB], involvesHwy, involvesUnlock, null, 14, true);
      if (res && Array.isArray(res.latlngs) && res.latlngs.length >= 2) {
        return res.latlngs;
      }
    } catch (e) {}
    return [ptA, ptB];
  }

  // --- 手書きストロークの3モード重み付け吸着＆Valhalla滑らか整形 ---
  async function matchHandStroke(rawLatLngs, rawMode, useHighways = false, zoom = 12) {
    const mode = normalizeHandMode(rawMode);
    if (!rawLatLngs || rawLatLngs.length < 2) {
      return { ok: false, reason: '描画線が短すぎます。もう少し長く描いてください。' };
    }

    // 1. 最小限のアンカー点（始点・最大1〜2屈曲点・終点）へ徹底間引き
    const anchors = extractMinimalHandAnchors(rawLatLngs, mode, zoom);
    if (anchors.length < 2) {
      return {
        ok: false,
        reason: mode === 'unlock'
          ? '描画線が短すぎます。もう少し長く描いてください。'
          : '描画線が短すぎます。主要道路に沿ってもう少し長くなぞってください。'
      };
    }

    // 2. 道路ランク重み付け＋上下線方向判定でアンカー点を目標道路へ吸着
    const { snappedAnchors, matchedRoadCount } = await snapAnchorsWithRoadWeights(anchors, mode, zoom);
    if (matchedRoadCount === 0 || snappedAnchors.length < 2) {
      return {
        ok: false,
        reason: mode === 'major_hwy'
          ? 'なぞった周辺に高速道路・主要道路が見つかりませんでした。高速道路付近をなぞるか別モードをお試しください。'
          : mode === 'major_no_hwy'
            ? 'なぞった周辺に国道・主要道路が見つかりませんでした。解禁モードをお試しください。'
            : 'なぞった周辺に通行可能な道路が見つかりませんでした。'
      };
    }

    // 3. 吸着したアンカー点同士をモード設定に沿った Valhalla で滑らかな1本道に接続
    try {
      const valRes = await routeHandAnchorsViaValhalla(snappedAnchors, mode, useHighways, true);
      if (valRes && Array.isArray(valRes.latlngs) && valRes.latlngs.length >= 2) {
        // 高速禁止モードで無料自動車道等に誤進入した場合のみ Overpass 高速除外A* で厳密補正
        if (mode === 'major_no_hwy' && valRes.touchedMotorway) {
          try {
            const strictNoHwy = await routeHandAnchorsViaOverpassAStar(snappedAnchors, 'major_no_hwy');
            if (strictNoHwy && strictNoHwy.length >= 2) {
              return { ok: true, latlngs: strictNoHwy, mode };
            }
          } catch (eStrict) {}
        }
        return { ok: true, latlngs: valRes.latlngs, mode };
      }
    } catch (valErr) {
      console.warn('[Routing] Valhalla hand-anchor routing failed, falling back to Overpass A*:', valErr.message);
    }

    // 4. Valhalla一時障害時のフォールバック（Overpass A* -> OSRM）
    try {
      const aStarLatLngs = await routeHandAnchorsViaOverpassAStar(snappedAnchors, mode);
      if (aStarLatLngs && aStarLatLngs.length >= 2) {
        return { ok: true, latlngs: aStarLatLngs, mode };
      }
    } catch (aErr) {
      console.warn('[Routing] Overpass hand-anchor fallback failed:', aErr.message);
    }

    if (mode !== 'major_no_hwy') {
      try {
        const osrmPts = snappedAnchors.map(a => [a.lat, a.lng]);
        const osrmRes = await routeViaOSRM(osrmPts, zoom, true);
        if (osrmRes && osrmRes.latlngs && osrmRes.latlngs.length >= 2) {
          return { ok: true, latlngs: osrmRes.latlngs, mode };
        }
      } catch (oErr) {}
    }

    return { ok: false, reason: '道路へのルート吸着に失敗しました。通信状況をご確認のうえ再度なぞってください。' };
  }

  // --- ルート形状から案内ステップ（右折・左折・直進等）を自動生成 ---
  function buildTurnSteps(latlngs, roadMeta) {
    if (!latlngs || latlngs.length < 2) return [];

    const cumDist = [0];
    for (let i = 1; i < latlngs.length; i++) {
      cumDist.push(cumDist[i - 1] + haversineMeters(latlngs[i - 1][0], latlngs[i - 1][1], latlngs[i][0], latlngs[i][1]));
    }
    const totalLen = cumDist[cumDist.length - 1];

    const steps = [];
    let lastTurnDist = -200;

    for (let i = 1; i < latlngs.length - 1; i++) {
      let prevIdx = i - 1;
      while (prevIdx > 0 && cumDist[i] - cumDist[prevIdx] < 35) prevIdx--;
      let nextIdx = i + 1;
      while (nextIdx < latlngs.length - 1 && cumDist[nextIdx] - cumDist[i] < 35) nextIdx++;

      const bIn = bearingDeg(latlngs[prevIdx][0], latlngs[prevIdx][1], latlngs[i][0], latlngs[i][1]);
      const bOut = bearingDeg(latlngs[i][0], latlngs[i][1], latlngs[nextIdx][0], latlngs[nextIdx][1]);
      const diff = angleDiffDeg(bIn, bOut);
      const absDiff = Math.abs(diff);

      if (absDiff >= 34 && cumDist[i] - lastTurnDist >= 90) {
        let action = '直進';
        if (diff > 125) action = '鋭角右折';
        else if (diff >= 55) action = '右折';
        else if (diff >= 34) action = 'やや右折';
        else if (diff < -125) action = '鋭角左折';
        else if (diff <= -55) action = '左折';
        else if (diff <= -34) action = 'やや左折';

        const meta = (roadMeta && roadMeta[nextIdx]) || {};
        steps.push({
          pointIndex: i,
          latlng: latlngs[i],
          distFromStartM: cumDist[i],
          action,
          roadName: meta.roadName || ''
        });
        lastTurnDist = cumDist[i];
      }
    }

    steps.push({
      pointIndex: latlngs.length - 1,
      latlng: latlngs[latlngs.length - 1],
      distFromStartM: totalLen,
      action: '目的地に到着',
      roadName: ''
    });

    return steps;
  }

  return {
    normalizeHandMode,
    extractMinimalHandAnchors,
    haversineMeters,
    bearingDeg,
    angleDiffDeg,
    pointToSegmentMeters,
    polylineLengthMeters,
    searchPlaces,
    checkAllPointsMajorConnection,
    computeMainRoute,
    computeFreeReroute,
    computeTransitionBridge,
    reconnectSplitSegment,
    matchHandStroke,
    buildTurnSteps
  };
})();
