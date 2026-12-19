/**
 * routing.js
 * 自動車専用・幹線道路優先ルーティング（Valhalla幹線優先メイン／OSRMフォールバック／最終オフライン直線）、
 * 手書き3モード（major_no_hwy / major_hwy / unlock）最小アンカー抽出＋道路ランク重み付け吸着＋Valhalla滑らか整形
 * ※旧・独自A*探索ロジックは archive/legacy_astar_routing.js へ退避済み（未読み込み）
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

  // 手書き吸着・マップマッチング調整用定数（Overpass全4ミラー・6000ms対応）
  const OVERPASS_SNAP_TIMEOUT_MS = 6000;
  const OVERPASS_SNAP_MAX_ATTEMPTS = OVERPASS_ENDPOINTS.length;
  const MAX_ONEWAY_SNAP_ANGLE_DEG = 88;
  const TRACE_ROUTE_URL = 'https://valhalla1.openstreetmap.de/trace_route';
  const TRACE_ROUTE_TIMEOUT_MS = 8000;
  const TRACE_ROUTE_MAX_POINTS = 90;
  const TRACE_ROUTE_MIN_SPACING_M = 35;
  const TRACE_ROUTE_MAX_SPACING_M = 80;
  const TRACE_ROUTE_OPTIONS = {
    gps_accuracy: 40,
    search_radius: 60
  };

  // 主要道路（一般県道クラスの tertiary までを幹線ネットワークに含める）
  const MAJOR_HIGHWAYS_WITH_HWY = 'motorway|motorway_link|trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link';
  const MAJOR_HIGHWAYS_NO_HWY = 'trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link';

  // 解禁モード手書き吸着・緊急リルート用（生活道路・施設アクセスは許容しつつ歩道/農道は除外）
  const FREE_HIGHWAYS_WITH_HWY = `${MAJOR_HIGHWAYS_WITH_HWY}|unclassified|residential|service`;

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

  function offsetLatLngMeters(lat, lng, bearingDegVal, distMeters) {
    const R = 6378137;
    const brng = toRad(bearingDegVal);
    const lat1 = toRad(lat);
    const lng1 = toRad(lng);
    const dByR = distMeters / R;
    const lat2 = Math.asin(
      Math.sin(lat1) * Math.cos(dByR) +
      Math.cos(lat1) * Math.sin(dByR) * Math.cos(brng)
    );
    const lng2 = lng1 + Math.atan2(
      Math.sin(brng) * Math.sin(dByR) * Math.cos(lat1),
      Math.cos(dByR) - Math.sin(lat1) * Math.sin(lat2)
    );
    return [Number(toDeg(lat2).toFixed(6)), Number(toDeg(lng2).toFixed(6))];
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

    // 主要道路モード（major_no_hwy / major_hwy）：市街地L字・緩いカーブも残しつつ最大5点、全長に応じて最低3〜4点を補強
    const dpEps = Math.max(110, totalLenM * 0.04, metersPerPixel * 12);
    const dp = douglasPeucker(despiked, dpEps);
    const startPt = despiked[0];
    const endPt = despiked[despiked.length - 1];
    const minAnchorGapM = Math.max(220, totalLenM * 0.11);

    const cumDespiked = [0];
    for (let i = 1; i < despiked.length; i++) {
      cumDespiked.push(
        cumDespiked[i - 1] + haversineMeters(despiked[i - 1][0], despiked[i - 1][1], despiked[i][0], despiked[i][1])
      );
    }

    function sampleAlongDespiked(targetDistM) {
      const clamped = Math.max(0, Math.min(totalLenM, targetDistM));
      let idx = 0;
      while (idx < cumDespiked.length - 2 && cumDespiked[idx + 1] < clamped) {
        idx++;
      }
      const d0 = cumDespiked[idx];
      const d1 = cumDespiked[idx + 1] || d0 + 1;
      const ratio = Math.max(0, Math.min(1, (clamped - d0) / Math.max(0.01, d1 - d0)));
      const a = despiked[idx];
      const b = despiked[idx + 1] || a;
      const pt = [
        Number((a[0] + (b[0] - a[0]) * ratio).toFixed(6)),
        Number((a[1] + (b[1] - a[1]) * ratio).toFixed(6))
      ];
      return { pt, rawIdx: ratio < 0.5 ? idx : idx + 1, distM: clamped, isFiller: true };
    }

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

      if (turnAngle < 14 && chordSeg.dist < Math.max(140, totalLenM * 0.045)) {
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
        distM: cumDespiked[rawIdx],
        isFiller: false,
        importance: chordSeg.dist * (1 + turnAngle / 45)
      });
    }

    interiorCandidates.sort((a, b) => b.importance - a.importance);
    const chosenInteriors = [];
    for (const cand of interiorCandidates) {
      if (chosenInteriors.length >= 3) break;
      const tooClose = chosenInteriors.some(
        c => haversineMeters(c.pt[0], c.pt[1], cand.pt[0], cand.pt[1]) < minAnchorGapM
      );
      if (!tooClose) {
        chosenInteriors.push(cand);
      }
    }
    chosenInteriors.sort((a, b) => a.distM - b.distM);

    const anchorEntries = [
      { pt: startPt, rawIdx: 0, distM: 0, isFiller: false },
      ...chosenInteriors,
      { pt: endPt, rawIdx: despiked.length - 1, distM: totalLenM, isFiller: false }
    ];

    // 全長に応じた最低アンカー点数ルールは major_no_hwy のみに限定（major_hwy は補強点を入れず2点〜屈曲点のみ）
    if (mode === 'major_no_hwy') {
      const requiredMinAnchors = totalLenM >= 1200 ? 4 : totalLenM >= 400 ? 3 : 2;
      if (anchorEntries.length < requiredMinAnchors) {
        if (anchorEntries.length === 2 && requiredMinAnchors === 3) {
          anchorEntries.splice(1, 0, sampleAlongDespiked(totalLenM / 2));
        } else if (anchorEntries.length === 2 && requiredMinAnchors === 4) {
          anchorEntries.splice(1, 0, sampleAlongDespiked(totalLenM / 3), sampleAlongDespiked((totalLenM * 2) / 3));
        } else {
          while (anchorEntries.length < requiredMinAnchors) {
            let widestIdx = 0;
            let widestGap = -1;
            for (let k = 0; k < anchorEntries.length - 1; k++) {
              const gap = anchorEntries[k + 1].distM - anchorEntries[k].distM;
              if (gap > widestGap) {
                widestGap = gap;
                widestIdx = k;
              }
            }
            if (widestGap <= 10) break;
            const midDist = (anchorEntries[widestIdx].distM + anchorEntries[widestIdx + 1].distM) / 2;
            anchorEntries.splice(widestIdx + 1, 0, sampleAlongDespiked(midDist));
          }
        }
      }
    }

    return anchorEntries.map(entry => ({
      lat: entry.pt[0],
      lng: entry.pt[1],
      bearing: computeStrokeTangentBearing(despiked, entry.rawIdx, 200),
      isFiller: Boolean(entry.isFiller)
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

  async function fetchOverpass(query, timeoutMs = 11000, maxAttempts = OVERPASS_ENDPOINTS.length) {
    const cacheKey = query.replace(/\s+/g, ' ').trim();
    if (overpassCache.has(cacheKey)) {
      return overpassCache.get(cacheKey);
    }

    let lastErr = null;
    const total = OVERPASS_ENDPOINTS.length;
    const limit = Math.max(1, Math.min(total, Number(maxAttempts) || total));

    for (let attempt = 0; attempt < limit; attempt++) {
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

  // --- メインルート探索：Valhalla幹線優先API ---
  async function routeViaValhalla(
    pointsLatLng,
    useHighways = true,
    freeMode = false,
    minRoadClass = null,
    zoom = 12,
    alreadyFiltered = false,
    extraOpts = {}
  ) {
    const cleanPoints = alreadyFiltered
      ? pointsLatLng
      : simplifyHandStrokeByScale(pointsLatLng, zoom, 18);
    if (cleanPoints.length < 2) {
      throw new Error('Valhalla: 有効な座標点が2点未満です');
    }

    const normOpts = typeof extraOpts === 'boolean'
      ? { icBridgeTollHint: extraOpts }
      : (extraOpts || {});
    const icBridgeTollHint = Boolean(normOpts.icBridgeTollHint);
    const fromHeading = typeof normOpts.fromHeading === 'number' && Number.isFinite(normOpts.fromHeading) ? normOpts.fromHeading : null;
    const toHeading = typeof normOpts.toHeading === 'number' && Number.isFinite(normOpts.toHeading) ? normOpts.toHeading : null;
    const headingStage = typeof normOpts.headingStage === 'number' ? normOpts.headingStage : 0;
    const hasHeading = fromHeading !== null || toHeading !== null;
    const headingTolerance = headingStage === 0 ? 65 : 95;

    const locations = cleanPoints.map((p, idx) => {
      const loc = {
        lat: p[0],
        lon: p[1],
        type: idx === 0 || idx === cleanPoints.length - 1 ? 'break' : 'through'
      };
      if (headingStage < 2) {
        if (idx === 0 && fromHeading !== null) {
          loc.heading = Math.round(((fromHeading % 360) + 360) % 360);
          loc.heading_tolerance = headingTolerance;
        } else if (idx === cleanPoints.length - 1 && toHeading !== null) {
          loc.heading = Math.round(((toHeading % 360) + 360) % 360);
          loc.heading_tolerance = headingTolerance;
        }
      }
      if (minRoadClass) {
        loc.search_filter = { min_road_class: minRoadClass };
      }
      return loc;
    });

    const tollOpts = useHighways
      ? { use_highways: 0.95, use_tolls: 0.90, toll_booth_penalty: 0, toll_booth_cost: 0 }
      : icBridgeTollHint
        ? { use_highways: 0.80, use_tolls: 0.05, toll_booth_penalty: 300, toll_booth_cost: 60 }
        : { use_highways: 0.80, use_tolls: 0.0, toll_booth_penalty: 3000, toll_booth_cost: 600 };

    const autoOpts = {
      ...tollOpts,
      use_tracks: 0.0,
      use_living_streets: freeMode ? 0.4 : 0.0,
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
            return await routeViaValhalla(cleanPoints, useHighways, freeMode, null, zoom, true, normOpts);
          }
          if (hasHeading && headingStage < 2) {
            return await routeViaValhalla(cleanPoints, useHighways, freeMode, null, zoom, true, {
              ...normOpts,
              headingStage: headingStage + 1
            });
          }
          if (cleanPoints.length > 8) {
            const sparser = [cleanPoints[0]];
            const step = (cleanPoints.length - 1) / 7;
            for (let k = 1; k < 7; k++) {
              sparser.push(cleanPoints[Math.round(k * step)]);
            }
            sparser.push(cleanPoints[cleanPoints.length - 1]);
            if (sparser.length < cleanPoints.length && sparser.length >= 2) {
              return await routeViaValhalla(sparser, useHighways, freeMode, null, Math.max(6, zoom - 2), true, normOpts);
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

      // 手書きルートを無断反転せず、常に確定済み手書き線の向きのまま接続する
      const shouldReverse = false;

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

  // --- 手書き区間の先頭方位・末尾方位を算出（前後自動ルートとの同一車線接続用） ---
  function computePolylineEndBearings(latlngs, lookDistM = 110) {
    if (!Array.isArray(latlngs) || latlngs.length < 2) {
      return { startBearing: null, endBearing: null };
    }
    let accStart = 0;
    let startTargetIdx = latlngs.length - 1;
    for (let i = 1; i < latlngs.length; i++) {
      accStart += haversineMeters(latlngs[i - 1][0], latlngs[i - 1][1], latlngs[i][0], latlngs[i][1]);
      if (accStart >= lookDistM) {
        startTargetIdx = i;
        break;
      }
    }
    const startBearing =
      haversineMeters(latlngs[0][0], latlngs[0][1], latlngs[startTargetIdx][0], latlngs[startTargetIdx][1]) >= 2
        ? bearingDeg(latlngs[0][0], latlngs[0][1], latlngs[startTargetIdx][0], latlngs[startTargetIdx][1])
        : null;

    const lastIdx = latlngs.length - 1;
    let accEnd = 0;
    let endOriginIdx = 0;
    for (let i = lastIdx - 1; i >= 0; i--) {
      accEnd += haversineMeters(latlngs[i][0], latlngs[i][1], latlngs[i + 1][0], latlngs[i + 1][1]);
      if (accEnd >= lookDistM) {
        endOriginIdx = i;
        break;
      }
    }
    const endBearing =
      haversineMeters(latlngs[endOriginIdx][0], latlngs[endOriginIdx][1], latlngs[lastIdx][0], latlngs[lastIdx][1]) >= 2
        ? bearingDeg(latlngs[endOriginIdx][0], latlngs[endOriginIdx][1], latlngs[lastIdx][0], latlngs[lastIdx][1])
        : null;

    return { startBearing, endBearing };
  }

  // --- メインルート計算（進行順挿入＋手書きモード別IC進入/退出連動＋複数区間並列計算） ---
  async function computeMainRoute(state) {
    const useHighways = Boolean(state.options && state.options.useHighways === true);
    const sequence = buildOrderedRouteSequence(state);

    const legSpecs = [];
    let cursorPt = sequence[0].latlng;
    let prevHandLastMode = null;
    let prevHandEndBearing = null;

    for (let i = 1; i < sequence.length; i++) {
      const target = sequence[i];
      const targetPt = target.type === 'hand' ? target.latlngs[0] : target.latlng;
      const straightM = haversineMeters(cursorPt[0], cursorPt[1], targetPt[0], targetPt[1]);

      const handBearings = target.type === 'hand'
        ? computePolylineEndBearings(target.latlngs, 110)
        : { startBearing: null, endBearing: null };

      const fromIsHwy = prevHandLastMode === 'major_hwy';
      const toIsHwy = target.type === 'hand' && target.firstMode === 'major_hwy';
      const icBridgeTollHint = fromIsHwy || toIsHwy;

      legSpecs.push({
        fromPt: cursorPt,
        toPt: targetPt,
        needsRouting: straightM > 25,
        icBridgeTollHint,
        fromHeading: prevHandEndBearing,
        toHeading: handBearings.startBearing,
        handTarget: target.type === 'hand' ? target : null
      });

      if (target.type === 'hand') {
        cursorPt = target.latlngs[target.latlngs.length - 1];
        prevHandLastMode = target.lastMode;
        prevHandEndBearing = handBearings.endBearing;
      } else {
        cursorPt = target.latlng;
        prevHandLastMode = null;
        prevHandEndBearing = null;
      }
    }

    const legResults = await Promise.all(
      legSpecs.map(spec =>
        spec.needsRouting
          ? computeSingleLeg(spec.fromPt, spec.toPt, useHighways, false, {
              icBridgeTollHint: spec.icBridgeTollHint,
              fromHeading: spec.fromHeading,
              toHeading: spec.toHeading
            })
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
              ? '手書き高速限定区間'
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

  async function computeSingleLeg(fromPt, toPt, useHighways, freeMode, legOpts = {}) {
    try {
      return await routeViaValhalla([fromPt, toPt], useHighways, freeMode, null, 8, false, legOpts);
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
    return await computeSingleLeg(fromPt, targetPt, useHighways, true);
  }

  // --- 道路ランク重み付け＋上下線分離（一方通行）進行方向判定によるアンカー吸着 ---
  function computeWeightedSnapCost(distM, hw, mode) {
    if (mode === 'major_no_hwy') {
      // 国道バイパス・無料自専道を優先しつつ県道もなぞれば拾えるバランス（有料 toll=yes と motorway_link は呼び出し側で除外）
      switch (hw) {
        case 'motorway':       return distM * 0.55;
        case 'trunk':          return distM * 0.55;
        case 'trunk_link':     return distM * 0.72 + 25;
        case 'primary':        return distM * 0.72 + 10;
        case 'primary_link':   return distM * 0.85 + 35;
        case 'secondary':      return distM * 1.35 + 110;
        case 'secondary_link': return distM * 1.50 + 130;
        case 'tertiary':       return distM * 2.10 + 240;
        case 'tertiary_link':  return distM * 2.30 + 260;
        default:               return Infinity;
      }
    }
    if (mode === 'major_hwy') {
      // 高速限定：高速道路本線（motorway）のみ吸着対象
      return hw === 'motorway' ? distM * 0.32 : Infinity;
    }
    // unlock（解禁モード）：細街路含め軌跡近傍へ素直に吸着
    if (hw === 'service') return distM * 1.15 + 35;
    return distM;
  }

  async function snapAnchorsWithRoadWeights(
    anchors,
    rawMode,
    zoom = 12,
    { timeoutMs = OVERPASS_SNAP_TIMEOUT_MS, maxAttempts = OVERPASS_SNAP_MAX_ATTEMPTS } = {}
  ) {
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
        ? `motorway|${MAJOR_HIGHWAYS_NO_HWY}`
        : mode === 'major_hwy'
          ? 'motorway'
          : FREE_HIGHWAYS_WITH_HWY;

    const queryTimeoutSec = Math.max(2, Math.ceil(timeoutMs / 1000));
    const aroundQueries = anchors
      .map(a => `way(around:${searchRadiusM},${a.lat.toFixed(5)},${a.lng.toFixed(5)})["highway"~"^(${snapRegex})$"]["access"!~"^(private|no)$"];`)
      .join('\n');
    const query = `[out:json][timeout:${queryTimeoutSec}];(\n${aroundQueries}\n);out tags geom;`;

    let ways = [];
    try {
      const data = await fetchOverpass(query, timeoutMs, maxAttempts);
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
          snapped: false,
          isFiller: Boolean(a.isFiller)
        })),
        matchedRoadCount: -1
      };
    }

    if (ways.length === 0) {
      return { snappedAnchors: [], matchedRoadCount: 0 };
    }

    const snapped = [];
    let snappedCount = 0;
    const maxOnewayAngle = mode === 'major_hwy' ? 78 : MAX_ONEWAY_SNAP_ANGLE_DEG;

    for (const anchor of anchors) {
      let bestScore = Infinity;
      let bestMatch = null;

      for (const w of ways) {
        const tags = w.tags || {};
        const hw = tags.highway;
        if (mode === 'major_no_hwy' && (hw === 'motorway_link' || tags.toll === 'yes')) continue;
        if (mode === 'major_hwy' && hw !== 'motorway') continue;

        const oneway = tags.oneway;
        const isRoundabout = tags.junction === 'roundabout';
        const isImplicitOneway = (hw === 'motorway' || hw === 'motorway_link') && oneway !== 'no' && oneway !== '-1';
        const forwardOnly = oneway === 'yes' || oneway === '1' || oneway === 'true' || isRoundabout || isImplicitOneway;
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
            if (angDiff > maxOnewayAngle) continue; // 逆走車線・交差ランプを厳格除外
          } else if (reverseOnly) {
            travelBearing = segBearingRev;
            angDiff = Math.abs(angleDiffDeg(anchor.bearing, travelBearing));
            if (angDiff > maxOnewayAngle) continue;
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
              snapped: true,
              isFiller: Boolean(anchor.isFiller)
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
          snapped: false,
          isFiller: Boolean(anchor.isFiller)
        });
      }
    }

    // 高速限定（major_hwy）：始点または終点が motorway に吸着できなければ下道へ逃がさず失敗扱い
    if (mode === 'major_hwy') {
      if (
        snapped.length < 2 ||
        !snapped[0].snapped ||
        !snapped[snapped.length - 1].snapped ||
        snapped[0].highway !== 'motorway' ||
        snapped[snapped.length - 1].highway !== 'motorway'
      ) {
        return { snappedAnchors: [], matchedRoadCount: 0 };
      }
      const motorwayOnly = snapped.filter(pt => pt.snapped && pt.highway === 'motorway');
      return { snappedAnchors: motorwayOnly, matchedRoadCount: motorwayOnly.length };
    }

    // 補強点（isFiller）のジグザグ防止ガード：始点・終点が高ランク幹線なら低ランク／未吸着へ落ちた補強点を除外
    if (mode === 'major_no_hwy' && snapped.length >= 3) {
      const HIGH_RANK = new Set(['motorway', 'trunk', 'primary']);
      const first = snapped[0];
      const last = snapped[snapped.length - 1];
      if (first.snapped && last.snapped && HIGH_RANK.has(first.highway) && HIGH_RANK.has(last.highway)) {
        const filtered = snapped.filter((pt, idx) => {
          if (idx === 0 || idx === snapped.length - 1 || !pt.isFiller) return true;
          return pt.snapped && HIGH_RANK.has(pt.highway);
        });
        if (filtered.length >= 2) {
          return { snappedAnchors: filtered, matchedRoadCount: snappedCount };
        }
      }
    }

    return { snappedAnchors: snapped, matchedRoadCount: snappedCount };
  }

  // --- 吸着済みアンカー点同士をモード別設定の Valhalla で滑らかに接続（段階的400リトライ・探索半径制御対応） ---
  async function routeHandAnchorsViaValhalla(snappedAnchors, mode, baseUseHighways = false, retryStage = 0, extraOpts = {}) {
    const stage = typeof retryStage === 'number' ? retryStage : (retryStage ? 0 : 1);
    const normExtra = extraOpts || {};
    const baseSnapRadiusM = typeof normExtra.snapRadiusM === 'number' && normExtra.snapRadiusM > 0
      ? Math.round(normExtra.snapRadiusM)
      : null;
    const fallbackSnapRadiusM = typeof normExtra.fallbackSnapRadiusM === 'number' && normExtra.fallbackSnapRadiusM > 0
      ? Math.round(normExtra.fallbackSnapRadiusM)
      : (baseSnapRadiusM !== null ? Math.max(baseSnapRadiusM, 22) : null);
    const activeSnapRadiusM = stage === 0 ? baseSnapRadiusM : fallbackSnapRadiusM;

    const lockHeadingOnRetry = Boolean(normExtra.lockHeadingOnRetry);
    const isHwyOnly = mode === 'major_hwy';
    const maxRetryStage = (isHwyOnly || lockHeadingOnRetry) ? 1 : 2;
    const useSearchFilter = isHwyOnly ? true : stage === 0;
    const useHeading = (isHwyOnly || lockHeadingOnRetry) ? true : stage < 2;

    const locations = snappedAnchors.map((a, idx) => {
      const loc = {
        lat: a.lat,
        lon: a.lng,
        type: idx === 0 || idx === snappedAnchors.length - 1 ? 'break' : 'through'
      };
      const perAnchorRadius = (typeof a.snapRadiusM === 'number' && a.snapRadiusM > 0)
        ? Math.round(stage === 0 ? a.snapRadiusM : Math.max(a.snapRadiusM, 22))
        : activeSnapRadiusM;
      if (perAnchorRadius !== null) {
        loc.radius = perAnchorRadius;
      }
      if (useHeading && typeof a.heading === 'number' && Number.isFinite(a.heading)) {
        loc.heading = Math.round(((a.heading % 360) + 360) % 360);
        if (stage === 1) {
          // 反対車線（180°逆向き）への誤吸着を防ぐため、ロック時は90°未満を維持
          loc.heading_tolerance = (isHwyOnly || lockHeadingOnRetry) ? 78 : 90;
        } else {
          loc.heading_tolerance = a.isFiller ? 80 : (isHwyOnly ? 60 : 65);
        }
      }
      if (useSearchFilter) {
        if (mode === 'major_no_hwy') {
          loc.search_filter = { min_road_class: 'tertiary' };
        } else if (isHwyOnly) {
          loc.search_filter = { max_road_class: 'motorway', min_road_class: 'motorway' };
        }
      }
      return loc;
    });

    let autoOpts;
    if (mode === 'major_hwy') {
      autoOpts = {
        use_highways: 1.0,
        use_tolls: 1.0,
        toll_booth_penalty: 0,
        toll_booth_cost: 0,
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
        use_highways: 0.80,
        use_tolls: 0.0,
        toll_booth_penalty: 3000,
        toll_booth_cost: 600,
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
        use_highways: 0.50,
        use_tolls: baseUseHighways ? 0.50 : 0.0,
        toll_booth_penalty: baseUseHighways ? 0 : 1500,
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
        if (res.status === 400 && stage < maxRetryStage) {
          return await routeHandAnchorsViaValhalla(snappedAnchors, mode, baseUseHighways, stage + 1, normExtra);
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
      const snapRes = await snapAnchorsWithRoadWeights(anchors, mode, Math.max(13, zoom), {
        timeoutMs: OVERPASS_SNAP_TIMEOUT_MS,
        maxAttempts: OVERPASS_SNAP_MAX_ATTEMPTS
      });
      if (snapRes && Array.isArray(snapRes.snappedAnchors) && snapRes.snappedAnchors.length >= 2) {
        snappedAnchors = snapRes.snappedAnchors;
      }
    } catch (e) {}

    try {
      const valRes = await routeHandAnchorsViaValhalla(snappedAnchors, mode, baseUseHighways, 0);
      if (valRes && Array.isArray(valRes.latlngs) && valRes.latlngs.length >= 2) {
        return valRes.latlngs;
      }
    } catch (eVal) {
      console.warn('[Routing] reconnectSplitSegment Valhalla failed:', eVal.message);
    }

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

  // --- 解禁モード専用：Valhalla マップマッチング (/trace_route) ---
  function prepareUnlockTraceShape(rawLatLngs) {
    if (!Array.isArray(rawLatLngs)) return [];
    const valid = [];
    for (const p of rawLatLngs) {
      if (!Array.isArray(p) || p.length < 2) continue;
      const lat = Number(p[0]);
      const lon = Number(p[1]);
      if (!Number.isFinite(lat) || !Number.isFinite(lon)) continue;
      if (lat < -90 || lat > 90 || lon < -180 || lon > 180) continue;
      const pt = [Number(lat.toFixed(6)), Number(lon.toFixed(6))];
      if (valid.length === 0 || haversineMeters(valid[valid.length - 1][0], valid[valid.length - 1][1], pt[0], pt[1]) >= 8) {
        valid.push(pt);
      }
    }
    if (rawLatLngs.length >= 2 && valid.length === 1) {
      const last = rawLatLngs[rawLatLngs.length - 1];
      if (Array.isArray(last) && Number.isFinite(Number(last[0])) && Number.isFinite(Number(last[1]))) {
        valid.push([Number(Number(last[0]).toFixed(6)), Number(Number(last[1]).toFixed(6))]);
      }
    }
    if (valid.length < 2) return [];

    const totalLenM = polylineLengthMeters(valid);
    if (totalLenM < 30) return [];

    const spacingM = Math.max(
      TRACE_ROUTE_MIN_SPACING_M,
      Math.min(TRACE_ROUTE_MAX_SPACING_M, totalLenM / Math.max(1, TRACE_ROUTE_MAX_POINTS - 2))
    );
    const dp = douglasPeucker(valid, Math.max(6, spacingM * 0.18));

    const spaced = [dp[0]];
    for (let i = 1; i < dp.length - 1; i++) {
      const prev = spaced[spaced.length - 1];
      if (haversineMeters(prev[0], prev[1], dp[i][0], dp[i][1]) >= spacingM) {
        spaced.push(dp[i]);
      }
    }
    const last = dp[dp.length - 1];
    const lastPrev = spaced[spaced.length - 1];
    if (haversineMeters(lastPrev[0], lastPrev[1], last[0], last[1]) < 15 && spaced.length > 1) {
      spaced[spaced.length - 1] = last;
    } else {
      spaced.push(last);
    }

    let finalPts = spaced;
    if (spaced.length > TRACE_ROUTE_MAX_POINTS) {
      finalPts = [spaced[0]];
      const innerSlots = TRACE_ROUTE_MAX_POINTS - 2;
      const step = (spaced.length - 2) / (innerSlots + 1);
      for (let k = 1; k <= innerSlots; k++) {
        const idx = Math.min(spaced.length - 2, Math.max(1, Math.round(k * step)));
        finalPts.push(spaced[idx]);
      }
      finalPts.push(spaced[spaced.length - 1]);
    }

    return finalPts.map(pt => ({ lat: pt[0], lon: pt[1] }));
  }

  async function matchUnlockStrokeViaTraceRoute(rawLatLngs) {
    const shape = prepareUnlockTraceShape(rawLatLngs);
    if (shape.length < 2) return null;

    const body = {
      shape,
      costing: 'auto',
      shape_match: 'map_snap',
      trace_options: { ...TRACE_ROUTE_OPTIONS },
      directions_options: { units: 'kilometers', language: 'ja-JP' }
    };

    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), TRACE_ROUTE_TIMEOUT_MS);
    try {
      const res = await fetch(TRACE_ROUTE_URL, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(body),
        signal: controller.signal
      });
      clearTimeout(timer);

      if (!res.ok) {
        const errText = await res.text().catch(() => '');
        throw new Error(`Valhalla trace_route HTTP ${res.status}: ${errText}`);
      }

      const data = await res.json();
      if (!data.trip || !Array.isArray(data.trip.legs) || data.trip.legs.length === 0) {
        throw new Error('Valhalla trace_route empty trip');
      }

      let allLatLngs = [];
      data.trip.legs.forEach(leg => {
        const coords = decodePolyline(leg.shape, 6);
        if (allLatLngs.length > 0 && coords.length > 0) {
          allLatLngs = allLatLngs.concat(coords.slice(1));
        } else {
          allLatLngs = allLatLngs.concat(coords);
        }
      });

      return allLatLngs.length >= 2 ? allLatLngs : null;
    } catch (err) {
      clearTimeout(timer);
      throw err;
    }
  }

  function buildCumulativeDistArray(latlngs) {
    const cum = [0];
    for (let i = 1; i < latlngs.length; i++) {
      cum.push(cum[i - 1] + haversineMeters(latlngs[i - 1][0], latlngs[i - 1][1], latlngs[i][0], latlngs[i][1]));
    }
    return cum;
  }

  function interpolateAlongPolyline(latlngs, cum, targetDistM) {
    const total = cum[cum.length - 1] || 0;
    if (total <= 0 || latlngs.length === 1) return latlngs[0];
    const d = Math.max(0, Math.min(total, targetDistM));
    let idx = 0;
    while (idx < cum.length - 2 && cum[idx + 1] < d) {
      idx++;
    }
    const d0 = cum[idx];
    const d1 = cum[idx + 1] || d0 + 1;
    const t = Math.max(0, Math.min(1, (d - d0) / Math.max(1e-4, d1 - d0)));
    const a = latlngs[idx];
    const b = latlngs[idx + 1] || a;
    return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
  }

  // アンカー並び順（始点→終点）に沿った一方向の統一目標方位を算出（旧アンカーのチグハグな逆車線方位を排除）
  function computeUnifiedFlowBearings(orderedAnchors) {
    const n = Array.isArray(orderedAnchors) ? orderedAnchors.length : 0;
    if (n === 0) return [];
    if (n === 1) {
      const h = Number(orderedAnchors[0].heading);
      return [Number.isFinite(h) ? ((h % 360) + 360) % 360 : 0];
    }

    const first = orderedAnchors[0];
    const last = orderedAnchors[n - 1];
    const overallChord = haversineMeters(first.lat, first.lng, last.lat, last.lng) >= 2
      ? bearingDeg(first.lat, first.lng, last.lat, last.lng)
      : (Number.isFinite(Number(first.heading)) ? ((Number(first.heading) % 360) + 360) % 360 : 0);

    if (n === 2) {
      return [overallChord, overallChord];
    }

    return orderedAnchors.map((curr, idx) => {
      if (idx === 0) {
        const next = orderedAnchors[1];
        return haversineMeters(curr.lat, curr.lng, next.lat, next.lng) >= 2
          ? bearingDeg(curr.lat, curr.lng, next.lat, next.lng)
          : overallChord;
      }
      if (idx === n - 1) {
        const prev = orderedAnchors[n - 2];
        return haversineMeters(prev.lat, prev.lng, curr.lat, curr.lng) >= 2
          ? bearingDeg(prev.lat, prev.lng, curr.lat, curr.lng)
          : overallChord;
      }
      const prev = orderedAnchors[idx - 1];
      const next = orderedAnchors[idx + 1];
      return haversineMeters(prev.lat, prev.lng, next.lat, next.lng) >= 2
        ? bearingDeg(prev.lat, prev.lng, next.lat, next.lng)
        : overallChord;
    });
  }

  // セグメント内の全アンカーを対象に、実ルート上の進行方位一致（90°以内）および距離膨張（Uターン遠回り）を検証
  function evaluateAnchorsAgainstRoute(latlngs, candidateAnchors) {
    let anchorChainDistM = 0;
    if (Array.isArray(candidateAnchors)) {
      for (let i = 1; i < candidateAnchors.length; i++) {
        anchorChainDistM += haversineMeters(
          candidateAnchors[i - 1].lat, candidateAnchors[i - 1].lng,
          candidateAnchors[i].lat, candidateAnchors[i].lng
        );
      }
    }
    const softDetourMaxM = Math.max(anchorChainDistM * 1.35 + 350, 450);

    if (!Array.isArray(latlngs) || latlngs.length < 2 || !Array.isArray(candidateAnchors) || candidateAnchors.length < 2) {
      return {
        allHeadingsMatch: false,
        withinDetourLimit: false,
        isHardLoop: true,
        failedAnchorIndices: (candidateAnchors || []).map((_, i) => i),
        routeLenM: Infinity,
        anchorChainDistM
      };
    }

    const cum = buildCumulativeDistArray(latlngs);
    const totalLenM = cum[cum.length - 1] || 0;
    if (totalLenM < 5) {
      return {
        allHeadingsMatch: false,
        withinDetourLimit: false,
        isHardLoop: false,
        failedAnchorIndices: candidateAnchors.map((_, i) => i),
        routeLenM: totalLenM,
        anchorChainDistM
      };
    }

    const failedIndices = [];
    for (let idx = 0; idx < candidateAnchors.length; idx++) {
      const a = candidateAnchors[idx];
      const targetH = Number.isFinite(Number(a.heading)) ? Number(a.heading) : 0;
      const sampleBearings = [];

      if (idx === 0) {
        const p0 = interpolateAlongPolyline(latlngs, cum, 0);
        const pNear = interpolateAlongPolyline(latlngs, cum, Math.min(totalLenM, Math.max(20, Math.min(110, totalLenM * 0.4))));
        if (haversineMeters(p0[0], p0[1], pNear[0], pNear[1]) >= 2) {
          sampleBearings.push(bearingDeg(p0[0], p0[1], pNear[0], pNear[1]));
        }
        if (totalLenM >= 200) {
          const p80 = interpolateAlongPolyline(latlngs, cum, 80);
          const p150 = interpolateAlongPolyline(latlngs, cum, Math.min(totalLenM, 150));
          if (haversineMeters(p80[0], p80[1], p150[0], p150[1]) >= 2) {
            sampleBearings.push(bearingDeg(p80[0], p80[1], p150[0], p150[1]));
          }
        }
      } else if (idx === candidateAnchors.length - 1) {
        const pEnd = interpolateAlongPolyline(latlngs, cum, totalLenM);
        const pBefore = interpolateAlongPolyline(latlngs, cum, Math.max(0, totalLenM - Math.max(20, Math.min(110, totalLenM * 0.4))));
        if (haversineMeters(pBefore[0], pBefore[1], pEnd[0], pEnd[1]) >= 2) {
          sampleBearings.push(bearingDeg(pBefore[0], pBefore[1], pEnd[0], pEnd[1]));
        }
        if (totalLenM >= 200) {
          const p150 = interpolateAlongPolyline(latlngs, cum, Math.max(0, totalLenM - 150));
          const p80 = interpolateAlongPolyline(latlngs, cum, Math.max(0, totalLenM - 80));
          if (haversineMeters(p150[0], p150[1], p80[0], p80[1]) >= 2) {
            sampleBearings.push(bearingDeg(p150[0], p150[1], p80[0], p80[1]));
          }
        }
      } else {
        let bestD = Infinity;
        let bestSegBearing = null;
        for (let k = 0; k < latlngs.length - 1; k++) {
          const pA = latlngs[k];
          const pB = latlngs[k + 1];
          if (haversineMeters(pA[0], pA[1], pB[0], pB[1]) < 1) continue;
          const seg = pointToSegmentMeters(a.lat, a.lng, pA[0], pA[1], pB[0], pB[1]);
          if (seg.dist < bestD) {
            bestD = seg.dist;
            bestSegBearing = bearingDeg(pA[0], pA[1], pB[0], pB[1]);
          }
        }
        if (bestSegBearing !== null) sampleBearings.push(bestSegBearing);
      }

      const hasMismatch = sampleBearings.length === 0 || sampleBearings.some(
        actualH => Math.abs(angleDiffDeg(targetH, actualH)) > 90
      );
      if (hasMismatch) {
        failedIndices.push(idx);
      }
    }

    const withinDetourLimit = totalLenM <= softDetourMaxM;
    const isHardLoop = totalLenM > anchorChainDistM * 1.35 && totalLenM >= anchorChainDistM + 1200;

    return {
      allHeadingsMatch: failedIndices.length === 0,
      withinDetourLimit,
      isHardLoop,
      failedAnchorIndices: failedIndices,
      routeLenM: totalLenM,
      anchorChainDistM
    };
  }

  function alignAnchorsToAdoptedRoute(anchors, latlngs) {
    const cum = buildCumulativeDistArray(latlngs);
    const totalLenM = cum[cum.length - 1] || 0;

    return anchors.map((a, idx) => {
      if (idx === 0) {
        const p0 = latlngs[0];
        const pNext = interpolateAlongPolyline(latlngs, cum, Math.min(totalLenM, Math.max(20, Math.min(100, totalLenM * 0.35))));
        const h = haversineMeters(p0[0], p0[1], pNext[0], pNext[1]) >= 1
          ? bearingDeg(p0[0], p0[1], pNext[0], pNext[1])
          : a.heading;
        return {
          lat: Number(p0[0].toFixed(6)),
          lng: Number(p0[1].toFixed(6)),
          heading: Number(h.toFixed(2)),
          highway: a.highway || '',
          snapped: true,
          isFiller: Boolean(a.isFiller),
          pendingReverse: false,
          pendingResnap: false
        };
      }
      if (idx === anchors.length - 1) {
        const pEnd = latlngs[latlngs.length - 1];
        const pPrev = interpolateAlongPolyline(latlngs, cum, Math.max(0, totalLenM - Math.max(20, Math.min(100, totalLenM * 0.35))));
        const h = haversineMeters(pPrev[0], pPrev[1], pEnd[0], pEnd[1]) >= 1
          ? bearingDeg(pPrev[0], pPrev[1], pEnd[0], pEnd[1])
          : a.heading;
        return {
          lat: Number(pEnd[0].toFixed(6)),
          lng: Number(pEnd[1].toFixed(6)),
          heading: Number(h.toFixed(2)),
          highway: a.highway || '',
          snapped: true,
          isFiller: Boolean(a.isFiller),
          pendingReverse: false,
          pendingResnap: false
        };
      }

      let bestD = Infinity;
      let projLat = a.lat;
      let projLng = a.lng;
      let projHeading = a.heading;
      for (let k = 0; k < latlngs.length - 1; k++) {
        const pA = latlngs[k];
        const pB = latlngs[k + 1];
        if (haversineMeters(pA[0], pA[1], pB[0], pB[1]) < 0.5) continue;
        const seg = pointToSegmentMeters(a.lat, a.lng, pA[0], pA[1], pB[0], pB[1]);
        if (seg.dist < bestD) {
          bestD = seg.dist;
          projLat = seg.projLat;
          projLng = seg.projLng;
          projHeading = bearingDeg(pA[0], pA[1], pB[0], pB[1]);
        }
      }
      return {
        lat: Number(projLat.toFixed(6)),
        lng: Number(projLng.toFixed(6)),
        heading: Number(projHeading.toFixed(2)),
        highway: a.highway || '',
        snapped: true,
        isFiller: Boolean(a.isFiller),
        pendingReverse: false,
        pendingResnap: false
      };
    });
  }

  // --- セグメント単位の一方向統一・本線車線再スナップ＆Uターン根絶再ルート計算 ---
  async function resnapAndRerouteHandAnchors(anchors, rawMode, baseUseHighways = false, zoom = 13, opts = {}) {
    const mode = normalizeHandMode(rawMode);
    if (mode !== 'major_hwy' && mode !== 'major_no_hwy') {
      return { ok: false, reason: '車線再吸着・向き反転は高速限定および主要道路（有料回避）モードのみ対応しています。' };
    }
    if (!Array.isArray(anchors) || anchors.length < 2) {
      return { ok: false, reason: '再計算に必要なアンカー点が不足しています。' };
    }

    const normOpts = opts || {};
    const reverseDirection = typeof normOpts.reverseDirection === 'boolean'
      ? normOpts.reverseDirection
      : (anchors.filter(a => a && a.pendingReverse === true).length > anchors.length / 2);

    // reverseDirection === true の場合は終点→始点へ並び順を反転し、チグハグな旧headingを捨てて一方向の目標方位へ統一
    const baseOrdered = (reverseDirection ? [...anchors].reverse() : [...anchors]).map(a => ({
      lat: Number(Number(a.lat).toFixed(6)),
      lng: Number(Number(a.lng).toFixed(6)),
      heading: Number.isFinite(Number(a.heading)) ? Number(a.heading) : 0,
      highway: a.highway || '',
      snapped: Boolean(a.snapped),
      isFiller: Boolean(a.isFiller)
    }));
    const unifiedBearings = computeUnifiedFlowBearings(baseOrdered);

    const searchRadiusM = 280;
    const snapRegex = mode === 'major_hwy' ? 'motorway' : `motorway|${MAJOR_HIGHWAYS_NO_HWY}`;
    const maxOnewayAngle = mode === 'major_hwy' ? 78 : MAX_ONEWAY_SNAP_ANGLE_DEG;

    let ways = [];
    const aroundQueries = baseOrdered
      .map(a => `way(around:${searchRadiusM},${a.lat.toFixed(5)},${a.lng.toFixed(5)})["highway"~"^(${snapRegex})$"]["access"!~"^(private|no)$"];`)
      .join('\n');
    const query = `[out:json][timeout:6];(\n${aroundQueries}\n);out tags geom;`;
    try {
      const data = await fetchOverpass(query, OVERPASS_SNAP_TIMEOUT_MS, OVERPASS_SNAP_MAX_ATTEMPTS);
      ways = (data.elements || []).filter(el => {
        if (el.type !== 'way' || !Array.isArray(el.geometry) || el.geometry.length < 2) return false;
        return !isNarrowOrRestrictedRoad(el.tags, { allowTightFreeMode: false });
      });
    } catch (err) {
      console.warn('[Routing] resnapAndRerouteHandAnchors Overpass failed, proceeding to Valhalla strict snap & offset retries:', err.message);
      ways = [];
    }

    const updatedAnchors = baseOrdered.map((rawA, idx) => {
      const aLat = rawA.lat;
      const aLng = rawA.lng;
      const targetHeading = unifiedBearings[idx];
      let bestScore = Infinity;
      let bestMatch = null;

      for (const w of ways) {
        const tags = w.tags || {};
        const hw = tags.highway;
        if (mode === 'major_no_hwy' && (hw === 'motorway_link' || tags.toll === 'yes')) continue;
        if (mode === 'major_hwy' && hw !== 'motorway') continue;

        const oneway = tags.oneway;
        const isRoundabout = tags.junction === 'roundabout';
        const isImplicitOneway = (hw === 'motorway' || hw === 'motorway_link') && oneway !== 'no' && oneway !== '-1';
        const forwardOnly = oneway === 'yes' || oneway === '1' || oneway === 'true' || isRoundabout || isImplicitOneway;
        const reverseOnly = oneway === '-1';

        for (let i = 0; i < w.geometry.length - 1; i++) {
          const gA = w.geometry[i];
          const gB = w.geometry[i + 1];
          const seg = pointToSegmentMeters(aLat, aLng, gA.lat, gA.lon, gB.lat, gB.lon);
          if (seg.dist > searchRadiusM) continue;

          const rankCost = computeWeightedSnapCost(seg.dist, hw, mode);
          if (!Number.isFinite(rankCost)) continue;

          const segBearingFwd = bearingDeg(gA.lat, gA.lon, gB.lat, gB.lon);
          const segBearingRev = (segBearingFwd + 180) % 360;

          let travelBearing = segBearingFwd;
          let angDiff = 0;

          if (forwardOnly) {
            travelBearing = segBearingFwd;
            angDiff = Math.abs(angleDiffDeg(targetHeading, travelBearing));
            if (angDiff > maxOnewayAngle) continue;
          } else if (reverseOnly) {
            travelBearing = segBearingRev;
            angDiff = Math.abs(angleDiffDeg(targetHeading, travelBearing));
            if (angDiff > maxOnewayAngle) continue;
          } else {
            const dFwd = Math.abs(angleDiffDeg(targetHeading, segBearingFwd));
            const dRev = Math.abs(angleDiffDeg(targetHeading, segBearingRev));
            if (dFwd <= dRev) {
              travelBearing = segBearingFwd;
              angDiff = dFwd;
            } else {
              travelBearing = segBearingRev;
              angDiff = dRev;
            }
            if (angDiff > maxOnewayAngle) continue;
          }

          const dirPenalty = angDiff <= 25 ? angDiff * 1.2 : 30 + (angDiff - 25) * 4.2;
          const totalScore = seg.dist + rankCost * 0.5 + dirPenalty;

          if (totalScore < bestScore) {
            bestScore = totalScore;
            bestMatch = {
              originLat: aLat,
              originLng: aLng,
              lat: Number(seg.projLat.toFixed(6)),
              lng: Number(seg.projLng.toFixed(6)),
              heading: travelBearing,
              highway: hw,
              snapped: true,
              isFiller: rawA.isFiller,
              pendingReverse: false,
              pendingResnap: false
            };
          }
        }
      }

      if (bestMatch) {
        return bestMatch;
      }

      return {
        originLat: aLat,
        originLng: aLng,
        lat: aLat,
        lng: aLng,
        heading: targetHeading,
        highway: rawA.highway || '',
        snapped: false,
        isFiller: rawA.isFiller,
        pendingReverse: false,
        pendingResnap: false
      };
    });

    // 高速の上下線跨ぎを防ぐため snapRadiusM: 14 を基本とし、HTTP 400 時のみ 22 へ段階緩和
    const valhallaOpts = {
      snapRadiusM: 14,
      fallbackSnapRadiusM: 22,
      lockHeadingOnRetry: true
    };

    const softCandidates = [];
    let eval0 = null;

    try {
      const firstRes = await routeHandAnchorsViaValhalla(updatedAnchors, mode, baseUseHighways, 0, valhallaOpts);
      if (firstRes && Array.isArray(firstRes.latlngs) && firstRes.latlngs.length >= 2) {
        eval0 = evaluateAnchorsAgainstRoute(firstRes.latlngs, updatedAnchors);
        if (eval0.allHeadingsMatch && eval0.withinDetourLimit) {
          const aligned = alignAnchorsToAdoptedRoute(updatedAnchors, firstRes.latlngs);
          return { ok: true, latlngs: firstRes.latlngs, anchors: aligned };
        }
        if (eval0.allHeadingsMatch && !eval0.isHardLoop) {
          softCandidates.push({
            latlngs: firstRes.latlngs,
            anchors: updatedAnchors,
            routeLenM: eval0.routeLenM
          });
        }
      }
    } catch (err0) {
      console.warn('[Routing] resnapAndRerouteHandAnchors attempt 0 failed, entering offset retries:', err0.message);
    }

    // 段階的オフセット候補：左16m -> 左28m -> 左42m -> 右18m
    const offsetSpecs = [
      { side: -90, distM: 16 },
      { side: -90, distM: 28 },
      { side: -90, distM: 42 },
      { side: 90,  distM: 18 }
    ];

    const n = updatedAnchors.length;
    const allSubset = updatedAnchors.map((_, i) => i);
    const endSubset = [n - 1];
    const startSubset = [0];

    const addUniqueSubset = (list, seen, arr) => {
      if (!arr || arr.length === 0) return;
      const key = [...arr].sort((x, y) => x - y).join(',');
      if (!seen.has(key)) {
        seen.add(key);
        list.push(arr);
      }
    };

    const trialPlans = [];
    const hasPartialPinpoint = Boolean(
      eval0 && eval0.failedAnchorIndices.length > 0 && eval0.failedAnchorIndices.length < n
    );

    if (hasPartialPinpoint) {
      // 片側（特定アンカー）の方位ズレが特定できている場合：まず該当点のみを各オフセット距離で優先探索
      const pinpointed = eval0.failedAnchorIndices;
      for (const spec of offsetSpecs) {
        trialPlans.push({ subset: pinpointed, spec });
      }
      const fallbackSubsets = [];
      const seen = new Set([[...pinpointed].sort((x, y) => x - y).join(',')]);
      addUniqueSubset(fallbackSubsets, seen, allSubset);
      addUniqueSubset(fallbackSubsets, seen, endSubset);
      addUniqueSubset(fallbackSubsets, seen, startSubset);
      for (const spec of offsetSpecs) {
        for (const subset of fallbackSubsets) {
          trialPlans.push({ subset, spec });
        }
      }
    } else {
      // 全員ズレ・HTTP 400・遠回りループ時は「全点」「終点側のみ」「始点側のみ」を距離段階ごとに探索
      const subsets = [];
      const seen = new Set();
      addUniqueSubset(subsets, seen, allSubset);
      addUniqueSubset(subsets, seen, endSubset);
      addUniqueSubset(subsets, seen, startSubset);
      for (const spec of offsetSpecs) {
        for (const subset of subsets) {
          trialPlans.push({ subset, spec });
        }
      }
    }

    for (const plan of trialPlans) {
      const targetSet = new Set(plan.subset);
      const trialAnchors = updatedAnchors.map((a, idx) => {
        if (!targetSet.has(idx)) {
          return { ...a };
        }
        const offsetBearing = (a.heading + plan.spec.side + 360) % 360;
        const [tLat, tLng] = offsetLatLngMeters(a.originLat, a.originLng, offsetBearing, plan.spec.distM);
        return {
          ...a,
          lat: tLat,
          lng: tLng
        };
      });

      try {
        const retryRes = await routeHandAnchorsViaValhalla(trialAnchors, mode, baseUseHighways, 0, valhallaOpts);
        if (retryRes && Array.isArray(retryRes.latlngs) && retryRes.latlngs.length >= 2) {
          const evalR = evaluateAnchorsAgainstRoute(retryRes.latlngs, trialAnchors);
          if (evalR.allHeadingsMatch && evalR.withinDetourLimit) {
            // 全アンカー方位一致かつ遠回りなし（1.35倍以内）が見つかった時点で即採用
            const aligned = alignAnchorsToAdoptedRoute(trialAnchors, retryRes.latlngs);
            return { ok: true, latlngs: retryRes.latlngs, anchors: aligned };
          }
          if (evalR.allHeadingsMatch && !evalR.isHardLoop) {
            softCandidates.push({
              latlngs: retryRes.latlngs,
              anchors: trialAnchors,
              routeLenM: evalR.routeLenM
            });
          }
        }
      } catch (retryErr) {
        console.warn(`[Routing] Offset retry (subset=${plan.subset.join(',')}, side=${plan.spec.side}, dist=${plan.spec.distM}m) failed:`, retryErr.message);
      }
    }

    // 遠回りループ（1.35倍超かつ+1200m以上＝isHardLoop）は既に除外済み。軽微なカーブ誤差内の候補のみ採用
    if (softCandidates.length > 0) {
      softCandidates.sort((x, y) => x.routeLenM - y.routeLenM);
      const best = softCandidates[0];
      const aligned = alignAnchorsToAdoptedRoute(best.anchors, best.latlngs);
      return {
        ok: true,
        latlngs: best.latlngs,
        anchors: aligned
      };
    }

    return {
      ok: false,
      reason: mode === 'major_hwy'
        ? '高速道路の本線車線へ正しく接続できませんでした（対向車線Uターン防止）。範囲修正で端を調整するか、少し拡大して描き直してください。'
        : '主要道路の進行方向車線へ再接続できませんでした。向きマークの設定や周辺道路をご確認ください。'
    };
  }

  // --- 手書きストロークの3モード重み付け吸着＆Valhalla滑らか整形 ---
  async function matchHandStroke(rawLatLngs, rawMode, useHighways = false, zoom = 12) {
    const mode = normalizeHandMode(rawMode);
    if (!rawLatLngs || rawLatLngs.length < 2) {
      return { ok: false, reason: '描画線が短すぎます。もう少し長く描いてください。' };
    }

    // 解禁モードのみ Valhalla /trace_route マップマッチングを優先使用（失敗時は既存方式へフォールバック）
    if (mode === 'unlock') {
      try {
        const traced = await matchUnlockStrokeViaTraceRoute(rawLatLngs);
        if (traced && traced.length >= 2) {
          return { ok: true, latlngs: traced, mode: 'unlock', anchors: [] };
        }
      } catch (traceErr) {
        console.warn('[Routing] Valhalla trace_route failed, falling back to anchor route:', traceErr.message);
      }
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

    // 2. 道路ランク重み付け＋上下線方向判定でアンカー点を目標道路へ吸着（6000ms・全4ミラー試行）
    const { snappedAnchors, matchedRoadCount } = await snapAnchorsWithRoadWeights(anchors, mode, zoom);
    if (matchedRoadCount === 0 || snappedAnchors.length < 2) {
      return {
        ok: false,
        reason: mode === 'major_hwy'
          ? 'なぞった周辺に高速道路が見つかりませんでした。高速道路に沿ってなぞってください。'
          : mode === 'major_no_hwy'
            ? 'なぞった周辺に国道・主要道路が見つかりませんでした。解禁モードをお試しください。'
            : 'なぞった周辺に通行可能な道路が見つかりませんでした。'
      };
    }

    const isDividedTarget = mode === 'major_hwy' || mode === 'major_no_hwy';
    const allOverpassSnapped = snappedAnchors.every(a => a.snapped);
    const initValhallaOpts = isDividedTarget
      ? {
          snapRadiusM: allOverpassSnapped ? 14 : 22,
          fallbackSnapRadiusM: allOverpassSnapped ? 22 : 35,
          lockHeadingOnRetry: mode === 'major_hwy'
        }
      : {};

    // 3. 吸着したアンカー点同士をモード設定に沿った Valhalla で滑らかな1本道に接続（2点アンカー含むUターン自動補正＋実ルート矢印整合）
    try {
      const valRes = await routeHandAnchorsViaValhalla(snappedAnchors, mode, useHighways, 0, initValhallaOpts);
      if (valRes && Array.isArray(valRes.latlngs) && valRes.latlngs.length >= 2) {
        let bestLatLngs = valRes.latlngs;
        let usedAnchors = snappedAnchors;

        if (isDividedTarget) {
          const rawLen = polylineLengthMeters(rawLatLngs);
          let evalCurr = evaluateAnchorsAgainstRoute(bestLatLngs, usedAnchors);
          let hasBloat = evalCurr.routeLenM > rawLen * 1.45 + 1000;

          // 3点以上で中間アンカーが対向車線等を拾って膨張した場合はまず始点・終点の2点再計算を試行
          if (usedAnchors.length >= 3 && (!evalCurr.allHeadingsMatch || hasBloat || evalCurr.isHardLoop)) {
            try {
              const twoPtAnchors = [snappedAnchors[0], snappedAnchors[snappedAnchors.length - 1]];
              const retryRes = await routeHandAnchorsViaValhalla(twoPtAnchors, mode, useHighways, 0, initValhallaOpts);
              if (retryRes && Array.isArray(retryRes.latlngs) && retryRes.latlngs.length >= 2) {
                const evalTwo = evaluateAnchorsAgainstRoute(retryRes.latlngs, twoPtAnchors);
                if (
                  (evalTwo.allHeadingsMatch && !evalCurr.allHeadingsMatch) ||
                  evalTwo.routeLenM < evalCurr.routeLenM * 0.85
                ) {
                  bestLatLngs = retryRes.latlngs;
                  usedAnchors = twoPtAnchors;
                  evalCurr = evalTwo;
                  hasBloat = evalCurr.routeLenM > rawLen * 1.45 + 1000;
                }
              }
            } catch (loopRetryErr) {
              console.warn('[Routing] Loop-guard 2-point retry failed:', loopRetryErr.message);
            }
          }

          // 2点アンカーを含め方位ズレや距離膨張（1.45倍+1000m超 / isHardLoop）が残る場合は自動で車線再スナップ＆オフセット補正を実行
          if (!evalCurr.allHeadingsMatch || hasBloat || evalCurr.isHardLoop) {
            const fixedRes = await resnapAndRerouteHandAnchors(usedAnchors, mode, useHighways, zoom, {
              reverseDirection: false
            });
            if (fixedRes && fixedRes.ok && Array.isArray(fixedRes.latlngs) && fixedRes.latlngs.length >= 2) {
              return {
                ok: true,
                latlngs: fixedRes.latlngs,
                mode,
                anchors: fixedRes.anchors
              };
            }
            if (!evalCurr.allHeadingsMatch || evalCurr.isHardLoop || hasBloat) {
              return {
                ok: false,
                reason: (fixedRes && fixedRes.reason) || '対向車線への誤吸着（Uターン）が発生したため確定できませんでした。地図を少し拡大してなぞり直してください。'
              };
            }
          }

          const alignedAnchors = alignAnchorsToAdoptedRoute(usedAnchors, bestLatLngs);
          return { ok: true, latlngs: bestLatLngs, mode, anchors: alignedAnchors };
        }

        return { ok: true, latlngs: bestLatLngs, mode, anchors: [] };
      }
    } catch (valErr) {
      console.warn('[Routing] Valhalla hand-anchor routing failed:', valErr.message);
      if (isDividedTarget) {
        const recovered = await resnapAndRerouteHandAnchors(snappedAnchors, mode, useHighways, zoom, {
          reverseDirection: false
        });
        if (recovered && recovered.ok && Array.isArray(recovered.latlngs) && recovered.latlngs.length >= 2) {
          return {
            ok: true,
            latlngs: recovered.latlngs,
            mode,
            anchors: recovered.anchors
          };
        }
      }
    }

    // 4. Valhalla一時障害時のフォールバック（OSRM：解禁モードのみ。高速限定・有料回避は下道/有料混入防止のため対象外）
    if (mode === 'unlock') {
      try {
        const osrmPts = snappedAnchors.map(a => [a.lat, a.lng]);
        const osrmRes = await routeViaOSRM(osrmPts, zoom, true);
        if (osrmRes && osrmRes.latlngs && osrmRes.latlngs.length >= 2) {
          return { ok: true, latlngs: osrmRes.latlngs, mode, anchors: [] };
        }
      } catch (oErr) {}
    }

    return {
      ok: false,
      reason: mode === 'major_hwy'
        ? 'なぞった周辺に高速道路が見つかりませんでした。高速道路に沿ってなぞってください。'
        : '道路へのルート吸着に失敗しました。通信状況をご確認のうえ再度なぞってください。'
    };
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

  // --- ルート沿いの踏切ノード（railway=level_crossing）を Overpass から軽量取得 ---
  async function fetchLevelCrossingsAlongRoute(latlngs) {
    if (!Array.isArray(latlngs) || latlngs.length < 2) return [];

    let minLat = Infinity;
    let maxLat = -Infinity;
    let minLng = Infinity;
    let maxLng = -Infinity;
    const cumDist = [0];

    for (let i = 0; i < latlngs.length; i++) {
      const p = latlngs[i];
      if (!Array.isArray(p) || p.length < 2) continue;
      if (p[0] < minLat) minLat = p[0];
      if (p[0] > maxLat) maxLat = p[0];
      if (p[1] < minLng) minLng = p[1];
      if (p[1] > maxLng) maxLng = p[1];
      if (i > 0) {
        cumDist.push(
          cumDist[i - 1] + haversineMeters(latlngs[i - 1][0], latlngs[i - 1][1], p[0], p[1])
        );
      }
    }
    if (!Number.isFinite(minLat) || !Number.isFinite(minLng)) return [];

    const pad = 0.003;
    const bbox = `${(minLat - pad).toFixed(5)},${(minLng - pad).toFixed(5)},${(maxLat + pad).toFixed(5)},${(maxLng + pad).toFixed(5)}`;
    const query = `[out:json][timeout:6];node(${bbox})["railway"="level_crossing"];out body;`;

    let elements = [];
    try {
      const data = await fetchOverpass(query, 6000, 2);
      elements = Array.isArray(data && data.elements) ? data.elements : [];
    } catch (err) {
      console.warn('[Routing] Level crossing fetch skipped:', err && err.message ? err.message : err);
      return [];
    }

    const matched = [];
    for (const el of elements) {
      if (!el || el.type !== 'node') continue;
      const lat = Number(el.lat);
      const lng = Number(el.lon);
      if (!Number.isFinite(lat) || !Number.isFinite(lng)) continue;

      let bestDist = Infinity;
      let bestSegIdx = 0;
      let bestT = 0;
      for (let i = 0; i < latlngs.length - 1; i++) {
        const a = latlngs[i];
        const b = latlngs[i + 1];
        const seg = pointToSegmentMeters(lat, lng, a[0], a[1], b[0], b[1]);
        if (seg.dist < bestDist) {
          bestDist = seg.dist;
          bestSegIdx = i;
          bestT = seg.t;
        }
      }

      if (bestDist <= 25) {
        const segLen = (cumDist[bestSegIdx + 1] || 0) - (cumDist[bestSegIdx] || 0);
        const distFromStartM = (cumDist[bestSegIdx] || 0) + segLen * bestT;
        matched.push({
          id: el.id || `${lat.toFixed(6)}_${lng.toFixed(6)}`,
          lat: Number(lat.toFixed(6)),
          lng: Number(lng.toFixed(6)),
          distFromStartM: Number(distFromStartM.toFixed(1)),
          name: (el.tags && el.tags.name) || ''
        });
      }
    }

    matched.sort((a, b) => a.distFromStartM - b.distFromStartM);

    // 複線などの近接踏切（50m以内）は1件にマージ
    const merged = [];
    for (const c of matched) {
      if (merged.length === 0 || c.distFromStartM - merged[merged.length - 1].distFromStartM > 50) {
        merged.push(c);
      }
    }
    return merged;
  }

  // --- GoogleマップURL / 座標テキスト解析（ピン座標優先・短縮URL検知・名称抽出） ---
  function parseGoogleMapsInput(rawText) {
    const text = String(rawText || '').trim();
    if (!text) return { ok: false };

    if (/(?:^|\/\/)(?:maps\.app\.goo\.gl|goo\.gl\/maps)(?:\/|\?|$)/i.test(text)) {
      return {
        ok: false,
        isShortUrl: true,
        message: '短縮URLはブラウザ単体で展開できません。iPhoneショートカット経由で共有するか、Googleマップ上で座標をコピーして貼り付けてください。'
      };
    }

    const isValidCoord = (lat, lng) =>
      Number.isFinite(lat) && Number.isFinite(lng) && lat >= -90 && lat <= 90 && lng >= -180 && lng <= 180;

    const decodeLabel = (s) => {
      const plusFixed = String(s || '').replace(/\+/g, ' ');
      try {
        return decodeURIComponent(plusFixed).trim();
      } catch (e) {
        return plusFixed.trim();
      }
    };

    const parseCoordPair = (s) => {
      const cleaned = String(s || '').trim().replace(/^loc:\s*/i, '');
      const m = cleaned.match(/^(-?\d+(?:\.\d+)?)\s*[,、]\s*(-?\d+(?:\.\d+)?)$/);
      if (!m) return null;
      const lat = parseFloat(m[1]);
      const lng = parseFloat(m[2]);
      return isValidCoord(lat, lng) ? { lat, lng } : null;
    };

    const urlMatch = text.match(/https?:\/\/[^\s"'<>]+/i);
    const urlStr = urlMatch ? urlMatch[0] : '';
    const looksLikeGoogleMaps = Boolean(urlStr && /(?:google\.[^/]+\/maps|maps\.google\.|!3d-?\d|\/@-?\d)/i.test(urlStr));

    let lat = null;
    let lng = null;

    // 1. 最優先：ピン座標 !3d...!4d...（複数ある場合は最後のマッチを採用）
    const pinRe = /!3d(-?\d+(?:\.\d+)?)!4d(-?\d+(?:\.\d+)?)/g;
    let pinMatch;
    while ((pinMatch = pinRe.exec(text)) !== null) {
      const candLat = parseFloat(pinMatch[1]);
      const candLng = parseFloat(pinMatch[2]);
      if (isValidCoord(candLat, candLng)) {
        lat = candLat;
        lng = candLng;
      }
    }

    // URLオブジェクト解析（クエリパラメータ・/place/抽出用）
    let parsedUrl = null;
    if (urlStr) {
      try {
        parsedUrl = new URL(urlStr);
      } catch (e) {}
    }

    // 2. 次点：クエリパラメータ q / query / ll / destination / daddr 内の lat,lng
    const queryKeys = ['q', 'query', 'll', 'destination', 'daddr'];
    if (lat === null && parsedUrl) {
      for (const k of queryKeys) {
        const v = parsedUrl.searchParams.get(k);
        if (!v) continue;
        const pair = parseCoordPair(v);
        if (pair) {
          lat = pair.lat;
          lng = pair.lng;
          break;
        }
      }
    }

    // 3. 次点：地図中心 /@lat,lng
    if (lat === null) {
      const atMatch = text.match(/\/@(-?\d+(?:\.\d+)?),(-?\d+(?:\.\d+)?)/);
      if (atMatch) {
        const candLat = parseFloat(atMatch[1]);
        const candLng = parseFloat(atMatch[2]);
        if (isValidCoord(candLat, candLng)) {
          lat = candLat;
          lng = candLng;
        }
      }
    }

    // 4. 次点：素の緯度経度文字列（例：36.695952, 137.213677）
    if (lat === null && !urlStr) {
      const plainPair = parseCoordPair(text);
      if (plainPair) {
        lat = plainPair.lat;
        lng = plainPair.lng;
      } else {
        const spaceDec = text.match(/^(-?\d+\.\d+)\s+(-?\d+\.\d+)$/);
        if (spaceDec) {
          const candLat = parseFloat(spaceDec[1]);
          const candLng = parseFloat(spaceDec[2]);
          if (isValidCoord(candLat, candLng)) {
            lat = candLat;
            lng = candLng;
          }
        }
      }
    }

    // 施設名・地名抽出（/place/名称/ または ?q= / ?query= / ?destination= の非座標テキスト）
    let name = '';
    const placeMatch = (urlStr || text).match(/\/place\/([^/?#]+)/i);
    if (placeMatch && placeMatch[1]) {
      const decoded = decodeLabel(placeMatch[1]);
      if (decoded && !parseCoordPair(decoded)) {
        name = decoded;
      }
    }
    if (!name && parsedUrl) {
      for (const k of ['q', 'query', 'destination', 'daddr']) {
        const v = parsedUrl.searchParams.get(k);
        if (!v) continue;
        const decoded = decodeLabel(v);
        if (decoded && !parseCoordPair(decoded)) {
          name = decoded;
          break;
        }
      }
    }

    if (lat !== null && lng !== null) {
      const fLat = Number(lat.toFixed(6));
      const fLng = Number(lng.toFixed(6));
      return {
        ok: true,
        lat: fLat,
        lng: fLng,
        name: name || `Googleマップ指定 (${fLat.toFixed(4)}, ${fLng.toFixed(4)})`,
        needsSearch: false
      };
    }

    if (looksLikeGoogleMaps && name) {
      return {
        ok: true,
        lat: null,
        lng: null,
        name,
        needsSearch: true
      };
    }

    return { ok: false };
  }

  return {
    normalizeHandMode,
    extractMinimalHandAnchors,
    haversineMeters,
    bearingDeg,
    angleDiffDeg,
    offsetLatLngMeters,
    pointToSegmentMeters,
    polylineLengthMeters,
    searchPlaces,
    checkAllPointsMajorConnection,
    computeMainRoute,
    computeFreeReroute,
    computeTransitionBridge,
    reconnectSplitSegment,
    resnapAndRerouteHandAnchors,
    matchHandStroke,
    buildTurnSteps,
    fetchLevelCrossingsAlongRoute,
    parseGoogleMapsInput
  };
})();
