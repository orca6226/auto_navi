/**
 * routing.js
 * 自動車専用・幹線道路優先ルーティング（道路種別限定＋道幅/車線/制限速度ハイブリッド除外＋一般県道ペナルティ強化）、
 * トポロジカルグラフ圧縮による高速A*探索、解禁円境界・進行順自動挿入、主要道モード起点500m除外＋Uターン抑止フィルタ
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

  // --- 「主要道モード」限定の座標フィルタリング（起点500m除外 ＋ 既採用点500m除外 ＋ 極端なUターン抑止） ---
  function filterMajorModeHandPoints(rawLatLngs, originLatLng = null, maxPoints = 20) {
    if (!Array.isArray(rawLatLngs)) return [];

    const valid = [];
    for (const p of rawLatLngs) {
      if (!Array.isArray(p) || p.length < 2) continue;
      const lat = Number(p[0]);
      const lon = Number(p[1]);
      if (!Number.isFinite(lat) || !Number.isFinite(lon)) continue;
      if (lat < -90 || lat > 90 || lon < -180 || lon > 180) continue;
      valid.push([Number(lat.toFixed(6)), Number(lon.toFixed(6))]);
    }
    if (valid.length === 0) return [];

    const MIN_EXCLUSION_RADIUS_M = 500;
    const MAX_TURN_ANGLE_DEG = 125;

    const hasOrigin =
      Array.isArray(originLatLng) &&
      originLatLng.length >= 2 &&
      Number.isFinite(Number(originLatLng[0])) &&
      Number.isFinite(Number(originLatLng[1]));
    const originPt = hasOrigin ? [Number(originLatLng[0]), Number(originLatLng[1])] : null;

    const accepted = [];
    let prevBearing = null;

    for (let i = 0; i < valid.length; i++) {
      const cand = valid[i];

      // 起点（出発地または直前の経由地）から半径500m以内を除外
      if (originPt && haversineMeters(originPt[0], originPt[1], cand[0], cand[1]) < MIN_EXCLUSION_RADIUS_M) {
        continue;
      }

      // 既採用の全地点から半径500m以内を除外
      const isWithin500m = accepted.some(
        center => haversineMeters(center[0], center[1], cand[0], cand[1]) < MIN_EXCLUSION_RADIUS_M
      );
      if (isWithin500m) continue;

      if (accepted.length > 0) {
        const lastAccepted = accepted[accepted.length - 1];
        const candBearing = bearingDeg(lastAccepted[0], lastAccepted[1], cand[0], cand[1]);
        if (prevBearing !== null) {
          const turnAngle = Math.abs(angleDiffDeg(prevBearing, candBearing));
          if (turnAngle >= MAX_TURN_ANGLE_DEG) {
            continue;
          }
        }
        prevBearing = candBearing;
      }

      accepted.push(cand);
    }

    // 採用点が2点未満の場合のフォールバック（起点500m圏外の点のみを対象にする）
    if (accepted.length < 2) {
      const outsideOrigin = originPt
        ? valid.filter(p => haversineMeters(originPt[0], originPt[1], p[0], p[1]) >= MIN_EXCLUSION_RADIUS_M)
        : valid;
      if (outsideOrigin.length >= 2) {
        const firstPt = outsideOrigin[0];
        const lastPt = outsideOrigin[outsideOrigin.length - 1];
        if (haversineMeters(firstPt[0], firstPt[1], lastPt[0], lastPt[1]) >= 200) {
          return [firstPt, lastPt];
        }
      }
      return [];
    }

    if (accepted.length <= maxPoints) return accepted;

    const thinned = [accepted[0]];
    const innerSlots = maxPoints - 2;
    const step = (accepted.length - 2) / (innerSlots + 1);
    for (let k = 1; k <= innerSlots; k++) {
      const idx = Math.min(accepted.length - 2, Math.max(1, Math.round(k * step)));
      const candidate = accepted[idx];
      if (haversineMeters(thinned[thinned.length - 1][0], thinned[thinned.length - 1][1], candidate[0], candidate[1]) >= MIN_EXCLUSION_RADIUS_M) {
        thinned.push(candidate);
      }
    }
    thinned.push(accepted[accepted.length - 1]);
    return thinned;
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

  // --- 解禁エリアの主要道路接続チェック（一般県道tertiary含め＋狭路タグ除外） ---
  async function checkAllPointsMajorConnection(points, useHighways = true) {
    if (!points || points.length === 0) return;
    const majorRegex = useHighways ? MAJOR_HIGHWAYS_WITH_HWY : MAJOR_HIGHWAYS_NO_HWY;

    const subQueries = points
      .map(pt => `way(around:${pt.radius},${pt.lat.toFixed(5)},${pt.lng.toFixed(5)})["highway"~"^(${majorRegex})$"]["access"!~"^(private|no)$"];`)
      .join('\n');
    const query = `[out:json][timeout:10];(\n${subQueries}\n);out tags geom;`;

    try {
      const data = await fetchOverpass(query, 10000);
      const ways = (data.elements || []).filter(el => {
        if (el.type !== 'way' || !Array.isArray(el.geometry)) return false;
        return !isNarrowOrRestrictedRoad(el.tags, { allowTightFreeMode: false });
      });

      points.forEach(pt => {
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
      points.forEach(pt => {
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

  function buildGraphFromOverpass(elements, { isMajorOnlyGraph = false, allowTightFreeMode = false, unlockCircles = null } = {}) {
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
      const penalty = isMajorOnlyGraph ? profile.penalty : Math.min(profile.penalty, 2.2);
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
  async function routeViaOverpassAStar(fromPt, toPt, unlockCircles, useHighways, freeMode = false) {
    const minLat = Math.min(fromPt[0], toPt[0]);
    const maxLat = Math.max(fromPt[0], toPt[0]);
    const minLng = Math.min(fromPt[1], toPt[1]);
    const maxLng = Math.max(fromPt[1], toPt[1]);

    const distKm = haversineMeters(fromPt[0], fromPt[1], toPt[0], toPt[1]) / 1000;
    const pad = Math.max(0.04, Math.min(0.28, distKm * 0.0045 + 0.025));
    const bbox = `${(minLat - pad).toFixed(4)},${(minLng - pad).toFixed(4)},${(maxLat + pad).toFixed(4)},${(maxLng + pad).toFixed(4)}`;

    const majorRegex = useHighways ? MAJOR_HIGHWAYS_WITH_HWY : MAJOR_HIGHWAYS_NO_HWY;
    const freeRegex = useHighways ? FREE_HIGHWAYS_WITH_HWY : FREE_HIGHWAYS_NO_HWY;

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
      `;
    }

    const query = `[out:json][timeout:12];(\n${queryBody}\n);out tags;>;out skel qt;`;
    const data = await fetchOverpass(query, 12000);
    const graph = buildGraphFromOverpass(data.elements || [], {
      isMajorOnlyGraph: !freeMode,
      allowTightFreeMode: freeMode,
      unlockCircles: freeMode ? null : unlockCircles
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

    const locations = cleanPoints.map((p, idx) => ({
      lat: p[0],
      lon: p[1],
      type: idx === 0 || idx === cleanPoints.length - 1 ? 'break' : 'through'
    }));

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
    if (minRoadClass) {
      autoOpts.min_road_class = minRoadClass;
    }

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

  // --- 進行順を自動判定して手書きルートを最適な区間へ挿入する ---
  function buildOrderedRouteSequence(state) {
    const basePoints = [
      { type: 'point', latlng: [state.start.lat, state.start.lng] },
      ...(state.waypoints || []).map(wp => ({ type: 'point', latlng: [wp.lat, wp.lng] })),
      { type: 'point', latlng: [state.dest.lat, state.dest.lng] }
    ];

    const validHandRoutes = (state.handRoutes || []).filter(hr => hr.latlngs && hr.latlngs.length >= 2);
    if (validHandRoutes.length === 0) return basePoints;

    const bucketByLeg = new Array(basePoints.length - 1).fill(null).map(() => []);

    validHandRoutes.forEach(hr => {
      const hrStart = hr.latlngs[0];
      const hrEnd = hr.latlngs[hr.latlngs.length - 1];
      const hrMid = hr.latlngs[Math.floor(hr.latlngs.length / 2)];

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

      const orderedLatLngs = distReversed + 200 < distNormal ? [...hr.latlngs].reverse() : hr.latlngs;
      bucketByLeg[bestLegIdx].push({
        type: 'hand',
        latlngs: orderedLatLngs,
        mode: hr.mode,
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

  // --- メインルート計算（進行順挿入＋複数区間並列計算） ---
  async function computeMainRoute(state) {
    const useHighways = Boolean(state.options && state.options.useHighways === true);
    const unlockCircles = [state.start, ...(state.waypoints || []), state.dest].filter(Boolean);
    const sequence = buildOrderedRouteSequence(state);

    const legSpecs = [];
    let cursorPt = sequence[0].latlng;
    for (let i = 1; i < sequence.length; i++) {
      const target = sequence[i];
      const targetPt = target.type === 'hand' ? target.latlngs[0] : target.latlng;
      const straightM = haversineMeters(cursorPt[0], cursorPt[1], targetPt[0], targetPt[1]);

      legSpecs.push({
        fromPt: cursorPt,
        toPt: targetPt,
        needsRouting: straightM > 25,
        handTarget: target.type === 'hand' ? target : null
      });

      cursorPt = target.type === 'hand'
        ? target.latlngs[target.latlngs.length - 1]
        : target.latlng;
    }

    const legResults = await Promise.all(
      legSpecs.map(spec =>
        spec.needsRouting
          ? computeSingleLeg(spec.fromPt, spec.toPt, unlockCircles, useHighways, false)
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
        const handMeta = target.latlngs.map(() => ({
          highway: target.mode === 'major' ? 'hand_major' : 'hand_free',
          roadName: target.mode === 'major' ? '手書き主要道区間' : '手書き解禁区間'
        }));
        appendSegment(target.latlngs, handMeta);
        const handDist = polylineLengthMeters(target.latlngs);
        totalDistanceM += handDist;
        totalDurationSec += Math.round(handDist / 11.1);
      }
    });

    const steps = buildTurnSteps(combinedLatLngs, combinedMeta);

    return {
      latlngs: combinedLatLngs,
      roadMeta: combinedMeta,
      steps,
      distanceKm: Number((totalDistanceM / 1000).toFixed(1)),
      durationMin: Math.max(1, Math.round(totalDurationSec / 60)),
      engineLabel: Array.from(engineUsedSet).join(' + ') || '待機中'
    };
  }

  async function computeSingleLeg(fromPt, toPt, unlockCircles, useHighways, freeMode) {
    const legKm = haversineMeters(fromPt[0], fromPt[1], toPt[0], toPt[1]) / 1000;

    if (legKm <= 130) {
      try {
        const aStarRes = await routeViaOverpassAStar(fromPt, toPt, unlockCircles, useHighways, freeMode);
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

  // --- 進行方向を考慮した道路ノード吸着 ---
  function findDirectionAwareCandidates(graph, lat, lng, strokeBearing, maxDistM, limit = 3) {
    const candidates = [];
    for (const [id, pt] of graph.nodes.entries()) {
      const edges = graph.adj.get(id);
      if (!edges || edges.length === 0) continue;
      const d = haversineMeters(lat, lng, pt.lat, pt.lng);
      if (d > maxDistM) continue;

      let minAngPenalty = 0;
      if (typeof strokeBearing === 'number' && Number.isFinite(strokeBearing)) {
        let bestAngDiff = 180;
        for (const e of edges) {
          const nextPt = e.viaCoords && e.viaCoords.length > 0
            ? { lat: e.viaCoords[0][0], lng: e.viaCoords[0][1] }
            : graph.nodes.get(e.to);
          if (!nextPt) continue;
          const edgeB = bearingDeg(pt.lat, pt.lng, nextPt.lat, nextPt.lng);
          const diffFwd = Math.abs(angleDiffDeg(strokeBearing, edgeB));
          const diffRev = Math.abs(angleDiffDeg(strokeBearing, (edgeB + 180) % 360));
          bestAngDiff = Math.min(bestAngDiff, diffFwd, diffRev);
        }
        minAngPenalty = bestAngDiff > 45 ? bestAngDiff * 3.5 : bestAngDiff * 0.5;
      }

      candidates.push({ id, dist: d, score: d + minAngPenalty, pt });
    }
    candidates.sort((a, b) => a.score - b.score);
    return candidates.slice(0, limit);
  }

  // --- 手書きストロークの厳密マップマッチング ---
  async function matchHandStroke(rawLatLngs, mode, useHighways = true, zoom = 12, originLatLng = null) {
    if (!rawLatLngs || rawLatLngs.length < 2) {
      return { ok: false, reason: '描画線が短すぎます。もう少し長く描いてください。' };
    }

    const strokeKm = polylineLengthMeters(rawLatLngs) / 1000;
    const isMajor = mode === 'major';

    // 主要道モードは「起点500m除外＋既採用点500m除外＋極端なUターン抑止」、解禁モードは制限なし（縮尺・長さ連動間引きのみ）
    const sampledLatLngs = isMajor
      ? filterMajorModeHandPoints(rawLatLngs, originLatLng, 20)
      : simplifyHandStrokeByScale(rawLatLngs, zoom, 18);

    if (sampledLatLngs.length < 2) {
      return {
        ok: false,
        reason: isMajor
          ? '主要道モードでは出発地（直前の経由地）から500m以上離れた場所で、もう少し長くなぞってください。'
          : '描画線が短すぎます。もう少し長く描いてください。'
      };
    }

    if (strokeKm > 45) {
      try {
        const valRes = await routeViaValhalla(
          sampledLatLngs,
          useHighways,
          mode === 'free',
          isMajor ? 'tertiary' : null,
          zoom,
          true
        );
        if (valRes && valRes.latlngs && valRes.latlngs.length >= 2) {
          return { ok: true, latlngs: valRes.latlngs };
        }
      } catch (eLong) {
        try {
          const osrmRes = await routeViaOSRM(sampledLatLngs, zoom, true);
          if (osrmRes && osrmRes.latlngs && osrmRes.latlngs.length >= 2) {
            return { ok: true, latlngs: osrmRes.latlngs };
          }
        } catch (eLong2) {}
      }
      return { ok: false, reason: '長距離ルートの道路吸着に失敗しました。通信状況をご確認のうえ再度お試しください。' };
    }

    let minLat = Infinity, maxLat = -Infinity, minLng = Infinity, maxLng = -Infinity;
    sampledLatLngs.forEach(([lat, lng]) => {
      if (lat < minLat) minLat = lat;
      if (lat > maxLat) maxLat = lat;
      if (lng < minLng) minLng = lng;
      if (lng > maxLng) maxLng = lng;
    });

    const pad = 0.012;
    const bbox = `${(minLat - pad).toFixed(4)},${(minLng - pad).toFixed(4)},${(maxLat + pad).toFixed(4)},${(maxLng + pad).toFixed(4)}`;
    const regex = isMajor
      ? (useHighways ? MAJOR_HIGHWAYS_WITH_HWY : MAJOR_HIGHWAYS_NO_HWY)
      : (useHighways ? FREE_HIGHWAYS_WITH_HWY : FREE_HIGHWAYS_NO_HWY);

    const query = `[out:json][timeout:10];way(${bbox})["highway"~"^(${regex})$"]["access"!~"^(private|no)$"];out tags;>;out skel qt;`;

    let data;
    try {
      data = await fetchOverpass(query, 10000);
    } catch (e) {
      try {
        const valRes = await routeViaValhalla(
          sampledLatLngs,
          useHighways,
          mode === 'free',
          isMajor ? 'tertiary' : null,
          zoom,
          true
        );
        if (valRes && valRes.latlngs && valRes.latlngs.length >= 2) {
          return { ok: true, latlngs: valRes.latlngs };
        }
      } catch (e2) {
        try {
          const osrmRes = await routeViaOSRM(sampledLatLngs, zoom, true);
          if (osrmRes && osrmRes.latlngs && osrmRes.latlngs.length >= 2) {
            return { ok: true, latlngs: osrmRes.latlngs };
          }
        } catch (e3) {}
      }
      return { ok: false, reason: '道路データの取得に失敗しました。しばらく待ってから再度お試しください。' };
    }

    const graph = buildGraphFromOverpass(data.elements || [], {
      isMajorOnlyGraph: isMajor,
      allowTightFreeMode: mode === 'free'
    });
    if (graph.nodes.size === 0) {
      return {
        ok: false,
        reason: isMajor
          ? 'なぞった範囲に主要道路（国道・県道等）が見つかりませんでした。解禁モードをお試しください。'
          : 'なぞった範囲に通行可能な道路が見つかりませんでした。'
      };
    }

    const metersPerPixel = (156543.03392 * Math.cos(toRad(sampledLatLngs[0][0]))) / Math.pow(2, zoom);
    const scaleSnapBonus = Math.min(1200, Math.round(metersPerPixel * 12));
    const snapLimitM = isMajor ? Math.max(450, scaleSnapBonus) : Math.max(250, Math.round(scaleSnapBonus * 0.7));

    const snappedClusters = [];
    const protectedIds = new Set();

    for (let i = 0; i < sampledLatLngs.length; i++) {
      const [lat, lng] = sampledLatLngs[i];
      const nextPt = i < sampledLatLngs.length - 1 ? sampledLatLngs[i + 1] : null;
      const prevPt = i > 0 ? sampledLatLngs[i - 1] : null;
      const strokeBearing = nextPt
        ? bearingDeg(lat, lng, nextPt[0], nextPt[1])
        : (prevPt ? bearingDeg(prevPt[0], prevPt[1], lat, lng) : null);

      const cands = findDirectionAwareCandidates(graph, lat, lng, strokeBearing, snapLimitM, 3);
      if (cands.length > 0) {
        const prev = snappedClusters[snappedClusters.length - 1];
        if (!prev || prev[0].id !== cands[0].id) {
          snappedClusters.push(cands);
          cands.forEach(c => protectedIds.add(c.id));
        }
      }
    }

    if (snappedClusters.length < 2) {
      return {
        ok: false,
        reason: isMajor
          ? '主要道路へ十分に吸着できませんでした。主要道に沿ってもう少し長くなぞるか、解禁モードをお使いください。'
          : '道路へ吸着できませんでした。道路付近をなぞり直してください。'
      };
    }

    contractGraph(graph, protectedIds);

    const matchedLatLngs = [];
    for (let i = 0; i < snappedClusters.length - 1; i++) {
      const fromCands = snappedClusters[i].map(c => ({ id: c.id, dist: 0, pt: c.pt }));
      const toCands = snappedClusters[i + 1].map(c => ({ id: c.id, dist: 0, pt: c.pt }));
      const seg = runAStarMulti(graph, fromCands, toCands, [toCands[0].pt.lat, toCands[0].pt.lng]);
      if (seg && seg.latlngs.length >= 2) {
        if (matchedLatLngs.length === 0) {
          matchedLatLngs.push(...seg.latlngs);
        } else {
          while (matchedLatLngs.length >= 2 && seg.latlngs.length >= 2) {
            const pPrev = matchedLatLngs[matchedLatLngs.length - 2];
            const pJoin = matchedLatLngs[matchedLatLngs.length - 1];
            const pNext = seg.latlngs[1];
            const b1 = bearingDeg(pPrev[0], pPrev[1], pJoin[0], pJoin[1]);
            const b2 = bearingDeg(pJoin[0], pJoin[1], pNext[0], pNext[1]);
            if (Math.abs(angleDiffDeg(b1, b2)) > 165 && haversineMeters(pPrev[0], pPrev[1], pNext[0], pNext[1]) < 40) {
              matchedLatLngs.pop();
              seg.latlngs.shift();
            } else {
              break;
            }
          }
          matchedLatLngs.push(...seg.latlngs.slice(1));
        }
      }
    }

    if (matchedLatLngs.length < 2) {
      return {
        ok: false,
        reason: isMajor
          ? '主要道路同士が繋がりませんでした。交差点付近も含めてなぞるか、解禁モードをお使いください。'
          : '選択した道路を連続ルートとして接続できませんでした。'
      };
    }

    return { ok: true, latlngs: matchedLatLngs };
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
    haversineMeters,
    bearingDeg,
    angleDiffDeg,
    pointToSegmentMeters,
    polylineLengthMeters,
    searchPlaces,
    checkAllPointsMajorConnection,
    computeMainRoute,
    computeFreeReroute,
    matchHandStroke,
    buildTurnSteps
  };
})();
