/**
 * archive/legacy_astar_routing.js
 * 旧・独自A*探索アーカイブ（2026-12-18時点。メインアプリからは未読み込み。復活させる場合の注意点）
 *
 * 【概要】
 * 以前 js/routing.js 内に実装されていた、Overpass API の道路データから
 * グラフを構築・圧縮して独自 A* 探索を行うロジック一式を退避したファイルです。
 * index.html からは読み込まれません（実行時負荷・通信量削減のため Valhalla 一本化済み）。
 *
 * 【退避した定数・クラス・関数】
 * - LOCAL_HIGHWAYS / FREE_HIGHWAYS_NO_HWY / ROAD_PROFILE
 * - MinHeap
 * - isInsideAnyUnlockCircle
 * - buildGraphFromOverpass
 * - contractGraph
 * - findNearestConnectedNodes
 * - runAStarMulti
 * - routeViaOverpassAStar
 * - routeHandAnchorsViaOverpassAStar
 *
 * 【復活させる場合の注意点】
 * 1. 本モジュールは js/routing.js 側の以下ユーティリティ・定数に依存しています。
 *    - MAJOR_HIGHWAYS_WITH_HWY / MAJOR_HIGHWAYS_NO_HWY / FREE_HIGHWAYS_WITH_HWY
 *    - fetchOverpass / isNarrowOrRestrictedRoad / haversineMeters / polylineLengthMeters
 * 2. 復活時は index.html で routing.js より先に読み込むか、createLegacyAStarRouting(deps) に
 *    上記依存を渡して初期化する、あるいは必要な関数を js/routing.js へ戻してください。
 * 3. Overpass API は混雑時に 502/504 やタイムアウトが発生しやすいため、
 *    必ず Valhalla / OSRM へのフォールバックと併用してください。
 * 4. 解禁エリア円（unlockCircles）を利用する場合は、js/app.js の
 *    FEATURE_FLAGS.enableUnlockCircles を true に戻すことも合わせて検討してください。
 */

function createLegacyAStarRouting(deps = {}) {
  const {
    MAJOR_HIGHWAYS_WITH_HWY = 'motorway|motorway_link|trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link',
    MAJOR_HIGHWAYS_NO_HWY = 'trunk|trunk_link|primary|primary_link|secondary|secondary_link|tertiary|tertiary_link',
    FREE_HIGHWAYS_WITH_HWY = `${MAJOR_HIGHWAYS_WITH_HWY}|unclassified|residential|service`,
    fetchOverpass,
    isNarrowOrRestrictedRoad,
    haversineMeters,
    polylineLengthMeters
  } = deps;

  // 解禁円の内側でのみ許可する一般道（歩行者優先道路 living_street や農道 track、私道 service は除外）
  const LOCAL_HIGHWAYS = 'unclassified|residential';

  // 解禁モード・緊急リルート用（高速除外）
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

  return {
    ROAD_PROFILE,
    LOCAL_HIGHWAYS,
    FREE_HIGHWAYS_NO_HWY,
    MinHeap,
    isInsideAnyUnlockCircle,
    buildGraphFromOverpass,
    contractGraph,
    findNearestConnectedNodes,
    runAStarMulti,
    routeViaOverpassAStar,
    routeHandAnchorsViaOverpassAStar
  };
}

if (typeof window !== 'undefined') {
  window.createLegacyAStarRouting = createLegacyAStarRouting;
}
