// Rubik's Cube solver for rubiks-cube-solver-01 (program/v1, Node 22).
//
// Kociemba's two-phase algorithm, implemented from scratch in this file:
//   - The cubie model and the 18 face turns are derived from 3D coordinates:
//     every corner/edge position is an (x,y,z) triple, a face turn is a
//     quarter rotation of one layer, and orientation is tracked by where
//     each cubie's primary sticker ends up. Facelet indices for the
//     54-letter input string are computed from the same coordinates.
//   - Phase 1 coordinates: corner twist (3^7), edge flip (2^11) and the
//     UD-slice combination (C(12,4)). Phase 2 coordinates: corner
//     permutation (8!), UD-edge permutation (8!) and slice-edge
//     permutation (4!). All move tables and pruning tables (twist x slice,
//     flip x slice, corner x slice-perm, UD-edge x slice-perm) are built
//     by breadth-first search at startup; no table files are shipped.
//   - Search: a plain two-phase solution is found first (shortest phase 1,
//     then phase 2 tightened toward optimal), so a valid answer always
//     exists. Improvement rounds enumerate phase-1 solutions at increasing
//     depths, rank them by their phase-2 lower bound, and re-solve phase 2
//     under a shrinking total bound, in six views of the cube (identity,
//     two whole-cube rotations, and the inverse under each). Two passes
//     run over the set: pass 1 writes a valid answer for every cube, pass 2
//     spends deeper budgets and rewrites answers it improves. All budgets
//     are node counts, never wall-clock readings, and every iteration
//     order is fixed, so two runs write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------------------
// Geometry: positions, sticker slots, facelets.
// Coordinates: x = +1 at R, -1 at L; y = +1 at U, -1 at D; z = +1 at F, -1 at B.
// Corner order: URF UFL ULB UBR DFR DLF DBL DRB.
// Edge order:   UR UF UL UB DR DF DL DB FR FL BL BR.
// ---------------------------------------------------------------------------
const CPOS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];

function faceOfDir(d) {
  if (d[1] === 1) return 0;
  if (d[1] === -1) return 3;
  if (d[0] === 1) return 1;
  if (d[0] === -1) return 4;
  if (d[2] === 1) return 2;
  return 5;
}
function dirOfFace(f) {
  return [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]][f];
}
function faceletIndex(face, p) {
  let row, col;
  if (face === 0) { row = p[2] + 1; col = p[0] + 1; }
  else if (face === 3) { row = 1 - p[2]; col = p[0] + 1; }
  else if (face === 1) { row = 1 - p[1]; col = 1 - p[2]; }
  else if (face === 2) { row = 1 - p[1]; col = p[0] + 1; }
  else if (face === 4) { row = 1 - p[1]; col = p[2] + 1; }
  else { row = 1 - p[1]; col = 1 - p[0]; }
  return face * 9 + row * 3 + col;
}
// Sticker slots of a position, primary slot first. For corners the primary
// axis is y; the other two follow in cyclic order (y,x,z) when the sign
// product of the coordinates is positive, (y,z,x) otherwise. For edges the
// primary axis is y for UD edges and z for slice edges.
function cornerSlots(p) {
  const order = p[0] * p[1] * p[2] > 0 ? [1, 0, 2] : [1, 2, 0];
  return order.map((a) => { const d = [0, 0, 0]; d[a] = p[a]; return d; });
}
function edgeSlots(p) {
  const prim = p[1] !== 0 ? 1 : 2;
  const other = [0, 1, 2].find((a) => a !== prim && p[a] !== 0);
  return [prim, other].map((a) => { const d = [0, 0, 0]; d[a] = p[a]; return d; });
}
const CSLOTS = CPOS.map(cornerSlots);
const ESLOTS = EPOS.map(edgeSlots);
const CFACE = CPOS.map((p, i) => CSLOTS[i].map((d) => faceletIndex(faceOfDir(d), p)));
const EFACE = EPOS.map((p, i) => ESLOTS[i].map((d) => faceletIndex(faceOfDir(d), p)));
const CCOL = CSLOTS.map((s) => s.map((d) => FACES[faceOfDir(d)]).join(''));
const ECOL = ESLOTS.map((s) => s.map((d) => FACES[faceOfDir(d)]).join(''));
const CID = new Map(CCOL.map((c, i) => [c, i]));
const EID = new Map(ECOL.map((c, i) => [c, i]));

// Parse a 54-letter facelet string into cubie form, or return null.
function parseCube(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  for (let f = 0; f < 6; f++) if (s[9 * f + 4] !== FACES[f]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    const L = CFACE[i].map((ix) => s[ix]);
    let k = 0;
    while (k < 3 && L[k] !== 'U' && L[k] !== 'D') k++;
    if (k === 3) return null;
    const j = CID.get(L[k] + L[(k + 1) % 3] + L[(k + 2) % 3]);
    if (j === undefined || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = k;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EFACE[i][0]], b = s[EFACE[i][1]];
    let j = EID.get(a + b), o = 0;
    if (j === undefined) { j = EID.get(b + a); o = 1; }
    if (j === undefined || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Moves. A clockwise quarter turn of a face rotates its layer by 90 degrees
// as seen looking at that face. Move number = face * 3 + power, where
// power 0,1,2 means one, two, three quarter turns (X, X2, X').
// ---------------------------------------------------------------------------
function rotFace(face, v) {
  const x = v[0], y = v[1], z = v[2];
  switch (face) {
    case 0: return [-z, y, x];
    case 3: return [z, y, -x];
    case 1: return [x, z, -y];
    case 4: return [x, -z, y];
    case 2: return [y, -x, z];
    default: return [-y, x, z];
  }
}
function inLayer(face, p) {
  if (face === 0) return p[1] === 1;
  if (face === 3) return p[1] === -1;
  if (face === 1) return p[0] === 1;
  if (face === 4) return p[0] === -1;
  if (face === 2) return p[2] === 1;
  return p[2] === -1;
}
function sameVec(a, b) { return a[0] === b[0] && a[1] === b[1] && a[2] === b[2]; }
function quarterMove(face) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    let src = to;
    for (let s = 0; s < 8; s++) if (inLayer(face, CPOS[s]) && sameVec(rotFace(face, CPOS[s]), CPOS[to])) src = s;
    cp[to] = src;
    const prim = inLayer(face, CPOS[src]) ? rotFace(face, CSLOTS[src][0]) : CSLOTS[src][0];
    co[to] = CSLOTS[to].findIndex((d) => sameVec(d, prim));
  }
  for (let to = 0; to < 12; to++) {
    let src = to;
    for (let s = 0; s < 12; s++) if (inLayer(face, EPOS[s]) && sameVec(rotFace(face, EPOS[s]), EPOS[to])) src = s;
    ep[to] = src;
    const prim = inLayer(face, EPOS[src]) ? rotFace(face, ESLOTS[src][0]) : ESLOTS[src][0];
    eo[to] = sameVec(prim, ESLOTS[to][0]) ? 0 : 1;
  }
  return { cp, co, ep, eo };
}
// Cube a followed by move-cube m.
function multiply(a, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const f = m.cp[to]; cp[to] = a.cp[f]; co[to] = (a.co[f] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = m.ep[to]; ep[to] = a.ep[f]; eo[to] = (a.eo[f] + m.eo[to]) % 2; }
  return { cp, co, ep, eo };
}
const IDENTITY = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const MOVE = [];
for (let f = 0; f < 6; f++) {
  const q = quarterMove(f);
  let cur = IDENTITY;
  for (let p = 0; p < 3; p++) { cur = multiply(cur, q); MOVE.push(cur); }
}
function applyMoves(cube, moves) {
  let c = cube;
  for (const m of moves) c = multiply(c, MOVE[m]);
  return c;
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------------------
// Coordinates.
// ---------------------------------------------------------------------------
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n].push(k === 0 || k === n ? 1 : (k > n ? 0 : 0)); }
for (let n = 2; n <= 12; n++) for (let k = 1; k < n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k];
const Cnk = (n, k) => (k < 0 || k > n ? 0 : BINOM[n][k]);

function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function sliceOf(ep) {
  let r = 0, k = 0;
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) { r += Cnk(p, k + 1); k++; }
  return r;
}
const SLICE_GOAL = sliceOf([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
function permRank(p) {
  const n = p.length;
  let r = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    r = r * (n - i) + cnt;
  }
  return r;
}
function permUnrank(r, n) {
  const p = new Array(n);
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    let f = 1;
    for (let k = 2; k <= n - 1 - i; k++) f *= k;
    let d = Math.floor(r / f);
    r -= d * f;
    let v = -1;
    for (let x = 0; x < n; x++) if (!used[x]) { if (d === 0) { v = x; break; } d--; }
    p[i] = v; used[v] = true;
  }
  return p;
}
function cornerOf(cp) { return permRank(cp); }
function udEdgeOf(ep) { return permRank(ep.slice(0, 8)); }
function slicePermOf(ep) { return permRank(ep.slice(8).map((v) => v - 8)); }

// Move tables, built once from representative cubies.
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
const cornerMove = new Uint16Array(40320 * 10);
const udMove = new Uint16Array(40320 * 10);
const spMove = new Uint16Array(24 * 10);
const cornerMove18 = new Uint16Array(40320 * 18);
const sliceArrMove = new Uint16Array(11880 * 18);
function sliceArrOf(ep) {
  const cub = [];
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) cub.push(ep[p] - 8);
  return sliceOf(ep) * 24 + permRank(cub);
}
const SLICEARR_GOAL = sliceArrOf([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);

function buildMoveTables() {
  for (let t = 0; t < 2187; t++) {
    const co = new Array(8);
    let x = t, sum = 0;
    for (let i = 6; i >= 0; i--) { co[i] = x % 3; sum += co[i]; x = (x / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m], nc = new Array(8);
      for (let to = 0; to < 8; to++) nc[to] = (co[M.cp[to]] + M.co[to]) % 3;
      twistMove[t * 18 + m] = twistOf(nc);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const eo = new Array(12);
    let x = f, sum = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = x % 2; sum += eo[i]; x = (x / 2) | 0; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m], ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = (eo[M.ep[to]] + M.eo[to]) % 2;
      flipMove[f * 18 + m] = flipOf(ne);
    }
  }
  for (let s = 0; s < 495; s++) {
    // Unrank the combination of slice-edge positions (colex order).
    const pos = new Array(4);
    let r = s;
    for (let k = 4; k >= 1; k--) {
      let p = k - 1;
      while (Cnk(p + 1, k) <= r) p++;
      pos[k - 1] = p;
      r -= Cnk(p, k);
    }
    const ep = new Array(12);
    let si = 0, ui = 0;
    for (let p = 0; p < 12; p++) ep[p] = pos.includes(p) ? 8 + (si++) : (ui++);
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m], ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[M.ep[to]];
      sliceMove[s * 18 + m] = sliceOf(ne);
    }
  }
  for (let c = 0; c < 40320; c++) {
    const cp = permUnrank(c, 8);
    for (let k = 0; k < 10; k++) {
      const M = MOVE[P2MOVES[k]], nc = new Array(8);
      for (let to = 0; to < 8; to++) nc[to] = cp[M.cp[to]];
      cornerMove[c * 10 + k] = permRank(nc);
    }
  }
  for (let u = 0; u < 40320; u++) {
    const perm = permUnrank(u, 8);
    const ep = perm.concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) {
      const M = MOVE[P2MOVES[k]], ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[M.ep[to]];
      udMove[u * 10 + k] = permRank(ne.slice(0, 8));
    }
  }
  for (let s = 0; s < 24; s++) {
    const perm = permUnrank(s, 4).map((v) => v + 8);
    const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(perm);
    for (let k = 0; k < 10; k++) {
      const M = MOVE[P2MOVES[k]], ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[M.ep[to]];
      spMove[s * 10 + k] = permRank(ne.slice(8).map((v) => v - 8));
    }
  }
  for (let c = 0; c < 40320; c++) {
    const cp = permUnrank(c, 8);
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m], nc = new Array(8);
      for (let to = 0; to < 8; to++) nc[to] = cp[M.cp[to]];
      cornerMove18[c * 18 + m] = permRank(nc);
    }
  }
  for (let s = 0; s < 11880; s++) {
    const posRank = (s / 24) | 0, perm = permUnrank(s % 24, 4);
    const pos = new Array(4);
    let r = posRank;
    for (let k = 4; k >= 1; k--) {
      let p = k - 1;
      while (Cnk(p + 1, k) <= r) p++;
      pos[k - 1] = p;
      r -= Cnk(p, k);
    }
    const ep = new Array(12);
    let si = 0, ui = 0;
    for (let p = 0; p < 12; p++) ep[p] = pos.includes(p) ? 8 + perm[si++] : (ui++);
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m], ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[M.ep[to]];
      sliceArrMove[s * 18 + m] = sliceArrOf(ne);
    }
  }
}

// Pruning tables by BFS over product coordinates.
function bfsPrune(sizeA, sizeB, moveA, nMovesA, moveB, goalA, goalB) {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  const start = goalA * sizeB + goalB;
  dist[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const d = dist[cur] + 1;
    const aBase = a * nMovesA, bBase = b * nMovesA;
    for (let m = 0; m < nMovesA; m++) {
      const nidx = moveA[aBase + m] * sizeB + moveB[bBase + m];
      if (dist[nidx] === 255) { dist[nidx] = d; queue[tail++] = nidx; }
    }
  }
  return dist;
}
let pruneTS, pruneFS, pruneCS, pruneUS, cornerDist2, sliceArrDist2, cornerDist18;
const cornerProxyMove = new Uint8Array(40320 * 18);
const sliceArrProxyMove = new Uint8Array(11880 * 18);
function bfsPhase2Dist(size, nextOf, goal) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[goal] = 0;
  queue[tail++] = goal;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    for (let k = 0; k < 10; k++) {
      const nidx = nextOf(cur, k);
      if (dist[nidx] === 255) { dist[nidx] = d; queue[tail++] = nidx; }
    }
  }
  return dist;
}
function buildPruning() {
  pruneTS = bfsPrune(2187, 495, twistMove, 18, sliceMove, 0, SLICE_GOAL);
  pruneFS = bfsPrune(2048, 495, flipMove, 18, sliceMove, 0, SLICE_GOAL);
  pruneCS = bfsPrune(40320, 24, cornerMove, 10, spMove, 0, 0);
  pruneUS = bfsPrune(40320, 24, udMove, 10, spMove, 0, 0);
  // Ordering proxies for phase 1: how far the corner permutation is from
  // solved under phase-2 moves, and how far the slice-edge arrangement is
  // from home under any moves (phase-2 moves alone never move a slice
  // edge into or out of the slice positions, so that distance is taken
  // over all 18 moves). Both are folded into per-move tables.
  cornerDist2 = bfsPhase2Dist(40320, (c, k) => cornerMove[c * 10 + k], 0);
  sliceArrDist2 = bfsDist18(11880, sliceArrMove, SLICEARR_GOAL);
  cornerDist18 = bfsDist18(40320, cornerMove18, 0);
  for (let c = 0; c < 40320; c++) for (let m = 0; m < 18; m++) cornerProxyMove[c * 18 + m] = cornerDist2[cornerMove18[c * 18 + m]];
  for (let s = 0; s < 11880; s++) for (let m = 0; m < 18; m++) sliceArrProxyMove[s * 18 + m] = sliceArrDist2[sliceArrMove[s * 18 + m]];
}
function bfsDist18(size, moveTab, goal) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[goal] = 0;
  queue[tail++] = goal;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    for (let m = 0; m < 18; m++) {
      const nidx = moveTab[cur * 18 + m];
      if (dist[nidx] === 255) { dist[nidx] = d; queue[tail++] = nidx; }
    }
  }
  return dist;
}
const h1Of = (t, f, s) => Math.max(pruneTS[t * 495 + s], pruneFS[f * 495 + s]);
const h2Of = (c, u, s) => Math.max(pruneCS[c * 24 + s], pruneUS[u * 24 + s]);

// ---------------------------------------------------------------------------
// Search. Move pruning: never turn the same face twice in a row, and of two
// opposite faces only in the order U before D, R before L, F before B
// (opposite turns commute, and X Y X merges to Y X2, so no shortest
// solution is lost).
// ---------------------------------------------------------------------------
function moveAllowed(face, prevFace) {
  if (prevFace < 0) return true;
  if (face === prevFace) return false;
  if (face % 3 === prevFace % 3 && prevFace >= 3 && face < 3) return false;
  return true;
}

// Phase 2 bounded search: find any phase-2 solution of length <= limit,
// or null. Moves are tried in order of increasing child lower bound, which
// reaches a solution quickly; the caller tightens the limit and retries.
// budget is {n} nodes remaining; sets budget.hit when exhausted.
const P2BUF = [];
for (let d = 0; d < 32; d++) P2BUF.push({ h: new Int8Array(10), k: new Uint8Array(10), c: new Uint16Array(10), u: new Uint16Array(10), s: new Uint8Array(10), face: new Uint8Array(10) });
function solvePhase2(c0, u0, s0, limit, budget) {
  if (h2Of(c0, u0, s0) > limit) return null;
  const path = [];
  let found = false;
  const dfs = (c, u, s, depth, prevFace) => {
    if (found) return;
    if (--budget.n < 0) { budget.hit = true; return; }
    if (c === 0 && u === 0 && s === 0) { found = true; return; }
    if (depth + h2Of(c, u, s) > limit) return;
    const buf = P2BUF[depth];
    let n = 0;
    for (let k = 0; k < 10; k++) {
      const m = P2MOVES[k];
      const face = (m / 3) | 0;
      if (!moveAllowed(face, prevFace)) continue;
      const nc = cornerMove[c * 10 + k], nu = udMove[u * 10 + k], ns = spMove[s * 10 + k];
      buf.h[n] = h2Of(nc, nu, ns); buf.k[n] = k; buf.c[n] = nc; buf.u[n] = nu; buf.s[n] = ns; buf.face[n] = face;
      n++;
    }
    // Insertion sort by (h, k): at most 10 children, no allocation.
    for (let i = 1; i < n; i++) {
      const h = buf.h[i], k = buf.k[i], c2 = buf.c[i], u2 = buf.u[i], s2 = buf.s[i], f2 = buf.face[i];
      let j = i - 1;
      while (j >= 0 && (buf.h[j] > h || (buf.h[j] === h && buf.k[j] > k))) {
        buf.h[j + 1] = buf.h[j]; buf.k[j + 1] = buf.k[j]; buf.c[j + 1] = buf.c[j]; buf.u[j + 1] = buf.u[j]; buf.s[j + 1] = buf.s[j]; buf.face[j + 1] = buf.face[j];
        j--;
      }
      buf.h[j + 1] = h; buf.k[j + 1] = k; buf.c[j + 1] = c2; buf.u[j + 1] = u2; buf.s[j + 1] = s2; buf.face[j + 1] = f2;
    }
    for (let i = 0; i < n; i++) {
      if (depth + 1 + buf.h[i] > limit) continue;
      path.push(P2MOVES[buf.k[i]]);
      dfs(buf.c[i], buf.u[i], buf.s[i], depth + 1, buf.face[i]);
      if (found) return;
      path.pop();
      if (budget.hit) return;
    }
  };
  dfs(c0, u0, s0, 0, -1);
  return found ? path.slice() : null;
}

// Merge redundant neighbours in a move sequence without changing its
// effect: same-face turns combine (exponents add mod 4), and X Y X with Y
// opposite X becomes Y followed by the combined X turns (opposite faces
// commute). Applied at the phase boundary, where the two searches meet.
function normalize(moves) {
  let seq = moves.slice();
  for (;;) {
    let changed = false;
    const out = [];
    for (const m of seq) {
      const face = (m / 3) | 0, exp = (m % 3) + 1;
      if (out.length > 0 && ((out[out.length - 1] / 3) | 0) === face) {
        const prevExp = (out[out.length - 1] % 3) + 1;
        const e = (prevExp + exp) % 4;
        out.pop();
        if (e !== 0) out.push(face * 3 + (e - 1));
        changed = true;
      } else out.push(m);
    }
    seq = out;
    for (let i = 0; i + 2 < seq.length; i++) {
      const f0 = (seq[i] / 3) | 0, f1 = (seq[i + 1] / 3) | 0, f2 = (seq[i + 2] / 3) | 0;
      if (f0 === f2 && f1 % 3 === f0 % 3 && f1 !== f0) {
        const e = ((seq[i] % 3) + 1 + (seq[i + 2] % 3) + 1) % 4;
        const merged = e === 0 ? [] : [f0 * 3 + (e - 1)];
        seq = seq.slice(0, i).concat([seq[i + 1]], merged, seq.slice(i + 3));
        changed = true;
        break;
      }
    }
    if (!changed) return seq;
  }
}

// Enumerate phase-1 solutions of exactly depth d1, scoring each by its
// phase-2 lower bound. Children are tried in order of increasing phase-1
// bound, so promising candidates appear early when the node budget cuts
// the enumeration short. Returns the best `keep` candidates by phase-2
// bound (ties broken by move sequence, so the order is deterministic).
const P1BUF = [];
for (let d = 0; d < 32; d++) P1BUF.push({ key: new Uint16Array(18), pack: new Uint32Array(18), pack2: new Uint32Array(18) });
const MID_A = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
const MID_B = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
function midCoords(cube, path) {
  let cur = MID_A, nxt = MID_B;
  for (let i = 0; i < 8; i++) { cur.cp[i] = cube.cp[i]; cur.co[i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { cur.ep[i] = cube.ep[i]; cur.eo[i] = cube.eo[i]; }
  for (const m of path) {
    const M = MOVE[m];
    for (let to = 0; to < 8; to++) { const f = M.cp[to]; nxt.cp[to] = cur.cp[f]; nxt.co[to] = (cur.co[f] + M.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const f = M.ep[to]; nxt.ep[to] = cur.ep[f]; nxt.eo[to] = (cur.eo[f] + M.eo[to]) % 2; }
    const tmp = cur; cur = nxt; nxt = tmp;
  }
  return cur;
}
function enumeratePhase1(cube, t0, f0, s0, d1, keep, budget, boundLen) {
  const out = [];
  const rawCap = keep === 1 ? 1 : 2000;
  const path = [];
  const dfs = (t, f, s, c, sa, depth, prevFace) => {
    if (budget.hit || out.length >= rawCap) return;
    if (--budget.n < 0) { budget.hit = true; return; }
    if (depth === d1) {
      if (t === 0 && f === 0 && s === SLICE_GOAL) {
        const mid = midCoords(cube, path);
        const cc = cornerOf(mid.cp), u = udEdgeOf(mid.ep), sp = slicePermOf(mid.ep);
        out.push({ cand: path.slice(), c: cc, u, sp, h2: h2Of(cc, u, sp), key: path.join(',') });
      }
      return;
    }
    if (depth + h1Of(t, f, s) > d1) return;
    if (t === 0 && f === 0 && s === SLICE_GOAL) return; // reached early: shorter d1 covers it
    // The total length is at least depth plus the 18-move distance of the
    // corner permutation or the slice arrangement: phase 2 must solve
    // both, and each remaining move drops either distance by at most one.
    if (depth + Math.max(cornerDist18[c], sliceArrDist2[sa]) >= boundLen) return;
    const buf = P1BUF[depth];
    let n = 0;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (!moveAllowed(face, prevFace)) continue;
      const nt = twistMove[t * 18 + m], nf = flipMove[f * 18 + m], ns = sliceMove[s * 18 + m];
      const ha = pruneTS[nt * 495 + ns], hb = pruneFS[nf * 495 + ns];
      const h = ha > hb ? ha : hb;
      if (depth + 1 + h > d1) continue;
      const nc = cornerMove18[c * 18 + m], nsa = sliceArrMove[sa * 18 + m];
      const proxy = cornerProxyMove[c * 18 + m] + sliceArrProxyMove[sa * 18 + m];
      buf.key[n] = (h << 10) | (proxy << 5) | m;
      buf.pack[n] = (nt | (nf << 12) | (ns << 23)) >>> 0;
      buf.pack2[n] = (nc | (nsa << 16)) >>> 0;
      n++;
    }
    // Order children at shallow depths, where the choice steers the dive;
    // at the deepest levels every child is explored anyway, so skip it.
    if (depth < d1 - 2) {
      for (let i = 1; i < n; i++) {
        const key = buf.key[i], pack = buf.pack[i], pack2 = buf.pack2[i];
        let j = i - 1;
        while (j >= 0 && buf.key[j] > key) { buf.key[j + 1] = buf.key[j]; buf.pack[j + 1] = buf.pack[j]; buf.pack2[j + 1] = buf.pack2[j]; j--; }
        buf.key[j + 1] = key; buf.pack[j + 1] = pack; buf.pack2[j + 1] = pack2;
      }
    }
    for (let i = 0; i < n; i++) {
      const m = buf.key[i] & 31, pack = buf.pack[i], pack2 = buf.pack2[i];
      path.push(m);
      dfs(pack & 4095, (pack >>> 12) & 2047, pack >>> 23, pack2 & 65535, pack2 >>> 16, depth + 1, (m / 3) | 0);
      path.pop();
      if (budget.hit || out.length >= rawCap) return;
    }
  };
  dfs(t0, f0, s0, cornerOf(cube.cp), sliceArrOf(cube.ep), 0, -1);
  out.sort((a, b) => (a.h2 - b.h2) || (a.key < b.key ? -1 : 1));
  return out.slice(0, keep);
}

// First phase-1 solution at the smallest feasible depth, then phase 2
// tightened to optimal. This always succeeds and bounds the search.
function solvePlain(cube) {
  const t = twistOf(cube.co), f = flipOf(cube.eo), s = sliceOf(cube.ep);
  const h1 = h1Of(t, f, s);
  for (let d1 = h1; d1 <= 14; d1++) {
    const cands = enumeratePhase1(cube, t, f, s, d1, 1, { n: 4000000, hit: false }, Infinity);
    if (cands.length === 0) continue;
    const it = cands[0];
    let limit = 30, best2 = null;
    const budget = { n: 1000000, hit: false };
    for (;;) {
      const p2 = solvePhase2(it.c, it.u, it.sp, limit, budget);
      if (p2 === null) break;
      best2 = p2;
      limit = p2.length - 1;
      if (limit < it.h2 || budget.hit) break;
    }
    if (best2 !== null) return normalize(it.cand.concat(best2));
  }
  return null;
}

// Improvement pass for one view of the cube: phase-1 depths from the lower
// bound upward, candidates ranked by phase-2 bound, phase 2 searched under
// a shrinking total bound. Returns the best solution shorter than
// boundLen, or null. Budgets are per-depth node counts.
const P1_BUDGETS = [220000, 220000, 190000, 160000, 0, 0, 0, 0];
const P1_BUDGETS2 = [0, 0, 0, 0, 270000, 340000, 400000, 400000];
function improve(cube, boundLen, p1Scale, p2PerDepth, p2PerCand, budgets, minOff) {
  const t = twistOf(cube.co), f = flipOf(cube.eo), s = sliceOf(cube.ep);
  const h1 = h1Of(t, f, s);
  let best = null;
  const maxOff = boundLen >= 19 ? 7 : boundLen >= 18 ? 5 : 4;
  for (let d1 = h1 + minOff; d1 <= Math.min(h1 + maxOff, boundLen - 1); d1++) {
    const p1n = Math.floor(budgets[d1 - h1] * p1Scale);
    const cands = enumeratePhase1(cube, t, f, s, d1, 240, { n: p1n, hit: false }, boundLen);
    const p2Budget = { n: p2PerDepth, hit: false };
    for (const it of cands) {
      if (d1 + it.h2 >= boundLen) continue;
      if (p2Budget.hit) break;
      const candBudget = { n: Math.min(p2PerCand, p2Budget.n), hit: false };
      let limit = boundLen - d1 - 1;
      while (limit >= it.h2 && !candBudget.hit) {
        const p2 = solvePhase2(it.c, it.u, it.sp, limit, candBudget);
        if (p2 === null) break;
        const total = normalize(it.cand.concat(p2));
        if (total.length < boundLen) {
          boundLen = total.length;
          best = total;
        }
        limit = boundLen - d1 - 1;
      }
      p2Budget.n -= (Math.min(p2PerCand, p2Budget.n) - candBudget.n);
      if (candBudget.hit && p2Budget.n <= 0) p2Budget.hit = true;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Views: the same cube conjugated by whole-cube rotations (which move the
// phase-1 axis to the FB or RL axis) and/or inverted. Each view gives the
// two-phase search a different decomposition; lengths are preserved, so
// the shortest solution over all views wins. Rotations act on facelets:
// a sticker at position p with normal n moves to (R p, R n) and its letter
// is renamed by R on faces, keeping centres canonical.
// ---------------------------------------------------------------------------
const FPOS = new Array(54), FNORM = new Array(54);
for (let i = 0; i < 8; i++) for (let k = 0; k < 3; k++) { FPOS[CFACE[i][k]] = CPOS[i]; FNORM[CFACE[i][k]] = CSLOTS[i][k]; }
for (let i = 0; i < 12; i++) for (let k = 0; k < 2; k++) { FPOS[EFACE[i][k]] = EPOS[i]; FNORM[EFACE[i][k]] = ESLOTS[i][k]; }
for (let f = 0; f < 6; f++) { FPOS[9 * f + 4] = dirOfFace(f); FNORM[9 * f + 4] = dirOfFace(f); }

const ROT_X = { apply: (v) => [v[0], v[2], -v[1]], inv: (v) => [v[0], -v[2], v[1]] };
const ROT_Z = { apply: (v) => [-v[1], v[0], v[2]], inv: (v) => [v[1], -v[0], v[2]] };
function rotateString(s, R) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const j = faceletIndex(faceOfDir(R.apply(FNORM[i])), R.apply(FPOS[i]));
    out[j] = FACES[faceOfDir(R.apply(dirOfFace(FACES.indexOf(s[i]))))];
  }
  return out.join('');
}
function unrotateMoves(moves, R) {
  return moves.map((m) => faceOfDir(R.inv(dirOfFace((m / 3) | 0))) * 3 + (m % 3));
}
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) cp[c.cp[i]] = i;
  for (let to = 0; to < 8; to++) co[to] = (3 - c.co[cp[to]]) % 3;
  for (let i = 0; i < 12; i++) ep[c.ep[i]] = i;
  for (let to = 0; to < 12; to++) eo[to] = c.eo[ep[to]];
  return { cp, co, ep, eo };
}
function invertMoves(moves) {
  return moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3)));
}

// Two passes over the whole set. Pass 1 solves every cube with moderate
// budgets and writes its answer; pass 2 spends deeper budgets on the
// phase-1 depths that occasionally hold a much shorter solution and
// rewrites answers it improves. Every budget is a node count, so the
// result is identical on any machine; the pass structure only means a
// slow machine still holds a valid answer for every cube early.
function runViews(facelets, cube, state, budgets, minOff, withPlain) {
  const consider = (viewCube, mapBack, p1Scale) => {
    if (state.bestLen <= 14) return;
    if (withPlain) {
      const plain = solvePlain(viewCube);
      if (plain !== null && plain.length < state.bestLen) {
        const mapped = mapBack(plain);
        if (isSolved(applyMoves(cube, mapped))) { state.best = mapped; state.bestLen = mapped.length; }
      }
      if (state.bestLen <= 14) return;
    }
    const imp = improve(viewCube, state.bestLen, p1Scale, 2500000, 400000, budgets, minOff);
    if (imp !== null && imp.length < state.bestLen) {
      const mapped = mapBack(imp);
      if (isSolved(applyMoves(cube, mapped))) { state.best = mapped; state.bestLen = mapped.length; }
    }
  };
  consider(cube, (m) => m, 1);
  const rotX = parseCube(rotateString(facelets, ROT_X));
  const rotZ = parseCube(rotateString(facelets, ROT_Z));
  if (rotX !== null) consider(rotX, (m) => unrotateMoves(m, ROT_X), 0.8);
  if (rotZ !== null) consider(rotZ, (m) => unrotateMoves(m, ROT_Z), 0.8);
  consider(invertCube(cube), invertMoves, 0.8);
  if (rotX !== null) consider(invertCube(rotX), (m) => unrotateMoves(invertMoves(m), ROT_X), 0.65);
  if (rotZ !== null) consider(invertCube(rotZ), (m) => unrotateMoves(invertMoves(m), ROT_Z), 0.65);
}
function solvePass1(facelets, cube) {
  if (isSolved(cube)) return [];
  const plain = solvePlain(cube);
  if (plain === null) return null;
  const state = { best: plain, bestLen: plain.length };
  runViews(facelets, cube, state, P1_BUDGETS, 0, true);
  // Safety net: only return solutions verified against the cubie model.
  if (!isSolved(applyMoves(cube, state.best))) {
    return isSolved(applyMoves(cube, plain)) ? plain : null;
  }
  return state.best;
}
function solvePass2(facelets, cube, best) {
  if (best === null || best.length <= 14) return best;
  const state = { best, bestLen: best.length };
  runViews(facelets, cube, state, P1_BUDGETS2, 4, false);
  return isSolved(applyMoves(cube, state.best)) ? state.best : best;
}

// ---------------------------------------------------------------------------
buildMoveTables();
buildPruning();
const entries = [];
for (const id of readdirSync(IN_DIR).sort()) {
  let facelets = null, cube = null, moves = [];
  try {
    facelets = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim();
    cube = parseCube(facelets);
    if (cube !== null) {
      const sol = solvePass1(facelets, cube);
      if (sol !== null) moves = sol;
    }
  } catch {
    moves = [];
  }
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  entries.push({ id, facelets, cube, moves });
}
for (const e of entries) {
  if (e.cube === null || e.facelets === null) continue;
  try {
    const improved = solvePass2(e.facelets, e.cube, e.moves);
    if (improved !== null && improved.length < e.moves.length) {
      writeFileSync(join(OUT_DIR, e.id, 'solution.txt'), improved.map(moveName).join(' ') + '\n');
      e.moves = improved;
    }
  } catch {
    // Keep the pass-1 answer already on disk.
  }
}
