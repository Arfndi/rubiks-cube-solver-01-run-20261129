import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const GLOBAL_NODE_BUDGET = 100000000;
const CHUNK_NODES = 300000;
const PHASE2_CANDIDATE_CAP = 260000;
const MAX_PHASE1_OFFSET = 9;

const CORNER_POS = [
  [1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1],
  [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]
];
const EDGE_POS = [
  [1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1],
  [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1],
  [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]
];

function key3(v) { return v[0] + ',' + v[1] + ',' + v[2]; }
function eq3(a, b) { return a[0] === b[0] && a[1] === b[1] && a[2] === b[2]; }
function normalFace(n) {
  if (n[1] === 1) return 'U';
  if (n[1] === -1) return 'D';
  if (n[0] === 1) return 'R';
  if (n[0] === -1) return 'L';
  if (n[2] === 1) return 'F';
  return 'B';
}
function faceletIndex(pos, normal) {
  const f = normalFace(normal);
  const fi = FACES.indexOf(f);
  const x = pos[0], y = pos[1], z = pos[2];
  let row, col;
  if (f === 'U') { row = z + 1; col = x + 1; }
  else if (f === 'D') { row = 1 - z; col = x + 1; }
  else if (f === 'F') { row = 1 - y; col = x + 1; }
  else if (f === 'B') { row = 1 - y; col = 1 - x; }
  else if (f === 'R') { row = 1 - y; col = 1 - z; }
  else { row = 1 - y; col = z + 1; }
  return fi * 9 + row * 3 + col;
}
function cornerNormals(pos) {
  const yn = [0, pos[1], 0], xn = [pos[0], 0, 0], zn = [0, 0, pos[2]];
  return pos[0] * pos[1] * pos[2] > 0 ? [yn, xn, zn] : [yn, zn, xn];
}
function edgeNormals(pos) {
  if (pos[1] !== 0) {
    const side = pos[0] !== 0 ? [pos[0], 0, 0] : [0, 0, pos[2]];
    return [[0, pos[1], 0], side];
  }
  return [[0, 0, pos[2]], [pos[0], 0, 0]];
}
const CORNER_FACELETS = CORNER_POS.map(p => cornerNormals(p).map(n => faceletIndex(p, n)));
const EDGE_FACELETS = EDGE_POS.map(p => edgeNormals(p).map(n => faceletIndex(p, n)));
const CORNER_COLORS = CORNER_POS.map(p => cornerNormals(p).map(normalFace).join(''));
const EDGE_COLORS = EDGE_POS.map(p => edgeNormals(p).map(normalFace).join(''));

function rotVec(face, v) {
  const x = v[0], y = v[1], z = v[2];
  if (face === 0) return [-z, y, x];
  if (face === 3) return [z, y, -x];
  if (face === 1) return [x, z, -y];
  if (face === 4) return [x, -z, y];
  if (face === 2) return [y, -x, z];
  return [-y, x, z];
}
function inLayer(face, pos) {
  if (face === 0) return pos[1] === 1;
  if (face === 3) return pos[1] === -1;
  if (face === 1) return pos[0] === 1;
  if (face === 4) return pos[0] === -1;
  if (face === 2) return pos[2] === 1;
  return pos[2] === -1;
}
function buildBasic(face) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const cIndex = new Map(CORNER_POS.map((p, i) => [key3(p), i]));
  const eIndex = new Map(EDGE_POS.map((p, i) => [key3(p), i]));
  for (let p = 0; p < 8; p++) {
    if (!inLayer(face, CORNER_POS[p])) { cp[p] = p; co[p] = 0; continue; }
    const srcPos = CORNER_POS.find(q => eq3(rotVec(face, q), CORNER_POS[p]));
    const s = cIndex.get(key3(srcPos));
    cp[p] = s;
    const prim = rotVec(face, [0, srcPos[1], 0]);
    co[p] = cornerNormals(CORNER_POS[p]).findIndex(n => eq3(n, prim));
  }
  for (let p = 0; p < 12; p++) {
    if (!inLayer(face, EDGE_POS[p])) { ep[p] = p; eo[p] = 0; continue; }
    const srcPos = EDGE_POS.find(q => eq3(rotVec(face, q), EDGE_POS[p]));
    const s = eIndex.get(key3(srcPos));
    ep[p] = s;
    const primHome = srcPos[1] !== 0 ? [0, srcPos[1], 0] : [0, 0, srcPos[2]];
    const prim = rotVec(face, primHome);
    eo[p] = eq3(prim, edgeNormals(EDGE_POS[p])[0]) ? 0 : 1;
  }
  return { cp, co, ep, eo };
}
const BASIC = [0, 1, 2, 3, 4, 5].map(buildBasic);
function identityState() {
  return { cp: [0,1,2,3,4,5,6,7], co: [0,0,0,0,0,0,0,0], ep: [0,1,2,3,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] };
}
function multiply(st, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const s = m.cp[i]; cp[i] = st.cp[s]; co[i] = (st.co[s] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = m.ep[i]; ep[i] = st.ep[s]; eo[i] = st.eo[s] ^ m.eo[i]; }
  return { cp, co, ep, eo };
}
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = identityState();
  for (let p = 0; p < 3; p++) {
    cur = multiply(cur, BASIC[f]);
    MOVES.push({ cp: cur.cp, co: cur.co, ep: cur.ep, eo: cur.eo, face: f, power: p });
  }
}
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
function isSolved(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}
function applyMoves(st, moves) {
  let cur = st;
  for (const m of moves) cur = multiply(cur, MOVES[m]);
  return cur;
}
function inverseState(st) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[st.cp[i]] = i; co[st.cp[i]] = (3 - st.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[st.ep[i]] = i; eo[st.ep[i]] = st.eo[i]; }
  return { cp, co, ep, eo };
}
function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELETS[i][(n + st.co[i]) % 3]] = CORNER_COLORS[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELETS[i][(n + st.eo[i]) % 2]] = EDGE_COLORS[st.ep[i]][n];
  return out.join('');
}
function parseFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const st = identityState();
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELETS[i][ori]] !== 'U' && s[CORNER_FACELETS[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const cols = s[CORNER_FACELETS[i][ori]] + s[CORNER_FACELETS[i][(ori + 1) % 3]] + s[CORNER_FACELETS[i][(ori + 2) % 3]];
    const j = CORNER_COLORS.indexOf(cols);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); st.cp[i] = j; st.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELETS[i][0]], b = s[EDGE_FACELETS[i][1]];
    let j = EDGE_COLORS.indexOf(a + b), o = 0;
    if (j < 0) { j = EDGE_COLORS.indexOf(b + a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); st.ep[i] = j; st.eo[i] = o;
  }
  return toFacelets(st) === s ? st : null;
}

const C = [];
for (let n = 0; n <= 12; n++) { C.push(new Array(13).fill(0)); C[n][0] = 1; for (let k = 1; k <= n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k]; }
function twistEncode(co) { let t = 0, m = 1; for (let i = 0; i < 7; i++) { t += co[i] * m; m *= 3; } return t; }
function twistDecode(t) { const co = new Array(8); let sum = 0; for (let i = 0; i < 7; i++) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; } co[7] = (3 - (sum % 3)) % 3; return co; }
function flipEncode(eo) { let f = 0; for (let i = 0; i < 11; i++) f |= eo[i] << i; return f; }
function flipDecode(f) { const eo = new Array(12); let par = 0; for (let i = 0; i < 11; i++) { eo[i] = (f >> i) & 1; par ^= eo[i]; } eo[11] = par; return eo; }
function sliceEncode(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return C[pos[0]][1] + C[pos[1]][2] + C[pos[2]][3] + C[pos[3]][4];
}
function sliceDecode(rank) {
  const pos = [0, 0, 0, 0];
  let r = rank;
  for (let k = 4; k >= 1; k--) {
    let n = k - 1;
    while (C[n + 1][k] <= r) n++;
    pos[k - 1] = n;
    r -= C[n][k];
  }
  return pos;
}
const SLICE_GOAL = 494;
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function popcount(x) {
  x -= (x >> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >> 2) & 0x33333333);
  return (((x + (x >> 4)) & 0x0f0f0f0f) * 0x01010101) >> 24;
}
function permRank(p) {
  const n = p.length;
  let mask = (1 << n) - 1;
  let rank = 0;
  for (let i = 0; i < n; i++) {
    const v = p[i];
    rank += popcount(mask & ((1 << v) - 1)) * FACT[n - 1 - i];
    mask &= ~(1 << v);
  }
  return rank;
}
function permUnrank(rank, n) {
  const avail = new Array(n);
  for (let i = 0; i < n; i++) avail[i] = i;
  const out = new Array(n);
  let r = rank, left = n;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (r / f) | 0;
    r -= idx * f;
    out[i] = avail[idx];
    for (let j = idx; j + 1 < left; j++) avail[j] = avail[j + 1];
    left--;
  }
  return out;
}

const twistMove = new Int32Array(2187 * 18);
const flipMove = new Int32Array(2048 * 18);
const sliceMove = new Int32Array(495 * 18);
const cornerMove = new Int32Array(40320 * 18);
const udEdgeMove = new Int32Array(40320 * 10);
const slicePermMove = new Int32Array(24 * 10);

for (let t = 0; t < 2187; t++) {
  const co = twistDecode(t);
  for (let m = 0; m < 18; m++) {
    const mv = MOVES[m], nco = new Array(8);
    for (let i = 0; i < 8; i++) nco[i] = (co[mv.cp[i]] + mv.co[i]) % 3;
    twistMove[t * 18 + m] = twistEncode(nco);
  }
}
for (let f = 0; f < 2048; f++) {
  const eo = flipDecode(f);
  for (let m = 0; m < 18; m++) {
    const mv = MOVES[m], neo = new Array(12);
    for (let i = 0; i < 12; i++) neo[i] = eo[mv.ep[i]] ^ mv.eo[i];
    flipMove[f * 18 + m] = flipEncode(neo);
  }
}
for (let s = 0; s < 495; s++) {
  const pos = sliceDecode(s);
  const ep = new Array(12).fill(-1);
  pos.forEach((p, i) => { ep[p] = 8 + i; });
  let nxt = 0;
  for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = nxt++;
  for (let m = 0; m < 18; m++) {
    const mv = MOVES[m], nep = new Array(12);
    for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
    sliceMove[s * 18 + m] = sliceEncode(nep);
  }
}
for (let r = 0; r < 40320; r++) {
  const cp = permUnrank(r, 8);
  for (let m = 0; m < 18; m++) {
    const mv = MOVES[m], ncp = new Array(8);
    for (let i = 0; i < 8; i++) ncp[i] = cp[mv.cp[i]];
    cornerMove[r * 18 + m] = permRank(ncp);
  }
}
for (let r = 0; r < 40320; r++) {
  const perm = permUnrank(r, 8);
  const ep = perm.concat([8, 9, 10, 11]);
  for (let k = 0; k < 10; k++) {
    const mv = MOVES[PHASE2_MOVES[k]], nep = new Array(12);
    for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
    udEdgeMove[r * 10 + k] = permRank(nep.slice(0, 8));
  }
}
for (let r = 0; r < 24; r++) {
  const perm = permUnrank(r, 4);
  const ep = [0,1,2,3,4,5,6,7].concat(perm.map(x => x + 8));
  for (let k = 0; k < 10; k++) {
    const mv = MOVES[PHASE2_MOVES[k]], nep = new Array(12);
    for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
    slicePermMove[r * 10 + k] = permRank(nep.slice(8).map(x => x - 8));
  }
}

function bfsPair(sizeA, sizeB, moveA, strideA, moveB, strideB, moves, goalA, goalB) {
  const dist = new Int16Array(sizeA * sizeB).fill(-1);
  const q = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const start = goalA * sizeB + goalB;
  dist[start] = 0; q[tail++] = start;
  while (head < tail) {
    const cur = q[head++];
    const a = (cur / sizeB) | 0, b = cur - a * sizeB;
    const d = dist[cur] + 1;
    for (const m of moves) {
      const na = moveA[a * strideA + m], nb = moveB[b * strideB + m];
      const ni = na * sizeB + nb;
      if (dist[ni] < 0) { dist[ni] = d; q[tail++] = ni; }
    }
  }
  return dist;
}
function bfsSingle(size, move, stride, moves, goal) {
  const dist = new Int16Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[goal] = 0; q[tail++] = goal;
  while (head < tail) {
    const cur = q[head++];
    const d = dist[cur] + 1;
    for (const m of moves) {
      const ni = move[cur * stride + m];
      if (dist[ni] < 0) { dist[ni] = d; q[tail++] = ni; }
    }
  }
  return dist;
}
const ALL_MOVES = Array.from({ length: 18 }, (_, i) => i);
const P2_INDEX = Array.from({ length: 10 }, (_, i) => i);
const twistSliceDist = bfsPair(2187, 495, twistMove, 18, sliceMove, 18, ALL_MOVES, 0, SLICE_GOAL);
const flipSliceDist = bfsPair(2048, 495, flipMove, 18, sliceMove, 18, ALL_MOVES, 0, SLICE_GOAL);
const flipTwistDist = bfsPair(2048, 2187, flipMove, 18, twistMove, 18, ALL_MOVES, 0, 0);
const corner18Dist = bfsSingle(40320, cornerMove, 18, ALL_MOVES, 0);
const cornerP2Dist = bfsSingle(40320, cornerMove, 18, PHASE2_MOVES, 0);
function bfsCornerSlice() {
  const dist = new Int16Array(40320 * 24).fill(-1);
  const q = new Int32Array(40320 * 24);
  let head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const cur = q[head++];
    const cp = (cur / 24) | 0, sp = cur - cp * 24;
    const d = dist[cur] + 1;
    for (let k = 0; k < 10; k++) {
      const ni = cornerMove[cp * 18 + PHASE2_MOVES[k]] * 24 + slicePermMove[sp * 10 + k];
      if (dist[ni] < 0) { dist[ni] = d; q[tail++] = ni; }
    }
  }
  return dist;
}
const cornerSliceDist = bfsCornerSlice();
const edgeSliceDist = bfsPair(40320, 24, udEdgeMove, 10, slicePermMove, 10, P2_INDEX, 0, 0);

function h1(twist, flip, slice) {
  let h = twistSliceDist[twist * 495 + slice];
  const b = flipSliceDist[flip * 495 + slice];
  if (b > h) h = b;
  const c = flipTwistDist[flip * 2187 + twist];
  if (c > h) h = c;
  return h;
}
function h2(cp, ep, sp) {
  const a = cornerSliceDist[cp * 24 + sp];
  const b = edgeSliceDist[ep * 24 + sp];
  return a > b ? a : b;
}
function phase2Coords(st) {
  return {
    cp: permRank(st.cp),
    ep: permRank(st.ep.slice(0, 8)),
    sp: permRank(st.ep.slice(8).map(x => x - 8))
  };
}
const scratchA = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
const scratchB = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
function subgroupCoords(st, moves) {
  let cur = scratchA, nxt = scratchB;
  for (let i = 0; i < 8; i++) { cur.cp[i] = st.cp[i]; cur.co[i] = st.co[i]; }
  for (let i = 0; i < 12; i++) { cur.ep[i] = st.ep[i]; cur.eo[i] = st.eo[i]; }
  for (const m of moves) {
    const mv = MOVES[m];
    for (let i = 0; i < 8; i++) { const s = mv.cp[i]; nxt.cp[i] = cur.cp[s]; nxt.co[i] = (cur.co[s] + mv.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { const s = mv.ep[i]; nxt.ep[i] = cur.ep[s]; nxt.eo[i] = cur.eo[s] ^ mv.eo[i]; }
    const tmp = cur; cur = nxt; nxt = tmp;
  }
  const spArr = [cur.ep[8] - 8, cur.ep[9] - 8, cur.ep[10] - 8, cur.ep[11] - 8];
  return { cp: permRank(cur.cp), ep: permRank(cur.ep.slice(0, 8)), sp: permRank(spArr) };
}
function allowedMove(face, lastFace) {
  if (lastFace < 0) return true;
  if (face === lastFace) return false;
  const opp = (face + 3) % 6;
  if (opp === lastFace && face < lastFace) return false;
  return true;
}
function normalize(moves) {
  const stack = [];
  const pushMove = (m) => {
    const face = (m / 3) | 0, pow = m % 3;
    if (stack.length) {
      const top = stack[stack.length - 1], tf = (top / 3) | 0;
      if (tf === face) {
        const np = (top % 3) + pow + 1;
        stack.pop();
        if (np % 4 !== 0) pushMove(face * 3 + (np % 4) - 1);
        return;
      }
      if ((tf + 3) % 6 === face && stack.length >= 2) {
        const second = stack[stack.length - 2], sf = (second / 3) | 0;
        if (sf === face) {
          const np = (second % 3) + pow + 1;
          stack.splice(stack.length - 2, 1);
          if (np % 4 !== 0) pushMove(face * 3 + (np % 4) - 1);
          return;
        }
      }
    }
    stack.push(m);
  };
  for (const m of moves) pushMove(m);
  return stack;
}

const phase2Cache = new Map();
const phase2Fail = new Map();
const phase2ChildData = new Int32Array(64 * 10 * 6);
let phase2Nodes = 0;
function solvePhase2(cp, ep, sp, bound, cap) {
  const key = (cp * 40320 + ep) * 24 + sp;
  const cached = phase2Cache.get(key);
  if (cached) return cached.dist <= bound ? { moves: cached.moves.slice(), exhausted: false } : { moves: null, exhausted: false };
  const failedAt = phase2Fail.get(key);
  if (failedAt !== undefined && bound <= failedAt) return { moves: null, exhausted: false };
  const lb = h2(cp, ep, sp);
  if (lb > bound) { phase2Fail.set(key, bound); return { moves: null, exhausted: false }; }
  let nodes = 0;
  const path = [];
  let exhausted = false;
  function dfs(c, e, s, depth, limit, lastFace) {
    if (exhausted) return false;
    if (++nodes > cap) { exhausted = true; return false; }
    const h = h2(c, e, s);
    if (h === 0) return true;
    if (depth + h > limit) return false;
    const cd = phase2ChildData;
    const base = depth * 60;
    let count = 0;
    for (let k = 0; k < 10; k++) {
      const m = PHASE2_MOVES[k], face = (m / 3) | 0;
      if (!allowedMove(face, lastFace)) continue;
      const nc = cornerMove[c * 18 + m], ne = udEdgeMove[e * 10 + k], ns = slicePermMove[s * 10 + k];
      const o = base + count * 6;
      cd[o] = m; cd[o + 1] = face; cd[o + 2] = nc; cd[o + 3] = ne; cd[o + 4] = ns; cd[o + 5] = h2(nc, ne, ns);
      count++;
    }
    for (let i = 1; i < count; i++) {
      let j = i;
      while (j > 0) {
        const a = base + (j - 1) * 6, b = base + j * 6;
        if (cd[a + 5] < cd[b + 5] || (cd[a + 5] === cd[b + 5] && cd[a] < cd[b])) break;
        for (let t = 0; t < 6; t++) { const tmp = cd[a + t]; cd[a + t] = cd[b + t]; cd[b + t] = tmp; }
        j--;
      }
    }
    for (let i = 0; i < count; i++) {
      const o = base + i * 6;
      if (depth + 1 + cd[o + 5] > limit) continue;
      path.push(cd[o]);
      if (dfs(cd[o + 2], cd[o + 3], cd[o + 4], depth + 1, limit, cd[o + 1])) return true;
      path.pop();
      if (exhausted) return false;
    }
    return false;
  }
  for (let limit = lb; limit <= bound; limit++) {
    path.length = 0;
    if (dfs(cp, ep, sp, 0, limit, -1)) {
      phase2Nodes += nodes;
      const moves = path.slice();
      phase2Cache.set(key, { dist: moves.length, moves });
      return { moves, exhausted: false };
    }
    if (exhausted) break;
  }
  phase2Nodes += nodes;
  if (!exhausted) phase2Fail.set(key, bound);
  return { moves: null, exhausted };
}

function solvePlain(st) {
  const twist0 = twistEncode(st.co), flip0 = flipEncode(st.eo), slice0 = sliceEncode(st.ep), cp0 = permRank(st.cp);
  const minD = h1(twist0, flip0, slice0);
  let best = null;
  const path = [];
  function dfs(twist, flip, slice, cp, depth, limit, lastFace) {
    const h = h1(twist, flip, slice);
    if (depth + h > limit) return false;
    if (h === 0) {
      const sub = applyMoves(st, path);
      const pc = phase2Coords(sub);
      const r = solvePhase2(pc.cp, pc.ep, pc.sp, 24, 400000);
      if (r.moves) {
        const total = normalize(path.concat(r.moves));
        if (!best || total.length < best.length) best = total;
        return true;
      }
      return false;
    }
    if (depth === limit) return false;
    const children = [];
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (!allowedMove(face, lastFace)) continue;
      const nt = twistMove[twist * 18 + m], nf = flipMove[flip * 18 + m], ns = sliceMove[slice * 18 + m], nc = cornerMove[cp * 18 + m];
      const hh = h1(nt, nf, ns);
      if (depth + 1 + hh > limit) continue;
      children.push({ m, face, nt, nf, ns, nc, key: hh * 100 + cornerP2Dist[nc] * 4 + corner18Dist[nc] });
    }
    children.sort((a, b) => a.key - b.key || a.m - b.m);
    for (const ch of children) {
      path.push(ch.m);
      if (dfs(ch.nt, ch.nf, ch.ns, ch.nc, depth + 1, limit, ch.face)) return true;
      path.pop();
    }
    return false;
  }
  for (let limit = minD; limit <= minD + 3 && !best; limit++) dfs(twist0, flip0, slice0, cp0, 0, limit, -1);
  return best;
}

class Phase1Enumerator {
  constructor(st, targetDepth) {
    this.st = st;
    this.target = targetDepth;
    this.done = false;
    this.stack = [];
    const twist = twistEncode(st.co), flip = flipEncode(st.eo), slice = sliceEncode(st.ep), cp = permRank(st.cp);
    this.stack.push(this.makeFrame(twist, flip, slice, cp, 0, -1, -1));
  }
  makeFrame(twist, flip, slice, cp, depth, lastFace, moveIn) {
    const frame = { twist, flip, slice, cp, depth, lastFace, moveIn, childIdx: 0, children: null };
    if (depth < this.target) {
      const children = [];
      for (let m = 0; m < 18; m++) {
        const face = (m / 3) | 0;
        if (!allowedMove(face, lastFace)) continue;
        const nt = twistMove[twist * 18 + m], nf = flipMove[flip * 18 + m], ns = sliceMove[slice * 18 + m], nc = cornerMove[cp * 18 + m];
        const hh = h1(nt, nf, ns);
        if (depth + 1 + hh > this.target) continue;
        children.push({ m, face, nt, nf, ns, nc, hh, key: hh * 100 + cornerP2Dist[nc] * 4 + corner18Dist[nc] });
      }
      children.sort((a, b) => a.key - b.key || a.m - b.m);
      frame.children = children;
    }
    return frame;
  }
  pathMoves() {
    const out = [];
    for (let i = 1; i < this.stack.length; i++) out.push(this.stack[i].moveIn);
    return out;
  }
  step(budget, incumbentLen, onCandidate) {
    let used = 0;
    while (!this.done && used < budget) {
      if (!this.stack.length) { this.done = true; break; }
      const frame = this.stack[this.stack.length - 1];
      used++;
      if (frame.depth === this.target) {
        if (frame.twist === 0 && frame.flip === 0 && frame.slice === SLICE_GOAL) {
          const cand = this.pathMoves();
          const pc = subgroupCoords(this.st, cand);
          const lb = h2(pc.cp, pc.ep, pc.sp);
          if (this.target + lb <= incumbentLen) {
            const before = phase2Nodes;
            const r = solvePhase2(pc.cp, pc.ep, pc.sp, incumbentLen - this.target, PHASE2_CANDIDATE_CAP);
            used += Math.min(phase2Nodes - before, PHASE2_CANDIDATE_CAP);
            if (r.moves) {
              const total = normalize(cand.concat(r.moves));
              if (total.length < incumbentLen && isSolved(applyMoves(this.st, total))) {
                incumbentLen = total.length;
                onCandidate(total);
              }
            }
          }
        }
        this.stack.pop();
        continue;
      }
      if (frame.childIdx < frame.children.length) {
        const ch = frame.children[frame.childIdx++];
        if (frame.depth + 1 + Math.max(ch.hh, corner18Dist[ch.nc]) > incumbentLen && !(ch.nt === 0 && ch.nf === 0 && ch.ns === SLICE_GOAL)) {
          continue;
        }
        this.stack.push(this.makeFrame(ch.nt, ch.nf, ch.ns, ch.nc, frame.depth + 1, ch.face, ch.m));
      } else {
        this.stack.pop();
      }
    }
    if (!this.stack.length) this.done = true;
    return { used, incumbentLen };
  }
}

function rotateFacelets(s, rot) {
  const out = new Array(54);
  const rename = {};
  for (const f of FACES) {
    const n = f === 'U' ? [0,1,0] : f === 'D' ? [0,-1,0] : f === 'R' ? [1,0,0] : f === 'L' ? [-1,0,0] : f === 'F' ? [0,0,1] : [0,0,-1];
    rename[f] = normalFace(rot(n));
  }
  const allPos = [];
  for (const p of CORNER_POS) allPos.push(p);
  for (const p of EDGE_POS) allPos.push(p);
  for (const p of allPos) {
    const normals = [];
    for (let a = 0; a < 3; a++) if (p[a] !== 0) { const n = [0,0,0]; n[a] = p[a]; normals.push(n); }
    for (const n of normals) {
      const from = faceletIndex(p, n);
      const to = faceletIndex(rot(p), rot(n));
      out[to] = rename[s[from]];
    }
  }
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  return out.join('');
}
const VIEW_ROTATIONS = [
  { name: 'id', rot: v => v.slice(), faceMap: [0,1,2,3,4,5] },
  { name: 'y2z', rot: v => [v[0], -v[2], v[1]], faceMap: null },
  { name: 'y2x', rot: v => [v[1], -v[0], v[2]], faceMap: null }
];
for (const view of VIEW_ROTATIONS) {
  if (!view.faceMap) {
    view.faceMap = [];
    for (let f = 0; f < 6; f++) {
      const n = f === 0 ? [0,1,0] : f === 3 ? [0,-1,0] : f === 1 ? [1,0,0] : f === 4 ? [-1,0,0] : f === 2 ? [0,0,1] : [0,0,-1];
      view.faceMap[f] = FACES.indexOf(normalFace(view.rot(n)));
    }
  }
}
function mapViewMovesBack(moves, view) {
  const inv = new Array(6);
  for (let f = 0; f < 6; f++) inv[view.faceMap[f]] = f;
  return moves.map(m => inv[(m / 3) | 0] * 3 + (m % 3));
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i], p = m % 3;
    out.push(((m / 3) | 0) * 3 + (p === 1 ? 1 : 2 - p));
  }
  return out;
}

function buildViews(facelets, st) {
  const views = [];
  for (const rot of VIEW_ROTATIONS) {
    const vf = rotateFacelets(facelets, rot.rot);
    const vst = parseFacelets(vf);
    if (!vst) continue;
    views.push({ st: vst, back: moves => mapViewMovesBack(moves, rot) });
    const ist = inverseState(vst);
    views.push({ st: ist, back: moves => mapViewMovesBack(invertMoves(moves), rot) });
  }
  return views;
}

function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }
function writeSolution(id, moves) {
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), (moves.length ? moves.map(moveName).join(' ') : '') + '\n');
}
function gainFor(len) {
  if (len <= 0) return 0;
  const par = 15;
  const pts = m => 200 + 800 * Math.min(1, par / m) ** 2;
  return pts(len - 1) - pts(len);
}

const ids = readdirSync(IN_DIR).sort();
const cubes = [];
for (const id of ids) {
  let facelets = '';
  try { facelets = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim(); } catch { facelets = ''; }
  const st = parseFacelets(facelets);
  cubes.push({ id, facelets, st, best: [], views: [], enumerators: new Map(), minD: 0 });
}
for (const cube of cubes) {
  if (!cube.st || isSolved(cube.st)) { cube.best = []; writeSolution(cube.id, []); continue; }
  cube.views = buildViews(cube.facelets, cube.st);
  let best = null;
  for (const view of cube.views) {
    const sol = solvePlain(view.st);
    if (!sol) continue;
    const back = normalize(view.back(sol));
    if (isSolved(applyMoves(cube.st, back)) && (!best || back.length < best.length)) best = back;
  }
  cube.best = best ?? [];
  writeSolution(cube.id, cube.best);
}

let budgetLeft = GLOBAL_NODE_BUDGET;
function getEnumerator(cube, viewIdx, offset) {
  const key = viewIdx + ':' + offset;
  let en = cube.enumerators.get(key);
  if (!en) {
    const view = cube.views[viewIdx];
    const minD = h1(twistEncode(view.st.co), flipEncode(view.st.eo), sliceEncode(view.st.ep));
    en = new Phase1Enumerator(view.st, minD + offset);
    cube.enumerators.set(key, en);
  }
  return en;
}
let round = 0;
while (budgetLeft > 0) {
  round++;
  const tasks = [];
  for (const cube of cubes) {
    if (!cube.st || cube.best.length <= 14) continue;
    for (let v = 0; v < cube.views.length; v++) {
      for (let offset = 0; offset <= MAX_PHASE1_OFFSET; offset++) {
        const en = getEnumerator(cube, v, offset);
        if (en.done) continue;
        const viewMin = en.target - offset;
        if (en.target >= cube.best.length) continue;
        const priority = gainFor(cube.best.length) * 1000 + (cube.best.length - viewMin) * 10 - offset * 3 - v;
        tasks.push({ cube, v, offset, en, priority });
        break;
      }
    }
  }
  if (!tasks.length) break;
  tasks.sort((a, b) => b.priority - a.priority);
  let progressed = false;
  for (const task of tasks) {
    if (budgetLeft <= 0) break;
    const chunk = Math.min(CHUNK_NODES, budgetLeft);
    const cube = task.cube;
    const view = cube.views[task.v];
    const viewIncumbent = cube.best.length;
    const res = task.en.step(chunk, viewIncumbent, (viewMoves) => {
      const back = normalize(view.back(viewMoves));
      if (back.length < cube.best.length && isSolved(applyMoves(cube.st, back))) {
        cube.best = back;
        writeSolution(cube.id, back);
      }
    });
    budgetLeft -= Math.max(1, res.used);
    progressed = true;
  }
  if (!progressed) break;
}
for (const cube of cubes) writeSolution(cube.id, cube.best);
