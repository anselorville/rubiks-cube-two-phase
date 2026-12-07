// Rubik's cube solver: Herbert Kociemba's two-phase algorithm, written by hand
// from the algorithm's published description.
//
// Phase 1 drives the cube into the subgroup G1 (all edges and corners oriented
// and the four middle-slice edges inside the slice) using the coordinates
// twist (corner orientation, 2187), flip (edge orientation, 2048) and slice
// (positions of the middle-slice edges, 495), with BFS pruning tables
// twist x slice and flip x slice.
// Phase 2 solves inside G1 with the moves U, U2, U', D, D2, D', R2, L2, F2, B2,
// using the coordinates corner permutation (40320), edge permutation of the
// eight non-slice edges (40320) and slice permutation (24), with BFS pruning
// tables corner x slice and edge x slice.
//
// All tables are computed at runtime from the cubie move definitions, so the
// program ships no lookup data. The search is budgeted by node count only --
// it never reads the clock -- so two runs produce byte-identical output.
// Moves are counted in the half-turn metric: U, U2 and U' each count one.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces in Kociemba order; a move is face * 3 + power (0 quarter, 1 half,
// 2 counter-quarter). A cubie move lists, for each position, which cubie
// moves there and how its orientation changes.
const FACES = 'URFDLB';
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// The six clockwise quarter turns, as cubie moves (corner/edge permutation
// and orientation delta). Corners URF UFL ULB UBR DFR DLF DBL DRB; edges
// UR UF UL UB DR DF DL DB FR FL BL BR.
const B_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const B_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const B_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const B_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Compose cubie moves: mul(a, b) is "a after b".
function compMove(a, b) {
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// All 18 moves.
const M_CP = []; const M_CO = []; const M_EP = []; const M_EO = [];
for (let f = 0; f < 6; f++) {
  const b = { cp: B_CP[f], co: B_CO[f], ep: B_EP[f], eo: B_EO[f] };
  const b2 = compMove(b, b);
  const b3 = compMove(b2, b);
  M_CP.push(b.cp, b2.cp, b3.cp);
  M_CO.push(b.co, b2.co, b3.co);
  M_EP.push(b.ep, b2.ep, b3.ep);
  M_EO.push(b.eo, b2.eo, b3.eo);
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// A facelet string (54 letters, faces U R F D L B) as a cubie state.
function fromFacelets(s) {
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const key = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.indexOf(key);
    if (j < 0) return null;
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.indexOf(a + b); let o = 0;
    if (j < 0) { j = EDGE_COLOR.indexOf(b + a); o = 1; }
    if (j < 0) return null;
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// Binomial coefficients C(n, k), n <= 12, k <= 4.
const C = [];
for (let n = 0; n <= 12; n++) {
  C[n] = [];
  for (let k = 0; k <= 4; k++) C[n][k] = k === 0 ? 1 : (k > n ? 0 : C[n - 1][k - 1] + C[n - 1][k]);
}
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);

function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function twistToCo(t) {
  const co = new Array(8); let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function flipToEo(f) {
  const eo = new Array(12); let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; s += eo[i]; f = (f / 2) | 0; }
  eo[11] = s % 2;
  return eo;
}
// Slice coordinate: which 4 of the 12 edge slots hold a middle-slice edge
// (edge 8..11), as a combinatorial index 0..494, ranked from the last slot
// so the solved cube (slice edges in slots 8..11) is index 0.
function sliceOfMask(mask) {
  let idx = 0; let k = 0;
  for (let i = 11; i >= 0; i--) if (mask & (1 << i)) { idx += C[11 - i][k + 1]; k++; }
  return idx;
}
function sliceToMask(s) {
  let mask = 0; let rem = s;
  for (let k = 4; k >= 1; k--) {
    let p = 11;
    while (C[p][k] > rem) p--;
    mask |= (1 << (11 - p)); rem -= C[p][k];
  }
  return mask;
}
// Lehmer code of a permutation of 0..n-1.
function permOf(arr) {
  let idx = 0; let mask = (1 << arr.length) - 1;
  for (let i = 0; i < arr.length; i++) {
    idx += POP8[mask & ((1 << arr[i]) - 1)] * FACT[arr.length - 1 - i];
    mask &= ~(1 << arr[i]);
  }
  return idx;
}
function permToArr(idx, n) {
  const arr = new Array(n); let mask = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let c = (idx / f) | 0; idx -= c * f;
    let v = 0;
    for (;; v++) {
      if (mask & (1 << v)) { if (c === 0) break; c--; }
    }
    arr[i] = v; mask &= ~(1 << v);
  }
  return arr;
}

// ---------------------------------------------------------------- move tables
// Phase 1: twist/flip/slice under all 18 moves.
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
for (let t = 0; t < 2187; t++) {
  const co = twistToCo(t);
  for (let m = 0; m < 18; m++) {
    const nco = new Array(8);
    for (let i = 0; i < 8; i++) nco[i] = (co[M_CP[m][i]] + M_CO[m][i]) % 3;
    twistMove[t * 18 + m] = twistOf(nco);
  }
}
for (let f = 0; f < 2048; f++) {
  const eo = flipToEo(f);
  for (let m = 0; m < 18; m++) {
    const neo = new Array(12);
    for (let i = 0; i < 12; i++) neo[i] = (eo[M_EP[m][i]] + M_EO[m][i]) % 2;
    flipMove[f * 18 + m] = flipOf(neo);
  }
}
for (let s = 0; s < 495; s++) {
  const mask = sliceToMask(s);
  for (let m = 0; m < 18; m++) {
    let nmask = 0;
    for (let i = 0; i < 12; i++) if (mask & (1 << M_EP[m][i])) nmask |= (1 << i);
    sliceMove[s * 18 + m] = sliceOfMask(nmask);
  }
}
// Phase 2: the ten subgroup moves U U2 U' D D2 D' R2 L2 F2 B2.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const cornerMove = new Uint16Array(40320 * 10);
const edgeMove = new Uint16Array(40320 * 10);
const slicePermMove = new Uint8Array(24 * 10);
for (let c = 0; c < 40320; c++) {
  const cp = permToArr(c, 8);
  for (let pi = 0; pi < 10; pi++) {
    const m = P2[pi];
    const ncp = new Array(8);
    for (let i = 0; i < 8; i++) ncp[i] = cp[M_CP[m][i]];
    cornerMove[c * 10 + pi] = permOf(ncp);
  }
}
for (let e = 0; e < 40320; e++) {
  const ep = permToArr(e, 8);
  for (let pi = 0; pi < 10; pi++) {
    const m = P2[pi];
    const nep = new Array(8);
    for (let i = 0; i < 8; i++) nep[i] = ep[M_EP[m][i]];
    edgeMove[e * 10 + pi] = permOf(nep);
  }
}
for (let s = 0; s < 24; s++) {
  const sp = permToArr(s, 4);
  for (let pi = 0; pi < 10; pi++) {
    const m = P2[pi];
    const nsp = new Array(4);
    for (let j = 0; j < 4; j++) nsp[j] = sp[M_EP[m][8 + j] - 8];
    slicePermMove[s * 10 + pi] = permOf(nsp);
  }
}

// ---------------------------------------------------------------- pruning tables
// BFS distances in a coordinate pair, from the solved state, under the
// moves that keep the pair closed. Int8 with -1 unvisited.
function bfsPrune(n1, n2, table1, table2, nMoves) {
  const size = n1 * n2;
  const prun = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  prun[0] = 0; q[0] = 0;
  let head = 0; let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = prun[s];
    const a = (s / n2) | 0; const b = s % n2;
    const baseA = a * nMoves; const baseB = b * nMoves;
    for (let mi = 0; mi < nMoves; mi++) {
      const ns = table1[baseA + mi] * n2 + table2[baseB + mi];
      if (prun[ns] < 0) { prun[ns] = d + 1; q[tail++] = ns; }
    }
  }
  return prun;
}
const prunTS = bfsPrune(2187, 495, twistMove, sliceMove, 18);
const prunFS = bfsPrune(2048, 495, flipMove, sliceMove, 18);
const prunTF = bfsPrune(2187, 2048, twistMove, flipMove, 18);
const prunCS = bfsPrune(40320, 24, cornerMove, slicePermMove, 10);
const prunES = bfsPrune(40320, 24, edgeMove, slicePermMove, 10);

// ---------------------------------------------------------------- search
// Node budget per cube (work, never the clock): the only limit on the search,
// so output is identical on every run.
const NODE_BUDGET = 50000000;
const RESCUE_BUDGET = 10000000; // nodes the rescue pass may spend
const P2_ATTEMPT_CAP = 150000; // nodes one phase-2 attempt may spend
const TARGET_LEN = 19; // stop improving a cube once a solution this short is found
const P1_MAX = 13; // deepest phase 1 worth trying
const P2_MAX = 18; // deepest phase 2 worth trying

let nodeBudget = NODE_BUDGET;
let nodes = 0;
let exhausted = false;
let done = false;
let bestLen = 23; // first target: a solution of at most 22 moves
let bestMoves = null;
let curD1 = 0;
let p2Cap = 0; // node cap for the phase-2 attempt in progress
let p2aborted = false;
const p1path = new Int8Array(16);
const p2path = new Int8Array(20);
let initCp = null; let initCo = null; let initEp = null; let initEo = null;

// Scratch cubie state for replaying a phase-1 path to its G1 state.
const rCp = new Array(8); const rCo = new Array(8);
const rEp = new Array(12); const rEo = new Array(12);
const nCp = new Array(8); const nCo = new Array(8);
const nEp = new Array(12); const nEo = new Array(12);

function h1of(t, f, s) {
  const a = prunTS[t * 495 + s]; const b = prunFS[f * 495 + s]; const c = prunTF[t * 2048 + f];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function h2of(cp, ep, sp) {
  const a = prunCS[cp * 24 + sp]; const b = prunES[ep * 24 + sp];
  return a > b ? a : b;
}

function recordSolution(d2) {
  const total = curD1 + d2;
  if (total >= bestLen) return;
  bestLen = total;
  const moves = new Array(total);
  for (let i = 0; i < curD1; i++) moves[i] = p1path[i];
  for (let i = 0; i < d2; i++) moves[curD1 + i] = p2path[i];
  bestMoves = moves;
  if (bestLen <= TARGET_LEN) done = true;
}

// Phase-2 IDA*: shortest completion of a G1 state within maxDepth. The
// child's heuristic is checked in the parent loop, so a child that cannot
// fit is never called. Each child evaluation counts as a node: that is the
// work the budget measures.
function p2search(depth, maxDepth, cp, ep, sp, prevFace) {
  const h = h2of(cp, ep, sp);
  if (h === 0) { recordSolution(depth); return; }
  for (let pi = 0; pi < 10; pi++) {
    const m = P2[pi];
    const face = (m / 3) | 0;
    if (face === prevFace || (prevFace >= 3 && face === prevFace - 3)) continue;
    if (++nodes > nodeBudget) { exhausted = true; return; }
    if (nodes > p2Cap) { p2aborted = true; return; }
    const ncp = cornerMove[cp * 10 + pi];
    const nep = edgeMove[ep * 10 + pi];
    const nsp = slicePermMove[sp * 10 + pi];
    if (depth + 1 + h2of(ncp, nep, nsp) > maxDepth) continue;
    p2path[depth] = m;
    p2search(depth + 1, maxDepth, ncp, nep, nsp, face);
    if (exhausted || done || p2aborted) return;
  }
}

// Phase-2 coordinates of the G1 state reached by the current phase-1 path.
function phase2Coords() {
  for (let i = 0; i < 8; i++) { rCp[i] = initCp[i]; rCo[i] = initCo[i]; }
  for (let i = 0; i < 12; i++) { rEp[i] = initEp[i]; rEo[i] = initEo[i]; }
  for (let d = 0; d < curD1; d++) {
    const m = p1path[d];
    for (let i = 0; i < 8; i++) { nCp[i] = rCp[M_CP[m][i]]; nCo[i] = (rCo[M_CP[m][i]] + M_CO[m][i]) % 3; }
    for (let i = 0; i < 12; i++) { nEp[i] = rEp[M_EP[m][i]]; nEo[i] = (rEo[M_EP[m][i]] + M_EO[m][i]) % 2; }
    for (let i = 0; i < 8; i++) { rCp[i] = nCp[i]; rCo[i] = nCo[i]; }
    for (let i = 0; i < 12; i++) { rEp[i] = nEp[i]; rEo[i] = nEo[i]; }
  }
  for (let i = 0; i < 8; i++) if (rCo[i] !== 0) return null;
  for (let i = 0; i < 12; i++) if (rEo[i] !== 0) return null;
  const ep8 = new Array(8); const sp4 = new Array(4);
  for (let i = 0; i < 8; i++) { if (rEp[i] >= 8) return null; ep8[i] = rEp[i]; }
  for (let j = 0; j < 4; j++) { if (rEp[8 + j] < 8) return null; sp4[j] = rEp[8 + j] - 8; }
  return { cp: permOf(rCp), ep: permOf(ep8), sp: permOf(sp4) };
}

function tryPhase2(d1) {
  const coords = phase2Coords();
  if (coords === null) return;
  const cap = Math.min(bestLen - 1 - d1, P2_MAX);
  const h = h2of(coords.cp, coords.ep, coords.sp);
  // One G1 state must not eat the whole budget: cap this attempt's nodes.
  p2Cap = nodes + P2_ATTEMPT_CAP;
  p2aborted = false;
  for (let d2 = h; d2 <= cap; d2++) {
    const before = bestLen;
    p2search(0, d2, coords.cp, coords.ep, coords.sp, -1);
    if (exhausted || done || p2aborted) return;
    if (bestLen < before) return; // shortest completion for this state found
  }
}

// Phase-1 IDA*: enumerate paths of exactly maxDepth moves into G1. A path
// that reaches G1 earlier was already tried at its own depth with at least
// as much phase-2 room, so it is pruned here. Opposite faces commute, so a
// move never follows a move on its own face; and of the two orders of an
// opposite pair only the forward one (U before D, R before L, F before B)
// is tried, since the reverse order reaches the same states. The child's
// heuristic is checked in the parent loop, so a child that cannot fit is
// never called.
function p1search(depth, maxDepth, t, f, s, prevFace) {
  const h = h1of(t, f, s);
  if (h === 0) {
    if (depth === maxDepth) tryPhase2(maxDepth);
    return;
  }
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace || (prevFace >= 3 && face === prevFace - 3)) continue;
    if (++nodes > nodeBudget) { exhausted = true; return; }
    const nt = twistMove[t * 18 + m];
    const nf = flipMove[f * 18 + m];
    const ns = sliceMove[s * 18 + m];
    if (depth + 1 + h1of(nt, nf, ns) > maxDepth) continue;
    p1path[depth] = m;
    p1search(depth + 1, maxDepth, nt, nf, ns, face);
    if (exhausted || done) return;
  }
}

function solveCube(facelets) {
  const cubie = fromFacelets(facelets);
  if (cubie === null) return null;
  initCp = cubie.cp; initCo = cubie.co; initEp = cubie.ep; initEo = cubie.eo;
  const t0 = twistOf(cubie.co); const f0 = flipOf(cubie.eo);
  let s0 = 0;
  for (let i = 0; i < 12; i++) if (cubie.ep[i] >= 8) s0 |= (1 << i);
  s0 = sliceOfMask(s0);
  nodes = 0; exhausted = false; done = false; bestLen = 23; bestMoves = null;
  nodeBudget = NODE_BUDGET;
  const h1 = h1of(t0, f0, s0);
  for (let d1 = h1; d1 <= P1_MAX; d1++) {
    curD1 = d1;
    p1search(0, d1, t0, f0, s0, -1);
    if (done || exhausted) break;
  }
  if (bestMoves !== null) return { moves: bestMoves, nodes };
  // Rescue: the main pass found nothing at all (the budget ran out before
  // any solution). Spend a smaller budget looking for any solution up to
  // 24 moves, phase 1 up to 14 deep.
  nodeBudget = RESCUE_BUDGET;
  nodes = 0;
  exhausted = false;
  bestLen = 25;
  for (let d1 = h1; d1 <= 14; d1++) {
    curD1 = d1;
    p1search(0, d1, t0, f0, s0, -1);
    if (bestMoves !== null || exhausted) break;
  }
  return bestMoves === null ? null : { moves: bestMoves, nodes };
}

// ---------------------------------------------------------------- driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const solved = solveCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (solved === null ? [] : solved.moves).map(moveName).join(' ') + '\n');
}
