// Nonogram solver: exact line DP + propagation + placement branching + probing.
// Deterministic: every budget is counted in work units (line solves), never
// wall clock, so two executions on the same set write the same bytes.
// Reads /input/<id>/puzzle.txt (or MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR). Node 22, stdlib only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// ---- deterministic work budgets (line solves) ----
const WORK_BUDGET = 400000; // whole set: ~15 s here, well inside the 60 s wall
const PER_PUZZLE_CAP = 200000; // one puzzle may not eat the whole set; the
// 40-50 tier can need ~75k, so it gets headroom, while the 60-70 tier (which
// even the kit's reference cannot solve in 2M work) is starved last
const BRANCH_CAP = 64; // branch on a line only when placements <= this

let workUsed = 0;
let workLimit = WORK_BUDGET;

// ---- current puzzle (module level; one puzzle solved at a time) ----
let P_W = 0;
let P_H = 0;
let P_rows = null; // clues per row
let P_cols = null; // clues per column
let P_allRows = null;
let P_allCols = null;

// ---- reusable scratch for one line analysis ----
let A_F = new Uint8Array(0);
let A_G = new Uint8Array(0);
let A_Cnt = new Float64Array(0);
let A_fillPref = new Int32Array(0);
let A_emptyPref = new Int32Array(0);
let A_canF = new Uint8Array(0);
let A_canE = new Uint8Array(0);
let A_n = 0;
let A_k = 0;
let A_W = 1; // stride = k + 1
let A_clues = [];

function ensureScratch(n, k) {
  const need = (n + 1) * (k + 1);
  if (A_F.length < need) {
    A_F = new Uint8Array(need);
    A_G = new Uint8Array(need);
    A_Cnt = new Float64Array(need);
  }
  if (A_fillPref.length < n + 1) {
    A_fillPref = new Int32Array(n + 1);
    A_emptyPref = new Int32Array(n + 1);
  }
  if (A_canF.length < n) {
    A_canF = new Uint8Array(n);
    A_canE = new Uint8Array(n);
  }
}

// Analyse one line: cells is Int8Array(-1/0/1) length n, clues an array.
// Fills A_F (prefix feasibility) and A_G (suffix feasibility).
// Returns true when at least one placement is consistent with the cells.
function analyzeLine(cells, clues) {
  const n = cells.length;
  const k = clues.length;
  A_n = n;
  A_k = k;
  A_W = k + 1;
  A_clues = clues;
  ensureScratch(n, k);
  const W = A_W;
  const F = A_F;
  const G = A_G;
  for (let i = 0; i < n; i++) {
    A_canF[i] = cells[i] !== EMPTY ? 1 : 0;
    A_canE[i] = cells[i] !== FILLED ? 1 : 0;
  }
  A_fillPref[0] = 0;
  A_emptyPref[0] = 0;
  for (let i = 0; i < n; i++) {
    A_fillPref[i + 1] = A_fillPref[i] + A_canF[i];
    A_emptyPref[i + 1] = A_emptyPref[i] + A_canE[i];
  }
  const fillOk = (s, e) => A_fillPref[e] - A_fillPref[s] === e - s;
  // F[i][j]: first j blocks fit inside the first i cells.
  F[0] = 1;
  for (let j = 1; j <= k; j++) F[j] = 0;
  for (let i = 1; i <= n; i++) {
    F[i * W] = A_canE[i - 1] && F[(i - 1) * W] ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const len = clues[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (A_canE[i - 1] && F[(i - 1) * W + j]) v = 1;
      const s = i - len;
      if (s >= 0 && fillOk(s, s + len)) {
        const before = s === 0 ? j === 1 : A_canE[s - 1] && F[(s - 1) * W + j - 1];
        if (before) v = 1;
      }
      F[i * W + j] = v;
    }
  }
  // G[i][j]: blocks j..k-1 fit inside cells [i..n).
  for (let j = 0; j < k; j++) G[n * W + j] = 0;
  G[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    G[i * W + k] = A_canE[i] && G[(i + 1) * W + k] ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const len = clues[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (A_canE[i] && G[(i + 1) * W + j]) v = 1;
      const e = i + len;
      if (e <= n && fillOk(i, e)) {
        const after = e === n ? j === k - 1 : A_canE[e] && G[(e + 1) * W + j + 1];
        if (after) v = 1;
      }
      G[i * W + j] = v;
    }
  }
  return F[n * W + k] === 1;
}

// From the last analyzeLine, write each cell's forced value into out
// (-1 unknown, 0 empty, 1 filled). Returns false on contradiction.
function lineDetermined(out) {
  const n = A_n;
  const k = A_k;
  const W = A_W;
  const F = A_F;
  const G = A_G;
  const clues = A_clues;
  for (let p = 0; p < n; p++) {
    let canE = 0;
    let canF = 0;
    if (A_canE[p]) {
      for (let j = 0; j <= k; j++) {
        if (F[p * W + j] && G[(p + 1) * W + j]) { canE = 1; break; }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clues[j];
      const sMin = Math.max(0, p - len + 1);
      const sMax = Math.min(p, n - len);
      for (let s = sMin; s <= sMax; s++) {
        const e = s + len;
        if (A_fillPref[e] - A_fillPref[s] !== len) continue;
        const before = s === 0 ? j === 0 : A_canE[s - 1] && F[(s - 1) * W + j];
        if (!before) continue;
        const after = e === n ? j === k - 1 : A_canE[e] && G[(e + 1) * W + j + 1];
        if (!after) continue;
        canF = 1;
        break;
      }
      if (canF) break;
    }
    if (!canE && !canF) return false;
    out[p] = canE && canF ? UNKNOWN : canF ? FILLED : EMPTY;
  }
  return true;
}

// Number of placements consistent with the last analyzeLine, capped at cap+1.
function countPlacements(cap) {
  const n = A_n;
  const k = A_k;
  const W = A_W;
  const C = A_Cnt;
  for (let j = 0; j <= k; j++) C[j] = j === 0 ? 1 : 0;
  for (let i = 1; i <= n; i++) {
    C[i * W] = A_canE[i - 1] && C[(i - 1) * W] ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const len = A_clues[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = A_canE[i - 1] ? C[(i - 1) * W + j] : 0;
      const s = i - len;
      if (s >= 0 && A_fillPref[s + len] - A_fillPref[s] === len) {
        const prev = s === 0 ? (j === 1 ? 1 : 0) : A_canE[s - 1] ? C[(s - 1) * W + j - 1] : 0;
        v += prev;
      }
      C[i * W + j] = v > cap ? cap + 1 : v;
    }
  }
  return C[n * W + k];
}

// Enumerate every consistent placement of the last analyzed line as an
// array of block start positions. Assumes the count is small.
function enumeratePlacements() {
  const n = A_n;
  const k = A_k;
  const W = A_W;
  const F = A_F;
  const G = A_G;
  const clues = A_clues;
  const out = [];
  const starts = [];
  const rec = (j, minStart) => {
    if (out.length > BRANCH_CAP) return;
    if (j === k) { out.push(starts.slice()); return; }
    const len = clues[j];
    for (let s = minStart; s + len <= n; s++) {
      const e = s + len;
      if (A_fillPref[e] - A_fillPref[s] !== len) continue;
      const before = s === 0 ? j === 0 : A_canE[s - 1] && F[(s - 1) * W + j];
      if (!before) continue;
      const after = e === n ? j === k - 1 : A_canE[e] && G[(e + 1) * W + j + 1];
      if (!after) continue;
      starts.push(s);
      rec(j + 1, e + 1);
      starts.pop();
      if (out.length > BRANCH_CAP) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---- grid helpers ----
let lineCells = new Int8Array(0);
let lineOut = new Int8Array(0);

function ensureLineBuf(n) {
  if (lineCells.length < n) {
    lineCells = new Int8Array(n);
    lineOut = new Int8Array(n);
  }
}

function getRow(grid, r, buf) {
  for (let c = 0; c < P_W; c++) buf[c] = grid[r * P_W + c];
}
function getCol(grid, c, buf) {
  for (let r = 0; r < P_H; r++) buf[r] = grid[r * P_W + c];
}

// Solve one line against the grid; returns false on contradiction.
// Applies newly forced cells and marks crossing lines dirty.
function solveLineInto(grid, isRow, idx, rowDirty, colDirty, rowQ, colQ) {
  const n = isRow ? P_W : P_H;
  ensureLineBuf(n);
  if (isRow) getRow(grid, idx, lineCells); else getCol(grid, idx, lineCells);
  const clues = isRow ? P_rows[idx] : P_cols[idx];
  workUsed++;
  // lineCells is a reusable buffer longer than a column: analyse only the
  // first n cells, or stale tail entries corrupt the DP.
  if (!analyzeLine(lineCells.subarray(0, n), clues)) return false;
  if (!lineDetermined(lineOut)) return false;
  if (isRow) {
    for (let c = 0; c < P_W; c++) {
      if (lineOut[c] !== UNKNOWN && grid[idx * P_W + c] === UNKNOWN) {
        grid[idx * P_W + c] = lineOut[c];
        if (!colDirty[c]) { colDirty[c] = 1; colQ.push(c); }
      }
    }
  } else {
    for (let r = 0; r < P_H; r++) {
      if (lineOut[r] !== UNKNOWN && grid[r * P_W + idx] === UNKNOWN) {
        grid[r * P_W + idx] = lineOut[r];
        if (!rowDirty[r]) { rowDirty[r] = 1; rowQ.push(r); }
      }
    }
  }
  return true;
}

// Propagate to a fixed point. initRows/initCols are the lines to start from.
// Returns 'solved' | 'stuck' | 'contradiction' | 'abort'.
function propagate(grid, initRows, initCols) {
  const rowDirty = new Uint8Array(P_H);
  const colDirty = new Uint8Array(P_W);
  const rowQ = [];
  const colQ = [];
  for (const r of initRows) { if (!rowDirty[r]) { rowDirty[r] = 1; rowQ.push(r); } }
  for (const c of initCols) { if (!colDirty[c]) { colDirty[c] = 1; colQ.push(c); } }
  while (rowQ.length > 0 || colQ.length > 0) {
    if (workUsed > workLimit) return 'abort';
    while (rowQ.length > 0) {
      const r = rowQ.pop();
      rowDirty[r] = 0;
      if (!solveLineInto(grid, true, r, rowDirty, colDirty, rowQ, colQ)) return 'contradiction';
    }
    while (colQ.length > 0) {
      const c = colQ.pop();
      colDirty[c] = 0;
      if (!solveLineInto(grid, false, c, rowDirty, colDirty, rowQ, colQ)) return 'contradiction';
    }
  }
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  return unknown === 0 ? 'solved' : 'stuck';
}

function countUnknown(grid) {
  let u = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
  return u;
}

function lineUnknownCount(grid, isRow, idx) {
  let u = 0;
  if (isRow) {
    for (let c = 0; c < P_W; c++) if (grid[idx * P_W + c] === UNKNOWN) u++;
  } else {
    for (let r = 0; r < P_H; r++) if (grid[r * P_W + idx] === UNKNOWN) u++;
  }
  return u;
}

// Pick the branching line: fewest consistent placements in [2, BRANCH_CAP].
// Lines are tried most-constrained first and the scan stops early once a
// line with very few placements is found, so this stays cheap at every
// search node. Returns { isRow, idx, count, key } or null.
function pickBranch(grid) {
  const cands = [];
  for (let r = 0; r < P_H; r++) {
    const u = lineUnknownCount(grid, true, r);
    if (u > 0) cands.push({ isRow: true, idx: r, u });
  }
  for (let c = 0; c < P_W; c++) {
    const u = lineUnknownCount(grid, false, c);
    if (u > 0) cands.push({ isRow: false, idx: c, u });
  }
  cands.sort((a, b) => (a.u - b.u) || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
  let best = null;
  let checked = 0;
  for (const cand of cands) {
    if (checked >= 12) break;
    if (best && best.count <= 6) break;
    const n = cand.isRow ? P_W : P_H;
    ensureLineBuf(n);
    if (cand.isRow) getRow(grid, cand.idx, lineCells); else getCol(grid, cand.idx, lineCells);
    const clues = cand.isRow ? P_rows[cand.idx] : P_cols[cand.idx];
    workUsed++;
    if (!analyzeLine(lineCells.subarray(0, n), clues)) continue;
    checked++;
    const cnt = countPlacements(BRANCH_CAP);
    if (cnt < 2 || cnt > BRANCH_CAP) continue;
    const key = [cnt, cand.u, cand.isRow ? 0 : 1, cand.idx];
    if (!best || cmpKey(key, best.key) < 0) best = { isRow: cand.isRow, idx: cand.idx, count: cnt, key };
  }
  return best;
}

// Numeric lexicographic comparison of key arrays (array `<` would compare
// them as strings and misorder counts >= 10).
function cmpKey(a, b) {
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return a[i] - b[i];
  }
  return 0;
}

function applyPlacement(grid, br, starts) {
  const clues = br.isRow ? P_rows[br.idx] : P_cols[br.idx];
  const n = br.isRow ? P_W : P_H;
  const filled = new Uint8Array(n);
  for (let j = 0; j < clues.length; j++) {
    for (let t = 0; t < clues[j]; t++) filled[starts[j] + t] = 1;
  }
  if (br.isRow) {
    for (let c = 0; c < P_W; c++) grid[br.idx * P_W + c] = filled[c] ? FILLED : EMPTY;
  } else {
    for (let r = 0; r < P_H; r++) grid[r * P_W + br.idx] = filled[r] ? FILLED : EMPTY;
  }
}

// Trial: copy the grid, set one cell, propagate from that cell's row and
// column only (the grid is at a fixed point apart from this cell, so the
// cascade starts there). Returns { grid, status }.
function trialCell(grid, pos, value) {
  const g2 = grid.slice();
  g2[pos] = value;
  const r = Math.floor(pos / P_W);
  const c = pos - r * P_W;
  const st = propagate(g2, [r], [c]);
  return { grid: g2, status: st };
}

// Full probing: try both values of every unknown cell, row-major. When one
// value contradicts, adopt the surviving trial wholesale (all its cascade
// deductions hold); when neither contradicts, set the cells both trials
// agree on and propagate again. Repeat passes until a full pass moves
// nothing. Returns 'solved' | 'stuck' | 'contradiction' | 'abort'.
// The grid is changed in place.
function probeFull(grid, initRows, initCols) {
  const st = propagate(grid, initRows, initCols);
  if (st !== 'stuck') return st;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (workUsed > workLimit) return 'abort';
      if (grid[cell] !== UNKNOWN) continue;
      const a = trialCell(grid, cell, FILLED);
      if (a.status === 'abort') return 'abort';
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      const b = trialCell(grid, cell, EMPTY);
      if (b.status === 'abort') return 'abort';
      if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        moved = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        moved = true;
      } else {
        // Consensus: cells both trials agree on are forced in every solution.
        const dirtyRows = [];
        const dirtyCols = [];
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
            const r = Math.floor(i / P_W);
            dirtyRows.push(r);
            dirtyCols.push(i - r * P_W);
          }
        }
        if (changed) {
          moved = true;
          const st2 = propagate(grid, dirtyRows, dirtyCols);
          if (st2 !== 'stuck') return st2;
        }
      }
    }
  }
  return 'stuck';
}

function pickCell(grid) {
  let bestLine = null;
  let bestU = Infinity;
  for (let r = 0; r < P_H; r++) {
    const u = lineUnknownCount(grid, true, r);
    if (u > 0 && u < bestU) { bestU = u; bestLine = { isRow: true, idx: r }; }
  }
  for (let c = 0; c < P_W; c++) {
    const u = lineUnknownCount(grid, false, c);
    if (u > 0 && u < bestU) { bestU = u; bestLine = { isRow: false, idx: c }; }
  }
  if (!bestLine) return -1;
  if (bestLine.isRow) {
    for (let c = 0; c < P_W; c++) {
      if (grid[bestLine.idx * P_W + c] === UNKNOWN) return bestLine.idx * P_W + c;
    }
  } else {
    for (let r = 0; r < P_H; r++) {
      if (grid[r * P_W + bestLine.idx] === UNKNOWN) return r * P_W + bestLine.idx;
    }
  }
  return -1;
}

const ABORT = 'abort';

// Depth-first search: settle the grid with full probing, then branch on a
// line placement when one line has few placements, else on a single cell
// (first unknown cell of the most constrained line, filled first).
// Returns the solved grid, null on contradiction, or ABORT when the
// deterministic work budget runs out.
function search(grid, initRows, initCols) {
  const st = probeFull(grid, initRows, initCols);
  if (st === 'contradiction') return null;
  if (st === 'solved') return grid;
  if (st === 'abort') return ABORT;
  const br = pickBranch(grid);
  if (br) {
    const n = br.isRow ? P_W : P_H;
    ensureLineBuf(n);
    if (br.isRow) getRow(grid, br.idx, lineCells); else getCol(grid, br.idx, lineCells);
    workUsed++;
    if (!analyzeLine(lineCells.subarray(0, n), br.isRow ? P_rows[br.idx] : P_cols[br.idx])) return null;
    const placements = enumeratePlacements();
    for (const pl of placements) {
      const g2 = grid.slice();
      applyPlacement(g2, br, pl);
      // Only the placed line's cells changed, so only its crossing lines
      // need re-solving: all columns for a row placement, all rows for
      // a column placement. (The placed line itself is fully set.)
      const r2 = search(g2, br.isRow ? [] : P_allRows, br.isRow ? P_allCols : []);
      if (r2 === ABORT) return ABORT;
      if (r2) return r2;
      if (workUsed > workLimit) return ABORT;
    }
    return null;
  }
  const cell = pickCell(grid);
  if (cell < 0) return grid; // defensive: no unknowns left
  const r = Math.floor(cell / P_W);
  const c = cell - r * P_W;
  for (const v of [FILLED, EMPTY]) {
    const g2 = grid.slice();
    g2[cell] = v;
    const r2 = search(g2, [r], [c]);
    if (r2 === ABORT) return ABORT;
    if (r2) return r2;
    if (workUsed > workLimit) return ABORT;
  }
  return null;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (line) => {
    const t = (line ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let i = 0; i < h; i++) rows.push(parseClue(lines[1 + i]));
  for (let j = 0; j < w; j++) cols.push(parseClue(lines[1 + h + j]));
  return { width: w, height: h, rows, cols };
}

function gridToText(grid, puzzle) {
  const out = [];
  for (let r = 0; r < puzzle.height; r++) {
    let s = '';
    for (let c = 0; c < puzzle.width; c++) {
      s += grid[r * puzzle.width + c] === FILLED ? '#' : '.';
    }
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function solvePuzzle(puzzle) {
  P_W = puzzle.width;
  P_H = puzzle.height;
  P_rows = puzzle.rows;
  P_cols = puzzle.cols;
  P_allRows = [];
  P_allCols = [];
  for (let r = 0; r < P_H; r++) P_allRows.push(r);
  for (let c = 0; c < P_W; c++) P_allCols.push(c);
  workLimit = Math.min(workUsed + PER_PUZZLE_CAP, WORK_BUDGET);
  const grid = new Int8Array(P_W * P_H).fill(UNKNOWN);
  const solved = search(grid, P_allRows, P_allCols);
  if (solved && solved !== ABORT) return solved;
  // Best effort: whatever propagation found, unknowns as empty.
  propagate(grid, P_allRows, P_allCols);
  return grid;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  let puzzle = null;
  try {
    puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  } catch {
    puzzle = null;
  }
  if (!puzzle || !puzzle.width || !puzzle.height) continue;
  const grid = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridToText(grid, puzzle));
}
