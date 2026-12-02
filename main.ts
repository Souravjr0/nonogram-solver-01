import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell values: 0 = unknown, 1 = filled, 2 = empty.

// ---- puzzle parsing -------------------------------------------------------
// puzzle.txt: "<width> <height>", then one clue line per row (top to bottom),
// then one per column (left to right). A clue line is the block lengths
// separated by spaces; "0" means the line has no filled cells.
function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim()).filter((s) => s.length > 0);
  const [w, h] = lines[0].split(' ').map(Number);
  const clue = (s) => (s === '0' ? [] : s.split(' ').map(Number));
  const rows = [];
  const cols = [];
  for (let r = 0; r < h; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < w; c++) cols.push(clue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

// ---- exact line solving ---------------------------------------------------
// A line's completions form a regular language over states (j, t): j blocks
// finished, and a run of t filled cells inside block j (t = 0 means the
// previous cell was empty or we are at the start). I precompute the two
// transitions of every state, run a forward reachability pass and a backward
// feasibility pass over the line's current cell values, and read off, for
// each cell, whether some completion fills it and whether some completion
// leaves it empty. A cell that only one symbol survives in is forced.
//
// Scratch buffers are module level and reused; sizes grow to the largest
// line seen (a line has at most length + blocks + 1 states).
let scratchF = new Uint8Array(0);
let scratchB = new Uint8Array(0);
let scratchDot = new Int16Array(0);
let scratchHash = new Int16Array(0);

function growScratch(states, len) {
  const need = (len + 1) * states;
  if (scratchF.length < need) {
    scratchF = new Uint8Array(need);
    scratchB = new Uint8Array(need);
  }
  if (scratchDot.length < states) {
    scratchDot = new Int16Array(states);
    scratchHash = new Int16Array(states);
  }
}

// Solves one line in place: vals is an Int8Array of length n holding the
// line's current cell values. Returns false on contradiction, otherwise
// writes every forced value into vals and returns true. onSet(i, v) is
// called for each cell whose value changes.
function solveLine(vals, n, clue, onSet) {
  const k = clue.length;
  // State ids: gap states (j, 0) take ids 0..k; the run states of block j
  // take ids from base[j], where state (j, t) is base[j] + t - 1.
  const base = new Int32Array(k);
  let states = k + 1;
  for (let j = 0; j < k; j++) {
    base[j] = states;
    states += clue[j];
  }
  growScratch(states, n);
  const dot = scratchDot;
  const hash = scratchHash;
  for (let j = 0; j <= k; j++) {
    const g = j; // state (j, 0)
    dot[g] = g;
    hash[g] = j < k ? base[j] : -1; // (j, 1); block lengths are >= 1
  }
  for (let j = 0; j < k; j++) {
    for (let t = 1; t <= clue[j]; t++) {
      const s = base[j] + t - 1;
      if (t === clue[j]) {
        dot[s] = j + 1; // block complete: an empty cell moves to the next gap
        hash[s] = -1;
      } else {
        dot[s] = -1;
        hash[s] = s + 1; // (j, t + 1)
      }
    }
  }
  const F = scratchF;
  const B = scratchB;
  const rowBytes = states;
  F.fill(0, 0, (n + 1) * rowBytes);
  B.fill(0, 0, (n + 1) * rowBytes);
  F[0] = 1; // state (0, 0)
  for (let i = 0; i < n; i++) {
    const v = vals[i];
    const cur = i * rowBytes;
    const nxt = cur + rowBytes;
    if (v !== 1) {
      // cell may be empty
      for (let s = 0; s < states; s++) {
        if (F[cur + s] && dot[s] >= 0) F[nxt + dot[s]] = 1;
      }
    }
    if (v !== 2) {
      // cell may be filled
      for (let s = 0; s < states; s++) {
        if (F[cur + s] && hash[s] >= 0) F[nxt + hash[s]] = 1;
      }
    }
  }
  // Accepting states after the last cell: the final gap (k, 0), or the last
  // block ending exactly at the line's end, state (k - 1, clue[k - 1]).
  B[n * rowBytes + k] = 1;
  if (k > 0) B[n * rowBytes + base[k - 1] + clue[k - 1] - 1] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const v = vals[i];
    const cur = i * rowBytes;
    const nxt = cur + rowBytes;
    for (let s = 0; s < states; s++) {
      let ok = false;
      if (v !== 1 && dot[s] >= 0 && B[nxt + dot[s]]) ok = true;
      if (!ok && v !== 2 && hash[s] >= 0 && B[nxt + hash[s]]) ok = true;
      B[cur + s] = ok ? 1 : 0;
    }
  }
  // Read off each cell's surviving symbols.
  for (let i = 0; i < n; i++) {
    const v = vals[i];
    if (v !== 0) continue;
    const cur = i * rowBytes;
    const nxt = cur + rowBytes;
    let canDot = false;
    let canHash = false;
    for (let s = 0; s < states; s++) {
      if (!F[cur + s]) continue;
      if (!canDot && dot[s] >= 0 && B[nxt + dot[s]]) canDot = true;
      if (!canHash && hash[s] >= 0 && B[nxt + hash[s]]) canHash = true;
      if (canDot && canHash) break;
    }
    if (!canDot && !canHash) return false;
    if (!canDot) {
      vals[i] = 1;
      onSet(i, 1);
    } else if (!canHash) {
      vals[i] = 2;
      onSet(i, 2);
    }
  }
  return true;
}

// ---- propagation over the whole grid --------------------------------------
// A Solver carries one puzzle's clues, the working grid and the worklist of
// lines still to (re)solve. Work is counted in line solves so a search can
// be budgeted by work, never by the clock.
class Solver {
  constructor(p) {
    this.w = p.w;
    this.h = p.h;
    this.rowClues = p.rows;
    this.colClues = p.cols;
    this.grid = new Int8Array(p.w * p.h);
    this.unknown = p.w * p.h;
    this.work = 0;
    this.rowDirty = new Uint8Array(p.h).fill(1);
    this.colDirty = new Uint8Array(p.w).fill(1);
    this.lineBuf = new Int8Array(Math.max(p.w, p.h));
  }

  // Runs line solving to a fixed point. Returns false on contradiction.
  propagate() {
    const { w, h, grid, lineBuf } = this;
    for (;;) {
      let r = -1;
      let c = -1;
      for (let i = 0; i < h; i++) if (this.rowDirty[i]) { r = i; break; }
      if (r < 0) for (let i = 0; i < w; i++) if (this.colDirty[i]) { c = i; break; }
      if (r < 0 && c < 0) return true;
      if (r >= 0) {
        this.rowDirty[r] = 0;
        this.work++;
        const off = r * w;
        for (let i = 0; i < w; i++) lineBuf[i] = grid[off + i];
        const ok = solveLine(lineBuf, w, this.rowClues[r], (i, v) => {
          grid[off + i] = v;
          this.unknown--;
          this.colDirty[i] = 1;
        });
        if (!ok) return false;
      } else {
        this.colDirty[c] = 0;
        this.work++;
        for (let i = 0; i < h; i++) lineBuf[i] = grid[i * w + c];
        const ok = solveLine(lineBuf, h, this.colClues[c], (i, v) => {
          grid[i * w + c] = v;
          this.unknown--;
          this.rowDirty[i] = 1;
        });
        if (!ok) return false;
      }
    }
  }
}

// ---- search ---------------------------------------------------------------
// Depth-first search over the cells propagation leaves open. The state is
// budgeted by work (line solves), never by the clock, so two runs of the
// program always make the same choices and write the same bytes.
function cloneWithGuess(solver, idx, value) {
  const child = new Solver({ w: solver.w, h: solver.h, rows: solver.rowClues, cols: solver.colClues });
  child.grid.set(solver.grid);
  child.unknown = solver.unknown - 1;
  child.grid[idx] = value;
  child.rowDirty.fill(0);
  child.colDirty.fill(0);
  child.rowDirty[(idx / solver.w) | 0] = 1;
  child.colDirty[idx % solver.w] = 1;
  return child;
}

// Picks the branching cell: the first unknown cell of the row or column
// that has the fewest unknown cells left (the most constrained line).
function branchCell(solver) {
  const { w, h, grid } = solver;
  let bestCount = Infinity;
  let bestIdx = -1;
  for (let r = 0; r < h; r++) {
    let count = 0;
    let first = -1;
    const off = r * w;
    for (let c = 0; c < w; c++) {
      if (grid[off + c] === 0) {
        count++;
        if (first < 0) first = off + c;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestIdx = first;
    }
  }
  for (let c = 0; c < w; c++) {
    let count = 0;
    let first = -1;
    for (let r = 0; r < h; r++) {
      if (grid[r * w + c] === 0) {
        count++;
        if (first < 0) first = r * w + c;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestIdx = first;
    }
  }
  return bestIdx;
}

// Candidate cells for probing: the unknown cells of the most constrained
// lines (fewest unknowns first, rows before columns, then by index), so
// the order is fixed and the count is capped.
function candidateCells(solver, cap) {
  const { w, h, grid } = solver;
  const lines = [];
  for (let r = 0; r < h; r++) {
    let count = 0;
    const off = r * w;
    for (let c = 0; c < w; c++) if (grid[off + c] === 0) count++;
    if (count > 0) lines.push([count, r]);
  }
  for (let c = 0; c < w; c++) {
    let count = 0;
    for (let r = 0; r < h; r++) if (grid[r * w + c] === 0) count++;
    if (count > 0) lines.push([count, h + c]);
  }
  lines.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const out = [];
  const seen = new Set();
  for (const [, id] of lines) {
    if (id < h) {
      const off = id * w;
      for (let c = 0; c < w && out.length < cap; c++) {
        const idx = off + c;
        if (grid[idx] === 0 && !seen.has(idx)) { seen.add(idx); out.push(idx); }
      }
    } else {
      const c = id - h;
      for (let r = 0; r < h && out.length < cap; r++) {
        const idx = r * w + c;
        if (grid[idx] === 0 && !seen.has(idx)) { seen.add(idx); out.push(idx); }
      }
    }
    if (out.length >= cap) break;
  }
  return out;
}

// One probing pass over the candidates of a propagated grid. For each
// candidate cell both values are tried on a clone and propagated. A value
// that contradicts is impossible, so the other value is forced. When both
// values survive, any cell the two probes agree on is entailed: whichever
// value the candidate takes, that cell holds, so it can be set at once.
// Returns { forced } for a forced cell, { entailed } with the agreed
// cells, { branch } with the most informative cell to branch on, { solved }
// when a probe completes the puzzle, or null on contradiction. All probe
// work is charged to the shared budget.
function probeRound(solver, state) {
  const cands = candidateCells(solver, 16);
  const entailed = [];
  let branch = null;
  for (const idx of cands) {
    let contra = 0;
    const fixed = [0, 0, 0];
    const probes = [null, null, null];
    for (const v of [1, 2]) {
      const probe = cloneWithGuess(solver, idx, v);
      const ok = probe.propagate();
      state.used += probe.work;
      if (!ok) contra |= v;
      else if (probe.unknown === 0) return { solved: probe };
      else {
        fixed[v] = solver.unknown - 1 - probe.unknown;
        probes[v] = probe;
      }
      if (state.used >= state.budget) {
        state.exhausted = true;
        return null;
      }
    }
    if (contra === 3) return null;
    if (contra !== 0) return { forced: { idx, value: contra === 1 ? 2 : 1 } };
    const a = probes[1].grid;
    const b = probes[2].grid;
    for (let i = 0; i < a.length; i++) {
      if (solver.grid[i] === 0 && a[i] !== 0 && a[i] === b[i]) entailed.push([i, a[i]]);
    }
    const score = fixed[1] + fixed[2];
    if (!branch || score > branch.score) {
      branch = { idx, score, first: fixed[1] >= fixed[2] ? 1 : 2 };
    }
  }
  if (entailed.length > 0) return { entailed, branch };
  return { branch };
}

// One singleton-consistency pass over every unknown cell of a propagated
// grid: each cell is set to '#' on the solver itself, propagated, restored,
// then set to '.', propagated, restored. A value whose propagation
// contradicts is impossible, so the cell is forced to the other value; a
// cell both surviving probes fix identically is entailed. All findings are
// sound deductions from the current grid, so they are applied in place and
// the grid is propagated again. Probe work is charged to the shared budget;
// if the budget runs out mid-pass the findings gathered so far are still
// applied. Returns how many cells were applied (0 means the pass stalled).
function sacRound(solver, state) {
  state.used += solver.work;
  solver.work = 0;
  const { w, grid } = solver;
  const base = Int8Array.from(grid);
  const baseUnknown = solver.unknown;
  const forced = new Map();
  const common = new Map();
  for (let idx = 0; idx < grid.length; idx++) {
    if (base[idx] !== 0) continue;
    let contra = 0;
    const outcomes = [null, null, null];
    for (const v of [1, 2]) {
      grid.set(base);
      solver.unknown = baseUnknown;
      grid[idx] = v;
      solver.unknown--;
      solver.rowDirty.fill(0);
      solver.colDirty.fill(0);
      solver.rowDirty[(idx / w) | 0] = 1;
      solver.colDirty[idx % w] = 1;
      solver.work = 0;
      const ok = solver.propagate();
      state.used += solver.work;
      solver.work = 0;
      if (!ok) contra |= v;
      else outcomes[v] = Int8Array.from(grid);
      if (state.used >= state.budget) break;
    }
    if (contra === 3) return -1;
    if (contra !== 0) forced.set(idx, contra === 1 ? 2 : 1);
    else if (outcomes[1] && outcomes[2]) {
      const a = outcomes[1];
      const b = outcomes[2];
      for (let i = 0; i < a.length; i++) {
        if (base[i] === 0 && a[i] !== 0 && a[i] === b[i] && !common.has(i)) {
          common.set(i, a[i]);
        }
      }
    }
    if (state.used >= state.budget) break;
  }
  grid.set(base);
  solver.unknown = baseUnknown;
  solver.rowDirty.fill(1);
  solver.colDirty.fill(1);
  let applied = 0;
  for (const [idx, value] of [...forced, ...common]) {
    if (grid[idx] === 0) {
      grid[idx] = value;
      solver.unknown--;
      applied++;
    }
  }
  if (!solver.propagate()) return -1;
  state.used += solver.work;
  solver.work = 0;
  return applied;
}

function search(solver, state) {
  for (;;) {
    if (!solver.propagate()) return null;
    state.used += solver.work;
    solver.work = 0;
    if (solver.unknown === 0) return solver;
    if (solver.unknown < state.bestUnknown) {
      state.bestUnknown = solver.unknown;
      state.bestGrid = Int8Array.from(solver.grid);
    }
    if (state.used >= state.budget) {
      state.exhausted = true;
      return null;
    }
    const probe = probeRound(solver, state);
    if (!probe) return null;
    if (probe.solved) return probe.solved;
    if (probe.forced) {
      const { idx, value } = probe.forced;
      solver.grid[idx] = value;
      solver.unknown--;
      solver.rowDirty[(idx / solver.w) | 0] = 1;
      solver.colDirty[idx % solver.w] = 1;
      continue;
    }
    if (probe.entailed) {
      let conflict = false;
      for (const [idx, value] of probe.entailed) {
        if (solver.grid[idx] === 0) {
          solver.grid[idx] = value;
          solver.unknown--;
          solver.rowDirty[(idx / solver.w) | 0] = 1;
          solver.colDirty[idx % solver.w] = 1;
        } else if (solver.grid[idx] !== value) {
          conflict = true;
          break;
        }
      }
      if (conflict) return null;
      continue;
    }
    const idx = probe.branch ? probe.branch.idx : branchCell(solver);
    const first = probe.branch ? probe.branch.first : 1;
    for (const value of [first, first === 1 ? 2 : 1]) {
      const child = cloneWithGuess(solver, idx, value);
      const found = search(child, state);
      if (found) return found;
      if (state.exhausted) return null;
    }
    return null;
  }
}

// ---- driver ---------------------------------------------------------------
// Work is pooled across the whole set and counted in line solves, never in
// time, so two runs make the same choices and write the same bytes. Pass 1
// gives every puzzle a probing-search attempt. Pass 2 spends whatever pool
// remains on the puzzles still open, smallest first: singleton-consistency
// passes (which keep forcing cells on dense mid-size grids where plain
// search thrashes) interleaved with fresh search attempts. Any puzzle the
// search cannot finish still writes its most-propagated grid.
const POOL_TOTAL = 360000;
const ATTEMPT = 25000;
const ATTEMPT_BIG = 8000;

function render(grid, w, h) {
  const rows = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += grid[r * w + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

function attempt(root, state, cap) {
  if (state.used >= state.hardCap) return null;
  state.budget = Math.min(state.used + cap, state.hardCap);
  state.exhausted = false;
  return search(root, state);
}

function trackBest(root, state) {
  if (root.unknown < state.bestUnknown) {
    state.bestUnknown = root.unknown;
    state.bestGrid = Int8Array.from(root.grid);
  }
}

const jobs = [];
for (const id of readdirSync(IN_DIR).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8'));
  const root = new Solver(puzzle);
  const att = puzzle.w * puzzle.h <= 2200 ? ATTEMPT : ATTEMPT_BIG;
  const state = {
    used: 0,
    budget: 0,
    exhausted: false,
    bestUnknown: Infinity,
    bestGrid: null,
    hardCap: att,
  };
  const found = attempt(root, state, att);
  trackBest(root, state);
  jobs.push({ id, puzzle, root, state, found });
}

let poolUsed = 0;
for (const job of jobs) poolUsed += job.state.used;
const open = jobs
  .filter((job) => !job.found)
  .sort((a, b) => a.puzzle.w * a.puzzle.h - b.puzzle.w * b.puzzle.h);
for (let n = 0; n < open.length; n++) {
  const job = open[n];
  const { root, state } = job;
  const remaining = POOL_TOTAL - poolUsed;
  if (remaining <= 0) break;
  const cap = n === open.length - 1 ? remaining : Math.min(remaining, 280000);
  const startUsed = state.used;
  state.hardCap = state.used + cap;
  // Singleton-consistency passes first: on dense grids they keep forcing
  // cells long after plain search starts thrashing. Only when a pass
  // stalls does search get the rest of the allowance; search itself adds
  // sound deductions to the root, so the passes may move again afterwards.
  for (let cycle = 0; cycle < 3 && !job.found && state.used < state.hardCap; cycle++) {
    let rounds = 0;
    let dead = false;
    while (state.used < state.hardCap && rounds < 24) {
      state.budget = Math.min(state.used + 60000, state.hardCap);
      const applied = sacRound(root, state);
      trackBest(root, state);
      rounds++;
      if (applied <= 0) break;
      if (cycle === 0 && rounds === 1 && applied <= 2) { dead = true; break; }
    }
    if (dead || state.used >= state.hardCap) break;
    job.found = attempt(root, state, state.hardCap - state.used);
    trackBest(root, state);
  }
  poolUsed += state.used - startUsed;
}

for (const job of jobs) {
  const { id, puzzle, root, state } = job;
  const grid = job.found ? job.found.grid : (state.bestGrid ?? root.grid);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), render(grid, puzzle.w, puzzle.h));
}
