// Nonogram solver: exact line solving (DP), failed-literal probing and depth-first search with a trail.
// Deterministic: all limits are counted in work units, never in wall-clock time.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

class Budget extends Error {}

function parse(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const cl = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { w, h, rows: lines.slice(1, 1 + h).map(cl), cols: lines.slice(1 + h, 1 + h + w).map(cl) };
}

function makeSolver(p, opts) {
  const PICK = opts.pick, CAP = opts.cap;
  const { w, h } = p;
  const nl = h + w;
  const clues = [...p.rows, ...p.cols];
  const base = new Int32Array(nl), stride = new Int32Array(nl), len = new Int32Array(nl);
  for (let r = 0; r < h; r++) { base[r] = r * w; stride[r] = 1; len[r] = w; }
  for (let c = 0; c < w; c++) { base[h + c] = c; stride[h + c] = w; len[h + c] = h; }
  const g = new Uint8Array(w * h); // 0 unknown, 1 filled, 2 empty
  const trail = new Int32Array(w * h + 8);
  let tl = 0;
  const inq = new Uint8Array(nl);
  const queue = new Int32Array(nl * 2 + 4);
  let qh = 0, qt = 0, qn = 0;
  const unk = new Int32Array(nl); // unknown count per line
  for (let l = 0; l < nl; l++) unk[l] = len[l];
  const maxN = Math.max(w, h) + 2, maxK = Math.max(...clues.map((c) => c.length)) + 2;
  const A = new Uint8Array(maxK * maxN), B = new Uint8Array(maxK * maxN);
  const buf = new Uint8Array(maxN), nf = new Int32Array(maxN), pf = new Int32Array(maxN);
  const diff = new Int32Array(maxN), em = new Uint8Array(maxN);
  let work = 0;
  let limit = Infinity;

  function enqueue(l) { if (!inq[l]) { inq[l] = 1; queue[qt] = l; qt = (qt + 1) % queue.length; qn++; } }

  function setCell(idx, v, l1, l2) {
    g[idx] = v; trail[tl++] = idx;
    const r = (idx / w) | 0, c = idx - r * w;
    unk[r]--; unk[h + c]--;
    if (r !== l1) enqueue(r);
    if (h + c !== l1) enqueue(h + c);
  }

  // returns false on contradiction
  function solveLine(l) {
    const n = len[l], clue = clues[l], k = clue.length, b0 = base[l], st = stride[l];
    if (unk[l] === 0) {
      // verify
      let run = 0, bi = 0;
      for (let i = 0; i < n; i++) {
        if (g[b0 + i * st] === 1) run++;
        else if (run) { if (clue[bi++] !== run) return false; run = 0; }
      }
      if (run) { if (clue[bi++] !== run) return false; }
      return bi === k;
    }
    work += n * (k + 1);
    if (work > limit) throw new Budget();
    nf[0] = 0; pf[0] = 0;
    for (let i = 0; i < n; i++) {
      const v = g[b0 + i * st]; buf[i] = v;
      nf[i + 1] = nf[i] + (v === 2 ? 1 : 0); pf[i + 1] = pf[i] + (v === 1 ? 1 : 0);
    }
    const W = n + 2;
    // forward
    for (let j = 0; j <= n; j++) A[j] = pf[j] === 0 ? 1 : 0;
    for (let i = 1; i <= k; i++) {
      const L = clue[i - 1], o = i * W, po = (i - 1) * W;
      A[o] = 0;
      for (let j = 1; j <= n; j++) {
        let v = 0;
        if (buf[j - 1] !== 1 && A[o + j - 1]) v = 1;
        else {
          const s = j - L;
          if (s >= 0 && nf[j] === nf[s]) {
            if (s === 0) v = i === 1 ? 1 : 0;
            else v = buf[s - 1] !== 1 && A[po + s - 1] ? 1 : 0;
          }
        }
        A[o + j] = v;
      }
    }
    if (!A[k * W + n]) return false;
    // backward: B[i][j] blocks i..k-1 within [j,n)
    {
      const o = k * W;
      for (let j = 0; j <= n; j++) B[o + j] = pf[n] === pf[j] ? 1 : 0;
      B[o + n + 1] = 0;
    }
    for (let i = k - 1; i >= 0; i--) {
      const L = clue[i], o = i * W, no = (i + 1) * W;
      B[o + n] = 0; B[o + n + 1] = 0;
      for (let j = n - 1; j >= 0; j--) {
        let v = 0;
        if (buf[j] !== 1 && B[o + j + 1]) v = 1;
        else {
          const e = j + L;
          if (e <= n && nf[e] === nf[j]) {
            if (e === n) v = i === k - 1 ? 1 : 0;
            else v = buf[e] !== 1 && B[no + e + 1] ? 1 : 0;
          }
        }
        B[o + j] = v;
      }
    }
    for (let i = 0; i <= n; i++) diff[i] = 0;
    for (let i = 0; i < k; i++) {
      const L = clue[i], o = i * W, no = (i + 1) * W;
      for (let s = 0; s + L <= n; s++) {
        const e = s + L;
        if (nf[e] !== nf[s]) { continue; }
        let ok;
        if (s === 0) ok = i === 0; else ok = buf[s - 1] !== 1 && A[o + s - 1] === 1;
        if (!ok) continue;
        if (e === n) ok = i === k - 1; else ok = buf[e] !== 1 && B[no + e + 1] === 1;
        if (ok) { diff[s]++; diff[e]--; }
      }
    }
    let run = 0, changed = false;
    for (let c = 0; c < n; c++) {
      run += diff[c];
      if (buf[c] !== 0) continue;
      const canFill = run > 0;
      let canEmpty = false;
      for (let i = 0; i <= k; i++) if (A[i * W + c] && B[i * W + c + 1]) { canEmpty = true; break; }
      if (canFill && !canEmpty) { setCell(b0 + c * st, 1, l, 0); changed = true; }
      else if (!canFill && canEmpty) { setCell(b0 + c * st, 2, l, 0); changed = true; }
      else if (!canFill && !canEmpty) return false;
    }
    return true;
  }

  function clearQueue() { while (qn > 0) { inq[queue[qh]] = 0; qh = (qh + 1) % queue.length; qn--; } }

  function propagate() {
    while (qn > 0) {
      const l = queue[qh]; qh = (qh + 1) % queue.length; qn--; inq[l] = 0;
      if (!solveLine(l)) { clearQueue(); return false; }
    }
    return true;
  }

  function undo(mark) {
    while (tl > mark) {
      const idx = trail[--tl];
      g[idx] = 0;
      const r = (idx / w) | 0, c = idx - r * w;
      unk[r]++; unk[h + c]++;
    }
  }

  function assign(idx, v) {
    const r = (idx / w) | 0, c = idx - r * w;
    setCell(idx, v, -1, 0);
    return propagate();
  }

  let nodes = 0, conflicts = 0, probes = 0;
  let bestIdx = -1, bestVal = 1;
  const lineMark = new Int32Array(nl);
  let stamp = 0;
  const cand = new Int32Array(w * h);

  // fallback branching: first unknown cell of the line with the fewest unknown cells (PICK 0)
  // or of the line with the smallest slack per decided cell (PICK 1)
  function pickCheap() {
    let bestL = -1, bs = Infinity;
    for (let l = 0; l < nl; l++) {
      if (unk[l] === 0) continue;
      let sc;
      if (PICK === 0) sc = unk[l];
      else {
        const clue = clues[l];
        let sum = 0; for (let i = 0; i < clue.length; i++) sum += clue[i] + 1;
        sc = (len[l] - sum + 1) / (1 + len[l] - unk[l]);
      }
      if (sc < bs) { bs = sc; bestL = l; }
    }
    if (bestL < 0) return -1;
    const b0 = base[bestL], st = stride[bestL];
    for (let i = 0; i < len[bestL]; i++) if (g[b0 + i * st] === 0) return b0 + i * st;
    return -1;
  }

  // incremental failed-literal probing of the unknown cells in lines changed since trail position `from`
  function probeLocal(from) {
    let bs = -1; bestIdx = -1; bestVal = 1;
    for (;;) {
      stamp++;
      let nc = 0;
      const end = tl;
      for (let t = from; t < end; t++) {
        const idx = trail[t];
        const r = (idx / w) | 0, c = idx - r * w;
        for (let q = 0; q < 2; q++) {
          const l = q === 0 ? r : h + c;
          if (lineMark[l] === stamp) continue;
          lineMark[l] = stamp;
          if (unk[l] === 0) continue;
          const b0 = base[l], st = stride[l];
          for (let i = 0; i < len[l]; i++) {
            const id2 = b0 + i * st;
            if (g[id2] === 0 && nc < cand.length) cand[nc++] = id2;
          }
        }
      }
      from = end;
      if (nc === 0) return true;
      if (nc > CAP) {
        const arr = Array.from(cand.subarray(0, nc));
        const key = (i) => unk[(i / w) | 0] + unk[h + (i % w)];
        arr.sort((a, b) => key(a) - key(b) || a - b);
        nc = CAP; for (let i = 0; i < nc; i++) cand[i] = arr[i];
      }
      let progress = false;
      for (let q = 0; q < nc; q++) {
        const idx = cand[q];
        if (g[idx] !== 0) continue;
        const mark = tl;
        probes++;
        const okF = assign(idx, 1); const n1 = tl - mark; undo(mark);
        const okE = assign(idx, 2); const n2 = tl - mark; undo(mark);
        if (!okF && !okE) return false;
        if (!okF) { if (!assign(idx, 2)) return false; progress = true; continue; }
        if (!okE) { if (!assign(idx, 1)) return false; progress = true; continue; }
        const sc = n1 * n2 + n1 + n2;
        if (sc > bs) { bs = sc; bestIdx = idx; bestVal = n1 >= n2 ? 1 : 2; }
      }
      if (!progress) return true;
      bs = -1; bestIdx = -1;
    }
  }

  function dfs(from) {
    nodes++;
    if (!probeLocal(from)) return false;
    let idx = bestIdx, v = bestVal;
    if (idx < 0 || g[idx] !== 0) { idx = pickCheap(); v = 1; }
    if (idx < 0) return true;
    for (let t = 0; t < 2; t++) {
      const val = t === 0 ? v : 3 - v;
      const mark = tl;
      if (assign(idx, val) && dfs(mark)) return true;
      conflicts++;
      undo(mark);
    }
    return false;
  }

  // 1 solved, 0 proved unsolvable, -1 out of budget
  function solve(lim) {
    limit = lim;
    for (let l = 0; l < nl; l++) enqueue(l);
    try {
      if (!propagate()) return 0;
      return dfs(0) ? 1 : 0;
    } catch (e) { if (!(e instanceof Budget)) throw e; return -1; }
  }
  return { solve, g, work: () => work, stats: () => ({ work, nodes, conflicts, probes }) };
}

function gridText(p, g) {
  const rows = [];
  for (let r = 0; r < p.h; r++) {
    let s = '';
    for (let c = 0; c < p.w; c++) s += g[r * p.w + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')));
const TOTAL = 2.0e9; // whole-run budget in work units (not time)
// attempts: [pick heuristic, probe candidate cap, work cap per puzzle]
const ROUNDS = [[1, 400, 120e6], [0, 400, 300e6], [1, 150, 600e6], [0, 1000, 1.2e9], [1, 400, 3e9]];
const order = ids.map((_, i) => i).sort((a, b) => puzzles[a].w * puzzles[a].h - puzzles[b].w * puzzles[b].h || a - b);
const answers = new Array(ids.length).fill(null);
let used = 0;
outer: for (const [pick, cap, per] of ROUNDS) {
  for (const i of order) {
    if (answers[i]) continue;
    const room = TOTAL - used;
    if (room <= 0) break outer;
    const s = makeSolver(puzzles[i], { pick, cap });
    const r = s.solve(Math.min(per, room));
    used += s.work();
    if (false) console.error(ids[i], `${puzzles[i].w}x${puzzles[i].h}`, r === 1 ? 'solved' : r === 0 ? 'fail' : 'budget', JSON.stringify(s.stats()), 'pick', pick);
    if (r === 1) answers[i] = s.g;
  }
}
if (false) console.error('total work', used);
for (let i = 0; i < ids.length; i++) {
  mkdirSync(join(O, ids[i]), { recursive: true });
  writeFileSync(join(O, ids[i], 'solution.txt'), gridText(puzzles[i], answers[i] ?? new Uint8Array(puzzles[i].w * puzzles[i].h)));
}
