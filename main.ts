import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0;
const F = 1;
const E = 2;
let BUDGET = 150000;
function N(text) {
  const ls = text.trim().split('\n');
  const [W, H] = ls[0].split(' ').map(Number);
  const clue = (s) =>
    s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number);
  return {
    W: W,
    H: H,
    rows: ls.slice(1, 1 + (H)).map(clue),
    cols: ls.slice(1 + (H), 1 + (H) + (W)).map(clue),
  };
}
let SC = null;
function Z(L, k) {
  if (!SC || SC.L < L || SC.K < k) {
    SC = {
      eb: new Int32Array(L + 1),
      fb: new Int32Array(L + 1),
      fwd: new Uint8Array((k + 1) * (L + 1)),
      bwd: new Uint8Array((k + 1) * (L + 2)),
      ce: new Uint8Array(L),
      fm: new Int32Array(L + 1),
      L,
      K: k,
    };
  }
  return SC;
}
function S(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const s = Z(L, k);
  const { eb, fb, fwd, bwd, ce, fm } = s;
  eb.fill(0);
  fb.fill(0);
  fwd.fill(0);
  bwd.fill(0);
  ce.fill(0);
  fm.fill(0);
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i] + (line[i] === E ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === F ? 1 : 0);
  }
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== F;
      const st = i - len;
      if (!ok && st >= 0 && eb[i] - eb[st] === 0) {
        ok =
          j === 1
            ? fwd[st] === 1
            : st >= 1 && line[st - 1] !== F && fwd[prev + st - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = fb[L] - fb[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && eb[e] - eb[i] === 0) {
        ok =
          j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== F && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  for (let c = 0; c < L; c++) {
    ce[c] = 0;
    if (line[c] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        ce[c] = 1;
        break;
      }
    }
  }
  for (let i = 0; i <= L; i++) fm[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let st = 0; st + len <= L; st++) {
      if (eb[st + len] - eb[st] !== 0) continue;
      const left =
        j === 0
          ? fwd[st] === 1
          : st >= 1 && line[st - 1] !== F && fwd[j * W1 + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      const right =
        j === k - 1
          ? bwd[k * W2 + e] === 1
          : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fm[st]++;
      fm[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fm[c];
    const f = run > 0;
    const e = ce[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}
let RB = new Int8Array(0);
let RO = new Int8Array(0);
let CB = new Int8Array(0);
let CO = new Int8Array(0);
let TD = new Uint8Array(0);
let TC = new Uint8Array(0);
function T(
  p,
  g,
  budget,
  dr,
  dc,
) {
  const { W, H, rows, cols } = p;
  const rd = dr ?? new Uint8Array(H).fill(1);
  const cd = dc ?? new Uint8Array(W).fill(1);
  const rb = RB.subarray(0, W);
  const ro = RO.subarray(0, W);
  const cb = CB.subarray(0, H);
  const co = CO.subarray(0, H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        rb[x] = g[y * W + x];
        if (rb[x] === U) unk++;
      }
      if (unk === 0) continue;
      if (++budget.n > BUDGET) return 0;
      if (!S(rb, rows[y], ro)) return 2;
      for (let x = 0; x < W; x++) {
        if (ro[x] !== rb[x]) {
          g[y * W + x] = ro[x];
          cd[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        cb[y] = g[y * W + x];
        if (cb[y] === U) unk++;
      }
      if (unk === 0) continue;
      if (++budget.n > BUDGET) return 0;
      if (!S(cb, cols[x], co)) return 2;
      for (let y = 0; y < H; y++) {
        if (co[y] !== cb[y]) {
          g[y * W + x] = co[y];
          rd[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 0;
  return Y(p, g) ? 1 : 2;
}
function V(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === F) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}
function Y(p, g) {
  const { W, H, rows, cols } = p;
  const same = (a, b) =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++)
    if (!same(V(g.subarray(y * W, (y + 1) * W)), rows[y]))
      return false;
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = g[y * W + x];
    if (!same(V(col), cols[x])) return false;
  }
  return true;
}
function M(
  p,
  g,
  cell,
  v,
  budget,
) {
  const ng = g.slice();
  ng[cell] = v;
  TD.fill(0);
  TC.fill(0);
  TD[(cell / p.W) | 0] = 1;
  TC[cell % p.W] = 1;
  return { g: ng, s: T(p, ng, budget, TD, TC) };
}
function K(p, g, budget) {
  let r = T(p, g, budget);
  if (r !== 0) return r;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      const a = M(p, g, cell, F, budget);
      if (a.s === 1) {
        g.set(a.g);
        return 1;
      }
      const b = M(p, g, cell, E, budget);
      if (budget.n > BUDGET) return 0;
      if (b.s === 1 && a.s === 2) {
        g.set(b.g);
        return 1;
      }
      if (a.s === 2 && b.s === 2) return 2;
      let changed = false;
      if (a.s === 2) {
        g.set(b.g);
        changed = true;
      } else if (b.s === 2) {
        g.set(a.g);
        changed = true;
      } else {
        for (let i = 0; i < g.length; i++) {
          if (g[i] === U && a.g[i] !== U && a.g[i] === b.g[i]) {
            g[i] = a.g[i];
            changed = true;
          }
        }
        if (changed) {
          r = T(p, g, budget);
          if (r !== 0) return r;
        }
      }
      if (changed) moved = true;
    }
  }
  return 0;
}
function Q(p, g) {
  const { W, H } = p;
  let best = -1;
  let bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++)
      if (g[y * W + x] === U) {
        n++;
        if (first < 0) first = y * W + x;
      }
    if (n > 0 && n < bestN) {
      bestN = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++)
      if (g[y * W + x] === U) {
        n++;
        if (first < 0) first = y * W + x;
      }
    if (n > 0 && n < bestN) {
      bestN = n;
      best = first;
    }
  }
  return best;
}
function P(p) {
  BUDGET = p.W * p.H > 3000 ? 60000 : 150000;
  const budget = { n: 0 };
  if (RB.length < p.W) RB = new Int8Array(p.W);
  if (RO.length < p.W) RO = new Int8Array(p.W);
  if (CB.length < p.H) CB = new Int8Array(p.H);
  if (CO.length < p.H) CO = new Int8Array(p.H);
  if (TD.length < p.H) TD = new Uint8Array(p.H);
  if (TC.length < p.W) TC = new Uint8Array(p.W);
  const g = new Int8Array(p.W * p.H);
  const r = K(p, g, budget);
  if (r !== 0) return g;
  const visit = (grid) => {
    if (budget.n > BUDGET) return null;
    const s = T(p, grid, budget);
    if (budget.n > BUDGET || s === 2) return null;
    if (s === 1) return grid;
    const cell = Q(p, grid);
    for (const v of [F, E]) {
      const ng = grid.slice();
      ng[cell] = v;
      const hit = visit(ng);
      if (hit) return hit;
      if (budget.n > BUDGET) return null;
    }
    return null;
  };
  return visit(g) ?? g;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const p = N(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = P(p);
  const rows = [];
  for (let y = 0; y < p.H; y++) {
    let s = '';
    for (let x = 0; x < p.W; x++) s += g[y * p.W + x] === F ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}