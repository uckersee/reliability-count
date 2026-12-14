"""Generator for the step-by-step tables checked by ReliabilityCount/Frontier.lean.

For a graph (n nodes, link list E, node order) it
  1. builds the instruction list (links in arrival order, a node is retired when its links are done),
  2. computes for every step the table of groupings (packed labels) with the value "ways to finish"
     (all counts packed in base 2^64) and the hint table that names the rows of the next table,
  3. re-checks every row condition exactly as the Lean file states it (FinOK, LinkOK, RetOK),
  4. writes Lean modules: tables as hex literals and one kernel check per step.
Usage: python3 scripts/gen_frontier.py <repository root>   (plain Python 3, no packages)
"""
import sys, re, json, os

B = 1 << 64


def make_prog(order, E, n):
    pos = {v: i for i, v in enumerate(order)}
    left = {v: 0 for v in range(n)}
    for a, b in E:
        left[a] += 1; left[b] += 1
    prog = []; retired = []
    for v in order:
        for (a, b) in E:
            if (a == v and pos[b] < pos[v]) or (b == v and pos[a] < pos[v]):
                prog.append(('L', a, b)); left[a] -= 1; left[b] -= 1
                for x in (a, b):
                    if left[x] == 0:
                        prog.append(('R', x)); retired.append(x)
    assert prog[-1][0] == 'R'
    last = prog[-1][1]; prog = prog[:-1]
    rank = {v: i for i, v in enumerate(retired)}
    assert len(rank) == n and n <= 32
    return prog, rank, last


def mergeK(K, a, b):
    la, lb = K[a], K[b]
    if la == lb:
        return K
    mx, mn = max(la, lb), min(la, lb)
    return tuple(mx if x == mn else x for x in K)


def tables(prog, rank, last, n):
    sts = [[tuple(rank[i] for i in range(n))]]
    for ins in prog:
        new = set()
        for K in sts[-1]:
            if ins[0] == 'L':
                new.add(K); new.add(mergeK(K, ins[1], ins[2]))
            else:
                x = ins[1]
                if sum(1 for y in K if y == K[x]) >= 2:
                    K2 = list(K); K2[x] = K[last]; new.add(tuple(K2))
        sts.append(sorted(new))
    vals = [None] * len(sts)
    vals[-1] = {K: (1 if len(set(K)) == 1 else 0) for K in sts[-1]}
    hints = [None] * len(sts)
    for t in range(len(prog) - 1, -1, -1):
        ins = prog[t]; nv = {}; idx = {K: i for i, K in enumerate(sts[t + 1])}; H = []
        val = vals[t + 1]
        for K in sts[t]:
            if ins[0] == 'L':
                K2 = mergeK(K, ins[1], ins[2])
                nv[K] = val[K] + B * val[K2]; H += [idx[K], idx[K2]]
            else:
                x = ins[1]
                if sum(1 for y in K if y == K[x]) >= 2:
                    K2 = list(K); K2[x] = K[last]; K2 = tuple(K2)
                    nv[K] = val[K2]; H.append(idx[K2])
                else:
                    nv[K] = 0; H.append(0)
        vals[t] = nv; hints[t] = H
    return sts, vals, hints


def pack(entries, w):
    T = 0
    for j, e in enumerate(entries):
        assert 0 <= e < (1 << w)
        T |= e << (w * j)
    return T


# the Lean definitions, word for word
def rd(T, w, j): return (T >> (w * j)) & ((1 << w) - 1)
def dg(K, i): return K // 32 ** i % 32


def build(prog, rank, last, n):
    sts, vals, hints = tables(prog, rank, last, n)
    T = len(prog); tabs = []
    for t in range(T + 1):
        keys = [sum(l << (5 * i) for i, l in enumerate(K)) for K in sts[t]]
        vs = [vals[t][K] for K in sts[t]]
        w = max(1, max(v.bit_length() for v in vs))
        d = dict(m=len(keys), w=w, KT=pack(keys, 5 * n), VT=pack(vs, w))
        if t < T:
            hw = max(1, (len(sts[t + 1]) - 1).bit_length())
            d['hw'] = hw; d['HT'] = pack(hints[t], hw)
        tabs.append(d)
    return tabs


def check(prog, last, n, tabs):
    """Every row condition as in ReliabilityFrontier.lean."""
    T = len(prog); kw = 5 * n
    f = tabs[T]
    for j in range(f['m']):
        K = rd(f['KT'], kw, j); same = all(dg(K, i) == dg(K, 0) for i in range(n))
        assert (same and rd(f['VT'], f['w'], j) == 1) or (not same and rd(f['VT'], f['w'], j) == 0)
    for t in range(T):
        c, nx = tabs[t], tabs[t + 1]; ins = prog[t]
        for j in range(c['m']):
            K = rd(c['KT'], kw, j); V = rd(c['VT'], c['w'], j)
            if ins[0] == 'L':
                a, b = ins[1], ins[2]
                i1 = rd(c['HT'], c['hw'], 2 * j); i2 = rd(c['HT'], c['hw'], 2 * j + 1)
                assert i1 < nx['m'] and i2 < nx['m']
                assert rd(nx['KT'], kw, i1) == K
                K2 = rd(nx['KT'], kw, i2)
                o1 = all(dg(K2, i) == (dg(K, a) if dg(K, i) == dg(K, b) else dg(K, i)) for i in range(n))
                o2 = all(dg(K2, i) == (dg(K, b) if dg(K, i) == dg(K, a) else dg(K, i)) for i in range(n))
                assert o1 or o2
                assert V == rd(nx['VT'], nx['w'], i1) + B * rd(nx['VT'], nx['w'], i2)
            else:
                x = ins[1]; y = last
                alone = all(dg(K, i) != dg(K, x) for i in range(n) if i != x)
                if alone:
                    assert V == 0
                else:
                    h = rd(c['HT'], c['hw'], j); assert h < nx['m']
                    K2 = rd(nx['KT'], kw, h)
                    assert all(dg(K2, i) == dg(K, i) for i in range(n) if i != x)
                    assert dg(K2, x) == dg(K2, y)
                    assert V == rd(nx['VT'], nx['w'], h)
    K0 = rd(tabs[0]['KT'], kw, 0)
    assert tabs[0]['m'] == 1 and len({dg(K0, i) for i in range(n)}) == n
    return True


def hx(v): return '0x%x' % v


def emit_steps(p, n, prog, last, tabs, ts, npos):
    """Lean text for the steps in ts (descending)."""
    T = len(prog); out = []
    nl = lambda t: sum(1 for i in prog[t:] if i[0] == 'L')
    FT = f'Fin {n} × Fin {n}'
    for t in ts:
        c = tabs[t]; k = nl(t) if t < T else 0
        out.append(f'/-! ### Step {t}' + (' (after the last link)' if t == T else
                   (f': link {prog[t][1]} — {prog[t][2]}' if prog[t][0] == 'L' else f': node {prog[t][1]} is retired')) + ' -/\n')
        if t == T:
            out.append(f'@[reducible] def {p}FL0 : List ({FT}) := []\n')
        elif prog[t][0] == 'L':
            out.append(f'@[reducible] def {p}FL{k} : List ({FT}) := ({prog[t][1]}, {prog[t][2]}) :: {p}FL{k-1}\n')
        out.append(f'def {p}_KT{t} : ℕ := {hx(c["KT"])}\n')
        out.append(f'def {p}_VT{t} : ℕ := {hx(c["VT"])}\n')
        if t < T:
            out.append(f'def {p}_HT{t} : ℕ := {hx(c["HT"])}\n')
        cur = f'{p}_KT{t} {p}_VT{t}'
        if t == T:
            out.append(f'set_option maxRecDepth 100000 in\ntheorem {p}_chk{t} : ∀ j, j < {c["m"]} → FinOK {n} {cur} {c["w"]} j := by\n  decide +kernel\n')
            out.append(f'theorem {p}_tab{t} : Tab {n} {p}FL0 {cur} {c["m"]} {c["w"]} :=\n  tab_final {npos} {cur} {c["m"]} {c["w"]} {p}_chk{t}\n')
            continue
        nx = tabs[t + 1]
        nxt = f'{p}_KT{t+1} {p}_VT{t+1} {nx["m"]} {nx["w"]} {p}_HT{t} {c["hw"]}'
        if prog[t][0] == 'L':
            a, b = prog[t][1], prog[t][2]
            out.append(f'set_option maxRecDepth 100000 in\ntheorem {p}_chk{t} : ∀ j, j < {c["m"]} →\n'
                       f'    LinkOK {n} ({a} : Fin {n}).val ({b} : Fin {n}).val {cur} {c["w"]} {nxt} j := by\n  decide +kernel\n')
            out.append(f'theorem {p}_tab{t} : Tab {n} {p}FL{k} {cur} {c["m"]} {c["w"]} :=\n'
                       f'  tab_link {npos} ({a} : Fin {n}) ({b} : Fin {n}) {p}FL{k-1} {cur} {c["m"]} {c["w"]} {nxt}\n'
                       f'    {p}_tab{t+1} {p}_chk{t}\n')
        else:
            x = prog[t][1]
            out.append(f'theorem {p}_free{t} : ∀ e ∈ {p}FL{k}, e.1.val ≠ {x} ∧ e.2.val ≠ {x} := by\n  decide +kernel\n')
            out.append(f'set_option maxRecDepth 100000 in\ntheorem {p}_chk{t} : ∀ j, j < {c["m"]} →\n'
                       f'    RetOK {n} {x} {last} {cur} {c["w"]} {nxt} j := by\n  decide +kernel\n')
            out.append(f'theorem {p}_tab{t} : Tab {n} {p}FL{k} {cur} {c["m"]} {c["w"]} :=\n'
                       f'  tab_ret {npos} {x} {last} (by decide) (by decide) (by decide) {p}FL{k} {p}_free{t}\n'
                       f'    {cur} {c["m"]} {c["w"]} {nxt}\n    {p}_tab{t+1} {p}_chk{t}\n')
    return '\n'.join(out)


def chunks(prog, tabs, target):
    """Steps T, T-1, …, 0 cut into modules of about `target` rows."""
    T = len(prog); res = [[]]; rows = 0
    for t in range(T, -1, -1):
        if rows >= target and res[-1]:
            res.append([]); rows = 0
        res[-1].append(t); rows += tabs[t]['m']
    return res


HEAD = '''/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
{title}
GENERATED by scripts/gen_frontier.py; do not edit by hand. The tables are computed outside
Lean; Lean checks every row of every table against the table of the next step
(`ReliabilityCount/Frontier.lean`), by kernel computation on the literal numbers.
-/
'''


def greedy_order(n, E, start):
    nb = {v: set() for v in range(n)}
    for a, b in E:
        nb[a].add(b); nb[b].add(a)
    order, done = [start], {start}
    while len(order) < n:
        def cost(c):
            d = done | {c}
            return (sum(1 for v in d if any(w not in d for w in nb[v])), c)
        nxt = min((c for c in range(n) if c not in done), key=cost)
        order.append(nxt); done.add(nxt)
    return order


def main(root):
    here = os.path.dirname(os.path.abspath(__file__))
    summary = {}
    # ---------------- Petersen (small test of the same machinery) ----------------
    src = open(os.path.join(root, 'ReliabilityCount/Petersen/Count.lean')).read()
    blk = src[src.index('def petL'):src.index('def petCounts')]
    E = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', blk)]
    cnt = [int(x) for x in re.findall(r'\d+', src[src.index('def petCounts'):].split(':=')[1].split(']')[0])]
    n = 10; order = greedy_order(n, E, 0)
    prog, rank, last = make_prog(order, E, n); tabs = build(prog, rank, last, n); check(prog, last, n, tabs)
    g0 = rd(tabs[0]['VT'], tabs[0]['w'], 0)
    assert [(g0 >> (64 * k)) & (B - 1) for k in range(16)] == cnt and g0 < B ** 16
    T = len(prog)
    body = HEAD.format(title='Petersen graph: the counts of connecting link sets once more, now by step-by-step checked tables\n'
                       '(the method used for the icosidodecahedral graph, tested here on the small graph; the result\n'
                       'agrees with `petCounts`, which the kernel found by visiting all 2 ^ 15 link sets).')
    body += 'import ReliabilityCount.Frontier\nimport ReliabilityCount.Petersen.Count\n\nopen SimpleGraph\n\nnamespace RelCount\n\n'
    body += emit_steps('pet', n, prog, last, tabs, list(range(T, -1, -1)), 'ten_pos')
    body += f'''
/-! ### The result -/

theorem petersen10_adj_petFL :
    ∀ a b : Fin 10, petersen10.Adj a b ↔ ((a, b) ∈ petFL15 ∨ (b, a) ∈ petFL15) := by
  decide +kernel

theorem petFL_nodup : (petFL15.map toSym).Nodup := by
  decide +kernel

theorem petFL_length : petFL15.length ≤ 63 := by
  decide +kernel

theorem pet_inj : ∀ i, i < 10 → ∀ j, j < 10 →
    dg (rd pet_KT0 50 0) i = dg (rd pet_KT0 50 0) j → i = j := by
  decide +kernel

theorem pet_digits : ∀ k, k < 16 →
    rd pet_VT0 {tabs[0]['w']} 0 / 18446744073709551616 ^ k % 18446744073709551616 = look petCounts k := by
  decide +kernel

/-- **Petersen, by tables**: the counter over the links in table order gives `petCounts` again. -/
theorem petersen10_frontier_count (k : ℕ) (hk : k < 16) :
    look (cntL petFL15 (upFrom 0 10) 0) k = look petCounts k :=
  (counts_of_tab ten_pos petersen10 petFL15 petFL_nodup
    (edgeFinset_eq_of_list petersen10 petFL15 petersen10_adj_petFL) petFL_length
    pet_KT0 pet_VT0 1 {tabs[0]['w']} (by decide) pet_tab0 pet_inj k).trans (pet_digits k hk)

end RelCount
'''
    open(os.path.join(root, 'ReliabilityCount/Petersen/Frontier.lean'), 'w').write(body)
    summary['petersen'] = dict(steps=T, rows=sum(t['m'] for t in tabs), peak=max(t['m'] for t in tabs))

    # ---------------- icosidodecahedral graph ----------------
    src = open(os.path.join(root, 'ReliabilityCount/Icosidodecahedron/Graph.lean')).read()
    blk = src[src.index('def icoEdges'):src.index('def icosidodecahedron ')]
    E = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', blk)]
    n = 30; order = json.load(open(os.path.join(here, 'frontier_order_icosidodecahedron.json')))['order']
    prog, rank, last = make_prog(order, E, n); tabs = build(prog, rank, last, n); check(prog, last, n, tabs)
    T = len(prog); g0 = rd(tabs[0]['VT'], tabs[0]['w'], 0)
    counts = [(g0 >> (64 * k)) & (B - 1) for k in range(61)]
    assert g0 < B ** 61
    parts = chunks(prog, tabs, 1500); mods = []
    for ci, ts in enumerate(parts, 1):
        name = f'Frontier{ci}'
        body = HEAD.format(title=f'Icosidodecahedral graph, all counts of connecting link sets: checked tables, part {ci} of {len(parts)} '
                           f'(steps {ts[0]} down to {ts[-1]} of {T}).')
        body += ('import ReliabilityCount.Frontier\n' if ci == 1 else f'import ReliabilityCount.Icosidodecahedron.Frontier{ci-1}\n')
        body += '\nnamespace RelCount\n\n'
        if ci == 1:
            body += 'theorem thirty_pos : 0 < 30 := by decide\n\n'
        body += emit_steps('ico', n, prog, last, tabs, ts, 'thirty_pos')
        body += '\nend RelCount\n'
        open(os.path.join(root, f'ReliabilityCount/Icosidodecahedron/{name}.lean'), 'w').write(body)
        mods.append((name, len(ts), sum(tabs[t]['m'] for t in ts), len(body)))
    summary['icosidodecahedron'] = dict(steps=T, rows=sum(t['m'] for t in tabs), peak=max(t['m'] for t in tabs), modules=mods,
                          w0=tabs[0]['w'], last=last, trees=counts[29], total=sum(counts))
    cl = ',\n  '.join(', '.join(str(c) for c in counts[i:i + 4]) for i in range(0, 61, 4))
    full = HEAD.format(title='Icosidodecahedral graph: the whole all-terminal reliability polynomial (`relPoly`),\nall 61 coefficients.\n'
                       f'The count of sets of exactly `k` working links that connect all 30 nodes is entry `k` of\n'
                       f'`icoCounts` (0 for `k < 29`; {counts[29]} spanning trees for `k = 29`; 1 for `k = 60`), and\n\n'
                       '  R = ∑ k, icoCounts[k] · p ^ k · q ^ (60 - k),   p = 1 - q,  q = X the link failure probability.\n\n'
                       f'There are 2 ^ 60 link sets, so they are not visited one by one: the tables of\n'
                       f'`ReliabilityCount/Icosidodecahedron/Frontier1` … `Frontier{len(parts)}` ({T} steps, {sum(t["m"] for t in tabs)} rows, at most '
                       f'{max(t["m"] for t in tabs)} rows per step) are checked row by row by the Lean kernel.')
    full += f'''import ReliabilityCount.Icosidodecahedron.Frontier{len(parts)}
import ReliabilityCount.Icosidodecahedron.Graph
import Mathlib.Algebra.BigOperators.Intervals

open SimpleGraph

namespace RelCount

/-- Number of link sets of the icosidodecahedral graph with exactly `k` working links that connect all 30 nodes,
`k = 0, …, 60`. -/
def icoCounts : List ℕ := [
  {cl}]

theorem icosidodecahedron_adj_icoFL :
    ∀ a b : Fin 30, icosidodecahedron.Adj a b ↔ ((a, b) ∈ icoFL60 ∨ (b, a) ∈ icoFL60) := by
  decide +kernel

theorem icoFL_nodup : (icoFL60.map toSym).Nodup := by
  decide +kernel

theorem icoFL_length : icoFL60.length = 60 := by
  decide +kernel

theorem icoFL_length_le : icoFL60.length ≤ 63 := by
  decide +kernel

theorem icosidodecahedron_edgeFinset_eq : icosidodecahedron.edgeFinset = (icoFL60.map toSym).toFinset :=
  edgeFinset_eq_of_list icosidodecahedron icoFL60 icosidodecahedron_adj_icoFL

/-- The single row of the first table carries 30 different labels. -/
theorem ico_inj : ∀ i, i < 30 → ∀ j, j < 30 →
    dg (rd ico_KT0 150 0) i = dg (rd ico_KT0 150 0) j → i = j := by
  decide +kernel

/-- The base-2 ^ 64 digits of the value in the first table are the entries of `icoCounts`. -/
theorem ico_digits : ∀ k, k < 61 →
    rd ico_VT0 {tabs[0]['w']} 0 / 18446744073709551616 ^ k % 18446744073709551616 = look icoCounts k := by
  decide +kernel

/-- The counter of `ReliabilityCount/Basic.lean`, for the links of the icosidodecahedral graph, gives
`icoCounts` (shown through the tables, not by running the counter). -/
theorem icosidodecahedron_count (k : ℕ) (hk : k < 61) :
    look (cntL icoFL60 (upFrom 0 30) 0) k = look icoCounts k :=
  (counts_of_tab thirty_pos icosidodecahedron icoFL60 icoFL_nodup icosidodecahedron_edgeFinset_eq icoFL_length_le
    ico_KT0 ico_VT0 1 {tabs[0]['w']} (by decide) ico_tab0 ico_inj k).trans (ico_digits k hk)

/-- **The counts**: for `k ≤ 60`, the number of sets of exactly `k` links of the
icosidodecahedral graph that connect all 30 nodes is entry `k` of `icoCounts`. -/
theorem icosidodecahedron_connected_count [DecidablePred (Conn 30)] (k : ℕ) (hk : k < 61) :
    (∑ S ∈ icosidodecahedron.edgeFinset.powerset, if Conn 30 S ∧ S.card = k then (1 : ℕ) else 0)
      = look icoCounts k := by
  rw [connected_count thirty_pos icosidodecahedron icoFL60 icoFL_nodup icosidodecahedron_edgeFinset_eq k]
  exact icosidodecahedron_count k hk

/-- **Spanning trees of the icosidodecahedral graph**: {counts[29]} sets of 29 links connect all 30 nodes. -/
theorem icosidodecahedron_spanning_tree_count [DecidablePred (Conn 30)] :
    (∑ S ∈ icosidodecahedron.edgeFinset.powerset, if Conn 30 S ∧ S.card = 29 then (1 : ℕ) else 0)
      = {counts[29]} :=
  (icosidodecahedron_connected_count 29 (by decide)).trans (by decide +kernel)

/-- **The whole polynomial, as a sum over the number `k` of working links.** -/
theorem icosidodecahedron_relPoly_sum :
    relPoly icosidodecahedron
      = ∑ k ∈ Finset.range 61,
          ((look icoCounts k : ℕ) : Polynomial ℤ) *
            ((1 - (Polynomial.X : Polynomial ℤ)) ^ k * (Polynomial.X : Polynomial ℤ) ^ (60 - k)) := by
  have h := relPoly_eq_count thirty_pos icosidodecahedron icoFL60 icoFL_nodup
    icosidodecahedron_edgeFinset_eq
  rw [icoFL_length] at h
  refine h.trans (Finset.sum_congr rfl fun k hk => ?_)
  have hk' : k < 61 := Finset.mem_range.mp hk
  rw [icosidodecahedron_count k hk']

end RelCount
'''
    open(os.path.join(root, 'ReliabilityCount/Icosidodecahedron/Count.lean'), 'w').write(full)
    summary['icosidodecahedron']['counts'] = counts
    json.dump(summary, open(os.path.join(here, 'frontier_summary.json'), 'w'), indent=1)
    print(json.dumps({k: (v if k != 'icosidodecahedron' else {kk: vv for kk, vv in v.items() if kk != 'counts'}) for k, v in summary.items()}, indent=1))


if __name__ == '__main__':
    main(sys.argv[1])
