#!/usr/bin/env python3
"""Tables for ReliabilityCount/Node/Count.lean: exact node-failure counts.

Usage: gen_nodecount.py <repository folder> <output folder> <graph> [<graph> ...]
       graphs: petersen ico

For each graph two table chains are written: `split` (counter `cnt`: the survivors stay joined)
and `silent` (counter `cntS`: every failed node keeps a surviving neighbour). The Python code
below repeats the Lean functions `mergeAll`, `retire1`, `canon`, `retireS1`, ... one for one; the
tables are only accepted by Lean if every row passes the kernel check, so a mistake here makes the
build fail, it cannot make a wrong theorem.

Settings used for the tables in this repository (kernel memory grows with the rows per theorem):
  Petersen: defaults (NC_CHUNK=2000, NC_FILE_ROWS=40000).
  icosidodecahedron: NC_CHUNK=250 NC_FILE_ROWS=14000 (split: two files A and B, about 5 GB of
  memory each when checked). With NC_CHUNK=2000 the kernel passed 13 GB and was stopped.
"""
import os, re, sys, itertools
from math import comb

BB = 1 << 64
GRAPHS = {  # name: (folder, link list name, theorem prefix, data prefix, graph constant)
    'petersen': ('Petersen', 'petEdges', 'petersen10', 'pet', 'petersen10'),
    'ico': ('Icosidodecahedron', 'icoEdges', 'icosidodecahedron', 'ico', 'icosidodecahedron'),
}
CHUNK = int(os.environ.get('NC_CHUNK', '2000'))      # rows per kernel theorem
FILE_ROWS = int(os.environ.get('NC_FILE_ROWS', '40000'))  # rows of checks per Lean file


def members(src, folder, name):
    t = open(os.path.join(src, 'ReliabilityCount', folder, 'Graph.lean')).read()
    m = re.search(r'def ' + name + r' : List \(ℕ × ℕ\) := \[(.*?)\]', t, re.S)
    return [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', m.group(1))]


def frontier_width(order, nb):
    pos = {v: i for i, v in enumerate(order)}
    w = 0
    for i in range(len(order)):
        done = set(order[:i + 1])
        w = max(w, sum(1 for x in done if any(y not in done for y in nb[x])))
    return w


def best_order(n, nb):
    best = None
    for start in range(n):
        order, done = [start], {start}
        while len(order) < n:
            cand = {y for x in done for y in nb[x] if y not in done} or (set(range(n)) - done)
            def cost(c):
                d2 = done | {c}
                return (sum(1 for x in d2 if any(y not in d2 for y in nb[x])), c)
            nxt = min(cand, key=cost)
            order.append(nxt); done.add(nxt)
        w = frontier_width(order, nb)
        if best is None or w < best[0]:
            best = (w, order)
    return best


def plan(n, mem):
    nb = [set() for _ in range(n)]
    for a, b in mem:
        nb[a].add(b); nb[b].add(a)
    _, order = best_order(n, nb)
    pos = {v: i for i, v in enumerate(order)}
    steps, rets, retired = [], [], set()
    for i, v in enumerate(order):
        E = sorted((w for w in nb[v] if pos[w] < i), key=pos.get)
        steps.append((v, E))
        done = set(order[:i + 1])
        R = sorted(x for x in done if x not in retired and all(y in done for y in nb[x]))
        retired |= set(R)
        rets.append(R)
    return nb, order, steps, rets

# ---------------------------------------------------------------- the Lean functions, in Python

def tb(A, c):
    return (A >> c) & 1 == 1


def merge(L, a, b):
    ca, cb = L[a], L[b]
    return tuple(ca if x == cb else x for x in L)


def mergeAll(A, v, L, E):
    for w in E:
        if tb(A, w):
            L = merge(L, v, w)
    return L


def canon(L):
    first = {}
    for i, x in enumerate(L):
        first.setdefault(x, i)
    return tuple(first[x] for x in L)


class Bad(Exception):
    pass


def retire1(n, fut, x, st):
    L, A = st
    if not tb(A, x):
        return st
    if any(z != x and tb(A, z) and L[z] == L[x] for z in range(n)):
        c = n + x
        if c in L:
            raise Bad('label not fresh')
        L2 = list(L); L2[x] = c
        return (tuple(L2), A ^ (1 << x))
    if any(y != x and tb(A, y) for y in range(n)):
        for q in fut:
            if any(i != q and L[i] == L[q] for i in range(n)):
                raise Bad('future node without its own label')
        return None          # zero
    return st


def nrm(n, fut, R, st):
    for x in R:
        st = retire1(n, fut, x, st)
        if st is None:
            return None
    return (canon(st[0]), st[1])


def okLeaf(n, A, L):
    al = [i for i in range(n) if tb(A, i)]
    return all(L[i] == L[al[0]] for i in al) if al else True


def anyAlive(Al, E):
    return any(tb(Al, w) for w in E)


def clearAll(Un, E):
    for w in E:
        if tb(Un, w):
            Un ^= 1 << w
    return Un


def nrmS(R, st):
    Al, Un = st
    for x in R:
        if tb(Un, x):
            return None
        if tb(Al, x):
            Al ^= 1 << x
    return (Al, Un)

# ---------------------------------------------------------------- tables

def build(n, steps, rets, kind):
    """tables[k]: dict state -> row index, for k = 0..n (state after k steps); values; hints."""
    if kind == 'split':
        init = (tuple(range(n)), 0)
    else:
        init = (0, 0)
    layers = [[init]]
    succ = []          # succ[k][j] = (state or None after fail, after survive) for rows of layer k
    for k, (v, E) in enumerate(steps):
        fut = [p[0] for p in steps[k + 1:]]
        R = rets[k]
        nxt, out = {}, []
        for st in layers[-1]:
            if kind == 'split':
                L, A = st
                f = nrm(n, fut, R, (L, A))
                s = nrm(n, fut, R, (mergeAll(A, v, L, E), A | (1 << v)))
            else:
                Al, Un = st
                f = nrmS(R, (Al, Un if anyAlive(Al, E) else Un | (1 << v)))
                s = nrmS(R, (Al | (1 << v), clearAll(Un, E)))
            for t in (f, s):
                if t is not None and t not in nxt:
                    nxt[t] = None
            out.append((f, s))
        succ.append(out)
        layers.append(sorted(nxt))
    idx = [{st: j for j, st in enumerate(layer)} for layer in layers]
    # values backwards
    vals = [None] * (n + 1)
    if kind == 'split':
        vals[n] = [1 if okLeaf(n, A, L) else 0 for (L, A) in layers[n]]
    else:
        vals[n] = [1 if Un == 0 else 0 for (Al, Un) in layers[n]]
    hints = [None] * n
    for k in range(n - 1, -1, -1):
        hv, hk = [], []
        for (f, s) in succ[k]:
            hf = 0 if f is None else idx[k + 1][f] + 1
            hs = 0 if s is None else idx[k + 1][s] + 1
            vf = 0 if f is None else vals[k + 1][hf - 1]
            vs = 0 if s is None else vals[k + 1][hs - 1]
            hv.append(BB * vf + vs)
            hk.append((hf, hs))
        vals[k] = hv
        hints[k] = hk
    return layers, vals, hints


def unpack_counts(V, n):
    return [(V >> (64 * k)) & (BB - 1) for k in range(n + 1)]


def brute(n, nb, kind):
    out = [0] * (n + 1)
    for F in range(1 << n):
        k = bin(F).count('1')
        alive = [i for i in range(n) if not F >> i & 1]
        if kind == 'split':
            ok = True
            if alive:
                seen, st = {alive[0]}, [alive[0]]
                while st:
                    x = st.pop()
                    for y in nb[x]:
                        if not F >> y & 1 and y not in seen:
                            seen.add(y); st.append(y)
                ok = len(seen) == len(alive)
        else:
            ok = all(any(not F >> y & 1 for y in nb[x]) for x in range(n) if F >> x & 1)
        out[k] += ok
    return out

# ---------------------------------------------------------------- Lean output

def pack(fields, w):
    t = 0
    for j, x in enumerate(fields):
        assert x < (1 << w)
        t |= x << (w * j)
    return t


def hexs(x):
    return hex(x)


def lean_list(E):
    return '[' + ', '.join(map(str, E)) + ']'


def write(src, out, gname, kind):
    folder, memname, tpre, dpre, gconst = GRAPHS[gname]
    mem = members(src, folder, memname)
    n = 1 + max(max(a, b) for a, b in mem)
    nb, order, steps, rets = plan(n, mem)
    layers, vals, hints = build(n, steps, rets, kind)
    counts = unpack_counts(vals[0][0], n)
    if n <= 20:
        assert counts == brute(n, nb, kind), 'brute force differs'
    b = max(1, (n - 1).bit_length())
    if kind == 'split':
        wk = n * b + n
        enc = lambda st: pack(list(st[0]), b) | (st[1] << (n * b))
        mk = (1 << b) - 1
    else:
        wk = 2 * n
        enc = lambda st: st[0] | (st[1] << n)
        mk = (1 << n) - 1
    P = dpre + ('Sp' if kind == 'split' else 'Si')       # data prefix
    rows = sum(len(l) for l in layers)
    print(f'{gname} {kind}: n={n} rows={rows} max layer={max(len(l) for l in layers)} counts={counts}', flush=True)
    # Lean text pieces, from the last step backwards (each step's theorem needs the next table)
    blocks = []
    def table_defs(k):
        keys = [enc(st) for st in layers[k]]
        wv = max(1, max(v.bit_length() for v in vals[k]))
        return keys, wv
    W = {}
    for k in range(n + 1):
        keys, wv = table_defs(k)
        W[k] = (keys, wv)
    head_kind = 'Sp' if kind == 'split' else 'Si'
    tabname = 'tabL' if kind == 'split' else 'tabS'
    gvname = 'gv ' + str(n) if kind == 'split' else 'gvS'
    decname = f'decL {n} {b} {mk}' if kind == 'split' else f'decS {n} {mk}'
    rowname = 'rowL' if kind == 'split' else 'rowS'
    text_steps = []
    # suffix definitions
    sfx = [f'@[reducible] def {P}S{n} : List (Nat × List Nat) := []']
    for k in range(n - 1, -1, -1):
        v, E = steps[k]
        sfx.append(f'@[reducible] def {P}S{k} : List (Nat × List Nat) := ({v}, {lean_list(E)}) :: {P}S{k + 1}')
    # final table
    keys, wv = W[n]
    final = [f'def {P}K{n} : Nat := {hexs(pack(keys, wk))}',
             f'def {P}V{n} : Nat := {hexs(pack(vals[n], wv))}',
             '',
             f'theorem {P}T{n} : Tab ({gvname} {P}S{n}) ({decname}) {P}K{n} {P}V{n} {wk} {wv} {len(keys)} :=',
             f'  {tabname}_final {n} {"" if kind != "split" else str(b) + " "}{mk} {P}K{n} {P}V{n} {wv} {len(keys)} (by decide +kernel)']
    step_blocks = []
    for k in range(n - 1, -1, -1):
        v, E = steps[k]
        R = rets[k]
        keysP, wvP = W[k]
        keysT, wv = W[k + 1]
        m, mP = len(keysT), len(keysP)
        wh = max(1, (m + 1).bit_length())
        hfields = []
        for hf, hs in hints[k]:
            hfields += [hf, hs]
        lines = []
        lines.append(f'/-! ### Step {k + 1} of {n}: node {v}, earlier neighbours {lean_list(E)}, retired {lean_list(R)} -/')
        lines.append('')
        if k > 0 or True:
            lines.append(f'def {P}K{k} : Nat := {hexs(pack(keysP, wk))}')
            lines.append(f'def {P}V{k} : Nat := {hexs(pack(vals[k], wvP))}')
        lines.append(f'def {P}H{k} : Nat := {hexs(pack(hfields, wh))}')
        lines.append('')
        if kind == 'split':
            args = f'{n} {b} {mk} {v} {lean_list(E)} {lean_list(R)} {P}S{k + 1} {P}K{k} {P}V{k} {wvP} {P}K{k + 1} {P}V{k + 1} {wv} {m} {P}H{k} {wh}'
        else:
            args = f'{n} {mk} {v} {lean_list(E)} {lean_list(R)} {P}K{k} {P}V{k} {wvP} {P}K{k + 1} {P}V{k + 1} {wv} {m} {P}H{k} {wh}'
        f = f'({rowname} {args})'
        # chunks
        chunks = []
        a = 0
        while a < mP:
            c = min(CHUNK, mP - a)
            chunks.append((a, c)); a += c
        for ci, (a, c) in enumerate(chunks):
            lines.append(f'theorem {P}C{k}_{ci} : chk {f} {a} {c} = true := by decide +kernel')
        # join
        acc = f'{P}C{k}_0'
        tot = chunks[0][1]
        for ci in range(1, len(chunks)):
            acc = f'(chk_join _ 0 {tot} {chunks[ci][1]} {acc} {P}C{k}_{ci})'
            tot += chunks[ci][1]
        lines.append('')
        if kind == 'split':
            lines.append(f'theorem {P}T{k} : Tab ({gvname} {P}S{k}) ({decname}) {P}K{k} {P}V{k} {wk} {wvP} {mP} :=')
            lines.append(f'  tabL_step {n} {b} {mk} {v} {lean_list(E)} {lean_list(R)} {P}S{k + 1}')
            lines.append(f'    (stepsLt_of {n} _ (by decide +kernel)) (stepsOk_of _ (by decide +kernel)) (retOk_of {n} _ _ (by decide +kernel))')
            lines.append(f'    {P}K{k} {P}V{k} {wvP} {P}K{k + 1} {P}V{k + 1} {wv} {m} {P}H{k} {wh} {mP} {P}T{k + 1} {acc}')
        else:
            lines.append(f'theorem {P}T{k} : Tab ({gvname} {P}S{k}) ({decname}) {P}K{k} {P}V{k} {wk} {wvP} {mP} :=')
            lines.append(f'  tabS_step {n} {mk} {v} {lean_list(E)} {lean_list(R)} {P}S{k + 1}')
            lines.append(f'    (retOk_of {n} _ _ (by decide +kernel))')
            lines.append(f'    {P}K{k} {P}V{k} {wvP} {P}K{k + 1} {P}V{k + 1} {wv} {m} {P}H{k} {wh} {mP} {P}T{k + 1} {acc}')
        lines.append('')
        step_blocks.append((mP, '\n'.join(lines)))
    return dict(n=n, b=b, mk=mk, wk=wk, P=P, sfx=sfx, final=final, steps=step_blocks, counts=counts,
                order=order, steps_list=steps, rets=rets, rows=rows, wv0=W[0][1], K0=pack(W[0][0], wk),
                V0=vals[0][0], kind=kind, folder=folder, tpre=tpre, gconst=gconst)


HEADER = '''/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
{title}
Generated by scripts/node/gen_nodecount.py; do not edit by hand. The tables are computed outside
Lean; Lean checks every row against the table of the next step (`ReliabilityCount/Node/Count.lean`), by
kernel computation on the literal numbers (`decide +kernel`, no `native_decide`).
-/
'''


def emit(src, out, gname):
    files = []
    for kind in ('split', 'silent'):
        d = write(src, out, gname, kind)
        folder = d['folder']
        os.makedirs(os.path.join(out, 'ReliabilityCount', folder), exist_ok=True)
        base = 'NodeSplitTab' if kind == 'split' else 'NodeSilentTab'
        # split the step blocks over files of about FILE_ROWS rows, from the last step backwards
        parts, cur, cur_rows = [], [], 0
        for mP, blk in d['steps']:
            if cur and cur_rows + mP > FILE_ROWS:
                parts.append(cur); cur, cur_rows = [], 0
            cur.append(blk); cur_rows += mP
        parts.append(cur)
        names = [f'{base}{chr(65 + i)}' if len(parts) > 1 else base for i in range(len(parts))]
        prev = 'ReliabilityCount.Node.Count'
        for i, (nm, blks) in enumerate(zip(names, parts)):
            title = (f'{GRAPHS[gname][2]}: checked tables of the counter '
                     f'{"`cnt` (the survivors stay joined)" if kind == "split" else "`cntS` (every failed node keeps a surviving neighbour)"}, '
                     f'part {i + 1} of {len(parts)} (from the last step backwards).')
            body = [HEADER.format(title=title), f'import {prev}', '', 'namespace RelCount', 'namespace NodeCount', '']
            if i == 0:
                body += d['sfx'] + [''] + d['final'] + ['']
            body += blks
            body += ['end NodeCount', 'end RelCount', '']
            path = os.path.join(out, 'ReliabilityCount', folder, nm + '.lean')
            open(path, 'w').write('\n'.join(body))
            files.append(f'ReliabilityCount.{folder}.{nm}')
            prev = f'ReliabilityCount.{folder}.{nm}'
        d['last_module'] = prev
        yield d, files


if __name__ == '__main__':
    src, out = sys.argv[1], sys.argv[2]
    for g in sys.argv[3:]:
        for d, files in emit(src, out, g):
            print(' files:', ' '.join(files))
            print(' counts:', d['counts'])
