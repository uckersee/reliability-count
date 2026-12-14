"""Independent recount of the connecting link sets of the icosidodecahedral graph (and of the
Petersen graph), by a method that shares no code and no link order with gen_frontier.py:
links are processed in the order of the Lean list `icoEdges`; a state is the partition of the
nodes that still have unprocessed links (a group that loses its last such node is dead unless
it is the whole graph); values are lists of counts by number of working links.
Compares with `icoCounts` / `petCounts` in the Lean files and with the matrix-tree theorem.
Usage: python3 scripts/independent_count.py   (plain Python 3; about a minute)"""
import re, os
from fractions import Fraction
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')


def read(path, a, b):
    s = open(os.path.join(ROOT, path)).read()
    return s[s.index(a):s.index(b)]


def pairs(t): return [(int(x), int(y)) for x, y in re.findall(r'\((\d+), (\d+)\)', t)]


def ints(t): return [int(x) for x in re.findall(r'\d+', t.split(':=')[1].split(']')[0])]


def counts(n, E):
    m = len(E)
    lastuse = {}
    for i, (a, b) in enumerate(E):
        lastuse[a] = i; lastuse[b] = i
    # state: tuple of frozensets (blocks of live nodes that have been touched), canonical order
    states = {(): [1]}
    seen = set(); retired = 0
    for i, (a, b) in enumerate(E):
        new = {}

        def put(st, poly):
            if st in new:
                o = new[st]
                if len(o) < len(poly): o += [0] * (len(poly) - len(o))
                for k, c in enumerate(poly): o[k] += c
            else:
                new[st] = list(poly)
        dying = [v for v in (a, b) if lastuse[v] == i]
        for st, poly in states.items():
            blocks = [set(bl) for bl in st]
            for v in (a, b):
                if v not in seen and not any(v in bl for bl in blocks):
                    blocks.append({v})
            for works in (False, True):
                bl2 = [set(x) for x in blocks]; p2 = poly
                if works:
                    ia = next(j for j, x in enumerate(bl2) if a in x)
                    ib = next(j for j, x in enumerate(bl2) if b in x)
                    if ia != ib:
                        bl2[ia] |= bl2[ib]; del bl2[ib]
                    p2 = [0] + poly
                ok = True
                for v in dying:
                    j = next(j for j, x in enumerate(bl2) if v in x)
                    bl2[j].discard(v)
                    if not bl2[j]:
                        # this group can never grow again: fine only if it is the whole graph,
                        # i.e. no other group is left and every node has had all its links
                        del bl2[j]
                        if bl2 or retired + len(dying) < n:
                            ok = False
                if ok:
                    put(tuple(sorted((frozenset(x) for x in bl2), key=lambda x: min(x))), p2)
        seen |= {a, b}; retired += len(dying)
        states = new
    assert list(states) == [()]
    r = states[()]
    return r + [0] * (m + 1 - len(r))


def trees(n, E):
    L = [[Fraction(0)] * n for _ in range(n)]
    for a, b in E:
        L[a][a] += 1; L[b][b] += 1; L[a][b] -= 1; L[b][a] -= 1
    M = [r[1:] for r in L[1:]]; det = Fraction(1)
    for i in range(n - 1):
        p = next(r for r in range(i, n - 1) if M[r][i] != 0)
        if p != i: M[i], M[p] = M[p], M[i]; det = -det
        det *= M[i][i]
        for r in range(i + 1, n - 1):
            f = M[r][i] / M[i][i]
            for c in range(i, n - 1): M[r][c] -= f * M[i][c]
    return int(det)


if __name__ == '__main__':
    pe = pairs(read('ReliabilityCount/Petersen/Graph.lean', 'def petEdges', 'def petersen10 '))
    pc = ints(read('ReliabilityCount/Petersen/Count.lean', 'def petCounts', 'theorem petersen10_adj_petL'))
    r = counts(10, pe); print('Petersen', r)
    assert r == pc and trees(10, pe) == pc[9] == 2000
    ie = pairs(read('ReliabilityCount/Icosidodecahedron/Graph.lean', 'def icoEdges', 'def icosidodecahedron '))
    ic = ints(read('ReliabilityCount/Icosidodecahedron/Count.lean', 'def icoCounts', 'theorem icosidodecahedron_adj_icoFL'))
    r = counts(30, ie); print('icosidodecahedral', r)
    assert r == ic and trees(30, ie) == ic[29]
    print('all counts agree with the Lean files; spanning trees agree with the matrix-tree theorem:', ic[29])
