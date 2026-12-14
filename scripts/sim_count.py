"""The counter `cntL` of ReliabilityCount/Basic.lean, word for word in Python, run on the
Petersen graph (2^15 link sets). Prints the counts of connecting link sets by size.
Usage: python3 scripts/sim_count.py"""
petL = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
        (5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]


def look(L, i): return L[i] if i < len(L) else 0


def merge(L, a, b):
    cb, ca = look(L, b), look(L, a)
    return [ca if x == cb else x for x in L]


def addL(A, B): return [look(A, i) + look(B, i) for i in range(max(len(A), len(B)))]


def unitAt(u): return [0] * u + [1]


def cntL(l, L, used):
    if not l:
        return unitAt(used) if all(x == L[0] for x in L) else []
    e = l[0]
    return addL(cntL(l[1:], L, used), cntL(l[1:], merge(L, e[0], e[1]), used + 1))


if __name__ == '__main__':
    r = cntL(petL, list(range(10)), 0)
    print(r)
    assert r == [0] * 9 + [2000, 2172, 1230, 445, 105, 15, 1]
