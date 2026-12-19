#!/usr/bin/env python3
"""Independent recount of the node-failure counts proved in Lean.

Written separately from the generators (it shares no code with gen_nodecount.py). Nodes fail,
links do not. For every k it counts the sets of k failed nodes for which
  joined: the surviving nodes are all joined to each other (no survivor or one survivor counts
          as joined), and
  kept:   every failed node has at least one surviving neighbour,
by a dynamic program over the nodes in breadth-first order, whose state only remembers the
processed nodes that still have unprocessed neighbours. For the Petersen graph it also checks
the result against a brute force over all 1,024 sets. It then compares with the lists in the
Lean files `<graph>/NodeCount.lean` (`...JoinedCounts`, `...KeptCounts`).
Usage: python3 scripts/node/node_count_check.py   (from the repository root)
"""
import itertools, re, sys
from collections import deque, defaultdict

def edges(path, name):
    t = open(path).read()
    m = re.search(r'def ' + name + r' : List \(ℕ × ℕ\) := \[(.*?)\]', t, re.S)
    return [tuple(map(int, p)) for p in re.findall(r'\((\d+),\s*(\d+)\)', m.group(1))]

def lean_list(path, name):
    t = open(path).read()
    m = re.search(r'def ' + name + r' : List ℕ := \[(.*?)\]', t, re.S)
    return [int(x) for x in m.group(1).split(',')]

def bfs_order(n, nb):
    seen, order, q = {0}, [], deque([0])
    while q:
        v = q.popleft(); order.append(v)
        for w in sorted(nb[v]):
            if w not in seen:
                seen.add(w); q.append(w)
    return order

def add(dst, key, vec, shift):
    cur = dst.get(key)
    if cur is None:
        cur = dst[key] = [0] * (len(vec) + 1)
    for i, x in enumerate(vec):
        if x:
            cur[i + shift] += x

def joined_counts(n, nb, order):
    pos = {v: i for i, v in enumerate(order)}
    last = {v: max([pos[v]] + [pos[w] for w in nb[v]]) for v in order}
    # state: (frozenset of (node, comp id) for active survivors, closed) ; closed = number of
    # components that lost all active members (0 or 1; 2 or more is already split, dropped)
    states = {((), 0): [1]}
    for i, v in enumerate(order):
        new = {}
        for (act, closed), vec in states.items():
            comp = dict(act)
            # v fails
            add(new, (act, closed), vec, 1)
            # v survives
            if closed:
                continue                      # a closed piece plus a new survivor: split
            ids = {comp[w] for w in nb[v] if w in comp}
            c2 = {w: (min(ids) if comp[w] in ids else comp[w]) for w in comp}
            c2[v] = min(ids) if ids else max(list(comp.values()) + [-1]) + 1
            add(new, (tuple(sorted(c2.items())), closed), vec, 0)
        states = {}
        for (act, closed), vec in new.items():
            comp = dict(act)
            keep = {w: c for w, c in comp.items() if last[w] > i}
            gone = set(comp.values()) - set(keep.values())
            cl = closed + len(gone)
            if cl >= 1 and keep:
                continue                      # a finished piece and an open piece: split
            if cl >= 2:
                continue
            # renumber canonically
            ren, nxt = {}, 0
            for w in sorted(keep):
                if keep[w] not in ren:
                    ren[keep[w]] = nxt; nxt += 1
            key = (tuple((w, ren[c]) for w, c in sorted(keep.items())), min(cl, 1))
            add(states, key, vec, 0)
            states[key] = states[key][:n + 1]
    total = [0] * (n + 1)
    for vec in states.values():
        for k, x in enumerate(vec[:n + 1]):
            total[k] += x
    return total

def kept_counts(n, nb, order):
    pos = {v: i for i, v in enumerate(order)}
    last = {v: max([pos[v]] + [pos[w] for w in nb[v]]) for v in order}
    # state: (active survivors, active failed nodes still without a surviving neighbour)
    states = {(frozenset(), frozenset()): [1]}
    for i, v in enumerate(order):
        new = {}
        for (S, W), vec in states.items():
            # v survives: its waiting neighbours are now served
            add(new, (S | {v}, W - nb[v]), vec, 0)
            # v fails: it waits unless a processed neighbour survived
            add(new, (S, W | ({v} if not (nb[v] & S) else set())), vec, 1)
        states = {}
        for (S, W), vec in new.items():
            if any(last[w] <= i for w in W):
                continue                      # a failed node that can no longer be served
            key = (frozenset(w for w in S if last[w] > i), frozenset(W))
            add(states, key, vec[:n + 1], 0)
            states[key] = states[key][:n + 1]
    total = [0] * (n + 1)
    for vec in states.values():
        for k, x in enumerate(vec[:n + 1]):
            total[k] += x
    return total

def brute(n, nb):
    J, K = [0] * (n + 1), [0] * (n + 1)
    for F in itertools.product([0, 1], repeat=n):
        k = sum(F); surv = [v for v in range(n) if not F[v]]
        if surv:
            seen, st = {surv[0]}, [surv[0]]
            while st:
                x = st.pop()
                for y in nb[x]:
                    if not F[y] and y not in seen:
                        seen.add(y); st.append(y)
            J[k] += len(seen) == len(surv)
        else:
            J[k] += 1
        K[k] += all(any(not F[w] for w in nb[v]) for v in range(n) if F[v])
    return J, K

def main():
    ok = True
    for folder, ename, n, thm in [('Petersen', 'petEdges', 10, 'petersen10'),
                                   ('Icosidodecahedron', 'icoEdges', 30, 'icosidodecahedron')]:
        E = edges(f'ReliabilityCount/{folder}/Graph.lean', ename)
        nb = [set() for _ in range(n)]
        for a, b in E:
            nb[a].add(b); nb[b].add(a)
        order = bfs_order(n, nb)
        J, K = joined_counts(n, nb, order), kept_counts(n, nb, order)
        LJ = lean_list(f'ReliabilityCount/{folder}/NodeCount.lean', thm + 'JoinedCounts')
        LK = lean_list(f'ReliabilityCount/{folder}/NodeCount.lean', thm + 'KeptCounts')
        res = [J == LJ, K == LK]
        if n <= 12:
            BJ, BK = brute(n, nb); res += [BJ == J, BK == K]
        print(folder, 'joined', J, '\n  kept', K, '\n  agree:', res)
        ok &= all(res)
    print('OK' if ok else 'MISMATCH')
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
