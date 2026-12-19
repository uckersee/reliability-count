#!/usr/bin/env python3
"""Generator for the node-connectivity / node-failure modules of this library.

For each graph it writes, under <out>/ReliabilityCount/<Dir>/:
  NodeCutData.lean   link list, neighbour-mask table, the pass over the table written out
                     node by node, and the table check (core Lean only)
  NodeCutA.. .lean   the walk over the node sets in pieces of at most LIMIT sets per theorem
                     (core Lean only; only for graphs whose walk is long)
  NodeCut.lean       the remaining pieces and their assembly (core Lean only)
  NodeConn.lean      the statements about the SimpleGraph (Mathlib; imports the Graph module)

The link lists are read from the Graph modules in <src>/ReliabilityCount. Before writing, the script
replays the test in Python for every node set and stops if the Lean test would fail.

Usage: gen_nodecut.py <src repository folder> <out folder> [graph ...]
"""
import itertools, re, sys
from math import comb

LIMIT = 8000          # node sets per kernel-checked theorem (about 0.1 MB of kernel memory each)
FUEL = 6              # passes allowed per node set

GRAPHS = {
    # key: (Dir, graph, link list, n, d, prefix for data names, theorem prefix, chunk modules)
    "petersen": ("Petersen", "petersen10", "petEdges", 10, 3, "pet", "petersen10", 0),
    "ico": ("Icosidodecahedron", "icosidodecahedron", "icoEdges", 30, 4, "ico", "icosidodecahedron", 0),
}
SUFFIX = "ABCDEFGH"


def read_members(src, d, name):
    t = open(f"{src}/ReliabilityCount/{d}/Graph.lean").read()
    m = re.search(r"def " + name + r" : List \(ℕ × ℕ\) := \[(.*?)\]", t, re.S)
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", m.group(1))]


def nbr_masks(n, mem):
    nb = [0] * n
    for a, b in mem:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    return nb


def bfs_order(n, nb):
    order, seen = [0], {0}
    for v in order:
        for w in range(n):
            if nb[v] >> w & 1 and w not in seen:
                seen.add(w)
                order.append(w)
    assert len(order) == n
    return order


def passes(n, tbl, cands, D):
    """The Lean test `okMask`, replayed: number of passes used, or None if it answers false."""
    full = (1 << n) - 1
    A = full & (full ^ D)
    s = next((c for c in cands if A >> c & 1), 0)
    if not A >> s & 1:
        return None
    R = 1 << s
    for f in range(1, FUEL + 1):
        for v, m in tbl:
            if R >> v & 1:
                R |= m & A
        if R == A:
            return f
    return None


def replay(n, d, tbl):
    cands = list(range(d + 1))
    nbs = {m for _, m in tbl}
    for j in range(d + 1):
        for c in itertools.combinations(range(n), j):
            D = sum(1 << x for x in c)
            ok = passes(n, tbl, cands, D) is not None
            if j < d:
                assert ok, ("test fails below the degree", c)
            else:
                assert ok or D in nbs, ("test fails for a set that is not a neighbourhood", c)


def lit(x):
    return f"(nat_lit {x})"


class Plan:
    """Cuts `allExact chk rng j 0` into theorems of at most LIMIT node sets."""

    def __init__(self, n, pre, chk_name, tag):
        self.n, self.pre, self.chk, self.tag = n, pre, chk_name, tag
        self.heavy = []        # (cost, text) kernel-checked pieces
        self.glue = []         # assembly theorems, in order
        self.k = 0

    def name(self):
        self.k += 1
        return f"{self.pre}Nc_{self.tag}_{self.k}"

    def rng(self, i):
        return f"({self.pre}NcRng.drop {i})"

    def goal(self, i0, j, D):
        """Returns the name of a theorem `allExact chk (rng.drop i0) j D = true`."""
        n = self.n
        stmt = f"NodeCut.allExact {self.chk} {self.rng(i0)} {j} {D} = true"
        total = comb(n - i0, j)
        nm = self.name()
        if total <= LIMIT or j == 0:
            self.heavy.append((total, f"theorem {nm} : {stmt} := by decide +kernel\n"))
            return nm
        # tail: nothing left to choose from
        prev = self.name()
        self.glue.append(f"theorem {prev} : NodeCut.allExact {self.chk} {self.rng(n)} {j} {D} = true := "
                         f"by decide +kernel\n")
        # segments of head positions, from the back
        segs, i = [], i0
        while i < n:
            c = comb(n - 1 - i, j - 1)
            if c > LIMIT:
                segs.append((i, i + 1, True))
                i += 1
                continue
            i2, tot = i, 0
            while i2 < n and tot + comb(n - 1 - i2, j - 1) <= LIMIT:
                tot += comb(n - 1 - i2, j - 1)
                i2 += 1
            segs.append((i, i2, False))
            i = i2
        for i1, i2, single in reversed(segs):
            cur = self.name()
            if single:
                sub = self.goal(i1 + 1, j - 1, f"(Nat.lor {D} (NodeCut.bit {i1}))")
                self.glue.append(
                    f"theorem {cur} : NodeCut.allExact {self.chk} {self.rng(i1)} {j} {D} = true :=\n"
                    f"  NodeCut.allExact_join _ _ {i1} {self.rng(i1 + 1)} {j - 1} {D} (by decide +kernel) {sub} {prev}\n")
            else:
                seg = self.name()
                tot = sum(comb(n - 1 - i, j - 1) for i in range(i1, i2))
                self.heavy.append((tot, f"theorem {seg} : NodeCut.allHead {self.chk} {self.rng(i1)} {j - 1} {D} "
                                        f"{i2 - i1} = true := by decide +kernel\n"))
                self.glue.append(
                    f"theorem {cur} : NodeCut.allExact {self.chk} {self.rng(i1)} {j} {D} = true :=\n"
                    f"  NodeCut.allHead_join _ {i2 - i1} {self.rng(i1)} {self.rng(i2)} {j - 1} {D} (by decide +kernel) {seg} {prev}\n")
            prev = cur
        self.glue.append(f"theorem {nm} : {stmt} := {prev}\n")
        return nm


def head(title, body):
    return f"/-\nCopyright (c) 2026 Tobias Hanika. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/\n/-\n{title}\n{body}\nGenerated by `scripts/node/gen_nodecut.py`.\n-/\n"


def generate(src, out, key):
    import os
    d_, g, memname, n, d, pre, thm, nmod = GRAPHS[key]
    mem = read_members(src, d_, memname)
    nb = nbr_masks(n, mem)
    assert all(bin(x).count("1") == d for x in nb)
    tbl = [(v, nb[v]) for v in bfs_order(n, nb)]
    replay(n, d, tbl)
    os.makedirs(f"{out}/ReliabilityCount/{d_}", exist_ok=True)
    full = (1 << n) - 1

    # ---- data module
    sw = "R"
    for v, m in tbl:
        sw = f"NodeCut.stp {lit(v)} {lit(m)} A ({sw})"
    t = head(f"Node-removal test data for `{g}`: link list, table of (node, neighbour mask) pairs in\n"
             f"breadth-first order from node 0, and the pass over the table written out node by node.",
             "Core Lean only; `NodeConn.lean` in this folder ties it to the graph.")
    t += "import ReliabilityCount.Node.CutCheck\n\nnamespace RelCount\n\n"
    t += f"/-- The link list of `{g}` (equal to `{memname}`, see `NodeConn.lean`). -/\n"
    t += f"def {pre}NcMem : List (Nat × Nat) := [\n  " + ", ".join(f"({a}, {b})" for a, b in mem) + "]\n\n"
    t += "/-- (node, neighbour mask) for every node. -/\n"
    t += f"def {pre}NcTbl : List (Nat × Nat) := [\n  " + ",\n  ".join(f"({lit(v)}, {lit(m)})" for v, m in tbl) + "]\n\n"
    t += "/-- One pass over the table, written out. -/\n"
    t += f"def {pre}NcSw (A R : Nat) : Nat :=\n  {sw}\n\n"
    t += f"theorem {pre}NcSw_eq : ∀ A R, {pre}NcSw A R = NodeCut.sweep A {pre}NcTbl R := fun _ _ => rfl\n\n"
    t += "/-- The node ids. -/\n"
    t += f"def {pre}NcRng : List Nat := [" + ", ".join(lit(i) for i in range(n)) + "]\n\n"
    t += f"/-- All nodes as a mask, `2 ^ {n} - 1`. -/\ndef {pre}NcFull : Nat := nat_lit {full}\n\n"
    t += "/-- Start candidates: more nodes than are ever removed. -/\n"
    t += f"def {pre}NcCands : List Nat := [" + ", ".join(lit(i) for i in range(d + 1)) + "]\n\n"
    t += f"/-- Fewer than {d} removed nodes: the survivors are connected. -/\n"
    t += f"def {pre}NcLow : Nat → Bool := NodeCut.okMask {pre}NcSw {pre}NcFull {pre}NcCands {FUEL}\n\n"
    t += f"/-- Exactly {d} removed nodes: the survivors are connected, or the set is a neighbourhood. -/\n"
    t += f"def {pre}NcTop : Nat → Bool := NodeCut.okOrNbr {pre}NcSw {pre}NcTbl {pre}NcFull {pre}NcCands {FUEL}\n\n"
    t += f"theorem {pre}Nc_tblOk : NodeCut.tblOk {pre}NcMem {n} {pre}NcTbl = true := by decide +kernel\n\n"
    t += "end RelCount\n"
    open(f"{out}/ReliabilityCount/{d_}/NodeCutData.lean", "w").write(t)

    # ---- walks
    plans = []
    for j in range(d):
        p = Plan(n, pre, f"{pre}NcLow", f"low{j}")
        plans.append((j, p, p.goal(0, j, 0)))
    p = Plan(n, pre, f"{pre}NcTop", "top")
    plans.append((d, p, p.goal(0, d, 0)))
    heavy = [(c, txt) for _, pl, _ in plans for c, txt in pl.heavy]
    mods = [[] for _ in range(nmod + 1)]              # last one is NodeCut.lean itself
    if nmod:
        total = sum(c for c, _ in heavy)
        acc = 0
        for c, txt in heavy:
            mods[min(nmod - 1, acc * nmod // total)].append(txt)
            acc += c
    else:
        mods[0] = [txt for _, txt in heavy]
    names = []
    for i in range(nmod):
        nm = f"NodeCut{SUFFIX[i]}"
        names.append(nm)
        t = head(f"Node-removal walk for `{g}`, part {SUFFIX[i]} of {nmod}: kernel-checked pieces.",
                 f"Each theorem runs the test on at most {LIMIT} node sets (`decide +kernel`).")
        t += f"import ReliabilityCount.{d_}.NodeCutData\n\nnamespace RelCount\n\n" + "\n".join(mods[i]) + "\nend RelCount\n"
        open(f"{out}/ReliabilityCount/{d_}/{nm}.lean", "w").write(t)
    t = head(f"Node-removal walk for `{g}`: every set of at most {d} nodes is tested.",
             f"`{pre}Nc_low j` (j < {d}): removing any j nodes leaves the survivors connected.\n"
             f"`{pre}Nc_top`: the same for {d} nodes, unless the set is a neighbourhood from the table.\n"
             f"Sets tested: " + ", ".join(f"{comb(n, j)} of {j} nodes" for j in range(d + 1)) + ".")
    t += "".join(f"import ReliabilityCount.{d_}.{nm}\n" for nm in names) or f"import ReliabilityCount.{d_}.NodeCutData\n"
    t += "\nnamespace RelCount\n\n" + "\n".join(mods[nmod] if nmod else mods[0]) + "\n"
    for j, pl, top in plans:
        t += "\n".join(pl.glue) + "\n"
    for j, pl, top in plans:
        chk = f"{pre}NcLow" if j < d else f"{pre}NcTop"
        nm = f"{pre}Nc_low{j}" if j < d else f"{pre}Nc_top"
        t += f"theorem {nm} : NodeCut.allExact {chk} {pre}NcRng {j} 0 = true := {top}\n\n"
    t += "end RelCount\n"
    open(f"{out}/ReliabilityCount/{d_}/NodeCut.lean", "w").write(t)

    # ---- statements about the graph
    u0 = next(u for u in range(1, n) if not nb[0] >> u & 1)
    G = g
    cases = " ∨ ".join(f"S.card = {j}" for j in range(d))
    pats = " | ".join(f"h{j}" for j in range(d))
    args = f"{G} {thm}_nc_adj {pre}Nc_tblOk {pre}NcSw_eq {thm}_nc_full {thm}_nc_rng"
    t = f"""/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Node connectivity and the leading terms of node-failure reliability for `{G}`.

  * `{thm}_vertexConnectivity`: the vertex connectivity is {d} (`{thm}_isKConnected`,
    `{thm}_not_isKConnected`): removing fewer than {d} nodes never disconnects the graph, removing
    the {d} neighbours of a node does.
  * `{thm}_nodeSplit_iff`: {d} failed nodes split the survivors exactly when they are the
    neighbourhood of a node; `{thm}_nodeSplitPoly_dvd`, `{thm}_nodeSplitPoly_coeff`: the
    probability that the survivors are split is `{n} p ^ {d} + (higher powers)`.
  * `{thm}_nodeSilentPoly_dvd`, `{thm}_nodeSilentPoly_coeff`: the probability that some failed
    node has no surviving neighbour is `{n} p ^ {d + 1} + (higher powers)`.

The count behind it: `NodeCut.lean` in this folder (every set of at most {d} nodes, tested in the
kernel; no `native_decide`).
Generated by `scripts/node/gen_nodecut.py`.
-/
import ReliabilityCount.{d_}.Regular
import ReliabilityCount.{d_}.NodeCut
import ReliabilityCount.Node.Failure

open SimpleGraph

namespace RelCount

theorem {thm}_nc_mem : {pre}NcMem = {memname} := by decide +kernel

theorem {thm}_nc_adj (u w : Fin {n}) :
    {G}.Adj u w ↔ ((u.val, w.val) ∈ {pre}NcMem ∨ (w.val, u.val) ∈ {pre}NcMem) := by
  rw [{thm}_nc_mem]
  exact Iff.rfl

theorem {thm}_nc_full : {pre}NcFull = 2 ^ {n} - 1 := by decide +kernel

theorem {thm}_nc_rng : {pre}NcRng = List.range {n} := by decide +kernel

/-- Removing fewer than {d} nodes leaves `{G}` connected. -/
theorem {thm}_connected_of_card_lt (S : Finset (Fin {n})) (h : S.card < {d}) :
    ({G}.induce ((S : Set (Fin {n}))ᶜ)).Connected := by
  have hj : {cases} := by omega
  rcases hj with {pats}
"""
    for j in range(d):
        t += f"  · exact connected_of_allExact {args} {j} {pre}Nc_low{j} S h{j}\n"
    t += f"""
/-- Removing exactly {d} nodes leaves `{G}` connected, unless they are the neighbourhood of a
node. -/
theorem {thm}_connected_or_nbr (S : Finset (Fin {n})) (h : S.card = {d}) :
    ({G}.induce ((S : Set (Fin {n}))ᶜ)).Connected ∨ ∃ v, S = {G}.neighborFinset v :=
  connected_or_nbr_of_allExact {args} {d} {pre}Nc_top S h

theorem {thm}_nc_summary :
    IsKConnected {G} {d} ∧ ¬ IsKConnected {G} ({d} + 1) ∧ vertexConnectivity {G} = {d} :=
  vertexConnectivity_eq_of {G} {d} {thm}_connected_of_card_lt 0 {u0} (by decide +kernel)
    (by decide +kernel)
    (by rw [{G}.card_neighborFinset_eq_degree, {thm}_regular.degree_eq])
    (by rw [Fintype.card_fin]; norm_num)

/-- **`{G}` is {d}-connected**: it stays connected when any {d - 1} nodes are removed. -/
theorem {thm}_isKConnected : IsKConnected {G} {d} := {thm}_nc_summary.1

/-- `{G}` is not {d + 1}-connected: removing the {d} neighbours of a node disconnects it. -/
theorem {thm}_not_isKConnected : ¬ IsKConnected {G} {d + 1} := {thm}_nc_summary.2.1

/-- **The vertex connectivity of `{G}` is {d}.** -/
theorem {thm}_vertexConnectivity : vertexConnectivity {G} = {d} := {thm}_nc_summary.2.2

/-- Fewer than {d} failed nodes never split the survivors. -/
theorem {thm}_not_nodeSplit_of_card_lt (S : Finset (Fin {n})) (h : S.card < {d}) :
    ¬ NodeSplit {G} S :=
  fun hs => hs ({thm}_connected_of_card_lt S h).preconnected

/-- **{d} failed nodes split the survivors exactly when they are the neighbourhood of a node.** -/
theorem {thm}_nodeSplit_iff (S : Finset (Fin {n})) (h : S.card = {d}) :
    NodeSplit {G} S ↔ ∃ v, S = {G}.neighborFinset v :=
  nodeSplit_iff_of_card_eq {G} {thm}_regular (by rw [Fintype.card_fin]; norm_num)
    {thm}_connected_or_nbr S h

/-- No term below `p ^ {d}` in the probability that the survivors are split. -/
theorem {thm}_nodeSplitPoly_dvd : (Polynomial.X : Polynomial ℤ) ^ {d} ∣ nodeSplitPoly {G} :=
  X_pow_dvd_nodeSplitPoly {G} {thm}_connected_of_card_lt

/-- **Leading term of "survivors split": `{n} p ^ {d}`.** -/
theorem {thm}_nodeSplitPoly_coeff : (nodeSplitPoly {G}).coeff {d} = {n} := by
  have h := coeff_nodeSplitPoly {G} {thm}_regular (by rw [Fintype.card_fin]; norm_num)
    {thm}_connected_of_card_lt {thm}_connected_or_nbr
    (neighborFinset_injective_of_tblOk {G} {thm}_nc_adj {pre}Nc_tblOk)
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- No term below `p ^ {d + 1}` in the probability of a silent failure. -/
theorem {thm}_nodeSilentPoly_dvd :
    (Polynomial.X : Polynomial ℤ) ^ ({d} + 1) ∣ nodeSilentPoly {G} :=
  X_pow_dvd_nodeSilentPoly {G} {thm}_regular

/-- **Leading term of "silent failure": `{n} p ^ {d + 1}`.** -/
theorem {thm}_nodeSilentPoly_coeff : (nodeSilentPoly {G}).coeff ({d} + 1) = {n} := by
  have h := coeff_nodeSilentPoly {G} {thm}_regular
    (closedNeighborFinset_injective_of_tblOk {G} {thm}_nc_adj {pre}Nc_tblOk)
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end RelCount
"""
    open(f"{out}/ReliabilityCount/{d_}/NodeConn.lean", "w").write(t)
    mods_out = [f"ReliabilityCount.{d_}.NodeCutData"] + [f"ReliabilityCount.{d_}.{nm}" for nm in names] + \
               [f"ReliabilityCount.{d_}.NodeCut", f"ReliabilityCount.{d_}.NodeConn"]
    print(key, "theorems with a count:", len(heavy), "sets:", sum(c for c, _ in heavy))
    return mods_out


if __name__ == "__main__":
    src, out = sys.argv[1], sys.argv[2]
    keys = sys.argv[3:] or list(GRAPHS)
    allmods = ["ReliabilityCount.Node.CutCheck", "ReliabilityCount.Node.Conn", "ReliabilityCount.Node.Failure"]
    for k in keys:
        allmods += generate(src, out, k)
    print("\n".join(allmods))
