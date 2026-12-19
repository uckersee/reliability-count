/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Node connectivity.

Definitions `IsKConnected` and `vertexConnectivity`: ported from Google DeepMind's
formal-conjectures (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean`,
Copyright 2025 The Formal Conjectures Authors, Apache License 2.0; Lean 4.33.1 there). The text of
the two definitions and of the three small lemmas after them is unchanged apart from the
namespace (`RelCount` instead of `SimpleGraph`, so that a later Mathlib definition of the
same name cannot collide) and the removed `module` / `public` keywords. The breadth-first-search
section of that file is not ported; this library uses its own kernel-checked test
(`ReliabilityCount/Node/CutCheck.lean`) instead.

New here:
  * `NodeSplit G S`: with the nodes `S` failed, the survivors fall into more than one piece.
  * `nodeSplit_neighborFinset`: removing all neighbours of a node splits the survivors.
  * `vertexConnectivity_eq_of`: from "fewer than `d` removed nodes never disconnect" and one node
    with `d` neighbours, the node connectivity is exactly `d`.
  * The bridge from the bit-mask test to `SimpleGraph`: `connected_of_allExact`,
    `connected_or_nbr_of_allExact`, `neighborFinset_injective_of_tblOk`,
    `closedNeighborFinset_injective_of_tblOk`.
-/
import ReliabilityCount.Node.CutCheck
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

open SimpleGraph

namespace RelCount

/-! ## Ported definitions (formal-conjectures) -/

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices.

Mathlib has `SimpleGraph.IsEdgeConnected`, but it has no vertex connectivity. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- A graph on at most `k` vertices is not `k`-connected. -/
theorem not_isKConnected_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : Fintype.card V ≤ k) : ¬ IsKConnected G k :=
  fun hG => absurd hG.1 (not_lt.mpr h)

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of $|V| - 1$.
Graphs with at most one vertex have vertex connectivity zero. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

/-- Graphs with at most one vertex have vertex connectivity zero. -/
@[simp]
theorem vertexConnectivity_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : vertexConnectivity G = 0 := by
  simp [vertexConnectivity, Fintype.card_le_one_iff_subsingleton.mpr inferInstance]

/-- A disconnected graph has vertex connectivity zero. -/
theorem vertexConnectivity_eq_zero_of_not_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ¬G.Connected) : vertexConnectivity G = 0 := by
  classical
  unfold vertexConnectivity
  split_ifs
  · rfl
  · apply Nat.eq_zero_of_le_zero
    refine csInf_le' ⟨(∅ : Finset V), rfl, Or.inl ?_⟩
    rw [Finset.coe_empty, Set.compl_empty]
    exact mt G.induceUnivIso.connected_iff.mp hG

/-! ## Node sets that split the survivors -/

/-- With the nodes in `S` failed, the surviving nodes fall into more than one piece. -/
def NodeSplit {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ (G.induce ((S : Set V)ᶜ)).Preconnected

theorem not_connected_of_nodeSplit {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (h : NodeSplit G S) : ¬ (G.induce ((S : Set V)ᶜ)).Connected :=
  fun hc => h hc.preconnected

/-- Removing all neighbours of a node `v` splits the survivors, as soon as some other node `u`
is not a neighbour of `v`: `v` is left alone. -/
theorem nodeSplit_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v u : V) (huv : u ≠ v) (hna : ¬ G.Adj v u) : NodeSplit G (G.neighborFinset v) := by
  intro hpre
  have hv : v ∈ ((G.neighborFinset v : Finset V) : Set V)ᶜ := by
    simp
  have hu : u ∈ ((G.neighborFinset v : Finset V) : Set V)ᶜ := by
    simp [hna]
  obtain ⟨p⟩ := hpre ⟨v, hv⟩ ⟨u, hu⟩
  have hne : (⟨v, hv⟩ : ↥(((G.neighborFinset v : Finset V) : Set V)ᶜ)) ≠ ⟨u, hu⟩ :=
    fun h => huv (congrArg Subtype.val h).symm
  obtain ⟨w, hadj, -⟩ := p.exists_eq_cons_of_ne hne
  have hadj' : G.Adj v w.1 := hadj
  have hw : w.1 ∉ ((G.neighborFinset v : Finset V) : Set V) := w.2
  exact hw (by simpa using hadj')

/-- In a `d`-regular graph on more than `d + 1` nodes every node has a non-neighbour. -/
theorem exists_non_neighbour {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hcard : d + 1 < Fintype.card V)
    (v : V) : ∃ u, u ≠ v ∧ ¬ G.Adj v u := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset V) ⊆ insert v (G.neighborFinset v) := by
    intro u _
    by_cases e : u = v
    · simp [e]
    · simp [h u e]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le v (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, hreg.degree_eq] at h2
  rw [Finset.card_univ] at h1
  omega

/-- **Node connectivity from a count.** If fewer than `d` removed nodes never disconnect `G`,
and some node `v` has exactly `d` neighbours and a non-neighbour `u`, then `G` is `d`-connected,
not `(d + 1)`-connected, and its vertex connectivity is `d`. -/
theorem vertexConnectivity_eq_of {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ)
    (hlow : ∀ S : Finset V, S.card < d → (G.induce ((S : Set V)ᶜ)).Connected)
    (v u : V) (huv : u ≠ v) (hna : ¬ G.Adj v u) (hdeg : (G.neighborFinset v).card = d)
    (hcard : d < Fintype.card V) :
    IsKConnected G d ∧ ¬ IsKConnected G (d + 1) ∧ vertexConnectivity G = d := by
  have hsplit : ¬ (G.induce (((G.neighborFinset v : Finset V) : Set V)ᶜ)).Connected :=
    not_connected_of_nodeSplit (nodeSplit_neighborFinset G v u huv hna)
  refine ⟨⟨hcard, hlow⟩, fun h => hsplit (h.2 _ (by omega)), ?_⟩
  have h1 : ¬ Fintype.card V ≤ 1 := by
    intro hle
    have := Fintype.card_le_one_iff_subsingleton.mp hle
    exact huv (Subsingleton.elim u v)
  unfold vertexConnectivity
  simp only [h1, ↓reduceIte]
  apply le_antisymm
  · exact Nat.sInf_le ⟨G.neighborFinset v, hdeg, Or.inl hsplit⟩
  · refine le_csInf ⟨d, G.neighborFinset v, hdeg, Or.inl hsplit⟩ ?_
    rintro k ⟨S, rfl, h | h⟩
    · by_contra hlt
      exact h (hlow S (not_le.mp hlt))
    · omega

/-! ## From the bit-mask test to `SimpleGraph` -/

section Bridge

variable {n : ℕ}

/-- The elements of a node set, as an increasing list of node ids. -/
def nodeList (S : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter (fun x => x ∈ S)).map Fin.val

theorem nodeList_sublist (S : Finset (Fin n)) : (nodeList S).Sublist (List.range n) := by
  have h := List.Sublist.map (Fin.val : Fin n → ℕ)
    (List.filter_sublist (l := List.finRange n) (p := fun x => decide (x ∈ S)))
  rw [List.map_coe_finRange_eq_range] at h
  exact h

theorem nodeList_length (S : Finset (Fin n)) : (nodeList S).length = S.card := by
  unfold nodeList
  rw [List.length_map]
  have hnd : ((List.finRange n).filter (fun x => decide (x ∈ S))).Nodup :=
    (List.nodup_finRange n).filter _
  have hS : ((List.finRange n).filter (fun x => decide (x ∈ S))).toFinset = S := by
    ext x
    simp
  rw [← List.toFinset_card_of_nodup hnd, hS]

theorem mem_nodeList (S : Finset (Fin n)) (w : ℕ) :
    w ∈ nodeList S ↔ ∃ hw : w < n, (⟨w, hw⟩ : Fin n) ∈ S := by
  unfold nodeList
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have hxS : x ∈ S := by simpa using (List.mem_filter.mp hx).2
    exact ⟨x.isLt, hxS⟩
  · rintro ⟨hw, hS⟩
    exact List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hS⟩,
      rfl⟩

/-- The bit mask of a node set. -/
def maskFin (S : Finset (Fin n)) : ℕ := NodeCut.addMask 0 (nodeList S)

theorem testBit_maskFin (S : Finset (Fin n)) (w : ℕ) :
    (maskFin S).testBit w = true ↔ ∃ hw : w < n, (⟨w, hw⟩ : Fin n) ∈ S := by
  unfold maskFin
  rw [NodeCut.testBit_addMask, mem_nodeList]
  simp

variable (G : SimpleGraph (Fin n)) {mem tbl : List (ℕ × ℕ)}

/-- A successful test gives connected survivors in the graph. -/
theorem connected_of_conn
    (hadj : ∀ u w : Fin n, G.Adj u w ↔ ((u.val, w.val) ∈ mem ∨ (w.val, u.val) ∈ mem))
    (htbl : NodeCut.tblOk mem n tbl = true) (S : Finset (Fin n))
    (h : NodeCut.Conn tbl n (maskFin S)) : (G.induce ((S : Set (Fin n))ᶜ)).Connected := by
  obtain ⟨s, hs, hall⟩ := h
  have alive : ∀ w : ℕ, (NodeCut.aliveMask (2 ^ n - 1) (maskFin S)).testBit w = true ↔
      ∃ hw : w < n, (⟨w, hw⟩ : Fin n) ∉ S := by
    intro w
    rw [NodeCut.testBit_aliveMask]
    constructor
    · rintro ⟨hw, hd⟩
      refine ⟨hw, fun hmem => ?_⟩
      rw [(testBit_maskFin S w).mpr ⟨hw, hmem⟩] at hd
      exact Bool.noConfusion hd
    · rintro ⟨hw, hn⟩
      refine ⟨hw, ?_⟩
      cases hd : (maskFin S).testBit w with
      | false => rfl
      | true =>
        obtain ⟨hw', hmem⟩ := (testBit_maskFin S w).mp hd
        exact absurd hmem hn
  obtain ⟨hsn, hsS⟩ := (alive s).mp hs
  have hs0 : (⟨s, hsn⟩ : Fin n) ∈ ((S : Set (Fin n))ᶜ) := by simpa using hsS
  have hreach := hall
    (fun w => ∃ (hw : w < n) (hm : (⟨w, hw⟩ : Fin n) ∈ ((S : Set (Fin n))ᶜ)),
      (G.induce ((S : Set (Fin n))ᶜ)).Reachable ⟨⟨s, hsn⟩, hs0⟩ ⟨⟨w, hw⟩, hm⟩)
    ⟨hsn, hs0, Reachable.refl _⟩
    (by
      rintro p hp w ⟨hv, hm, hr⟩ hbit
      have hbit' : (p.2 &&& NodeCut.aliveMask (2 ^ n - 1) (maskFin S)).testBit w = true := hbit
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit'
      obtain ⟨hw, hwS⟩ := (alive w).mp hbit'.2
      obtain ⟨_, _, hbits⟩ := NodeCut.tblOk_entry htbl hp
      have hA : G.Adj ⟨p.1, hv⟩ ⟨w, hw⟩ := (hadj _ _).mpr ((hbits w).mp hbit'.1)
      have hwm : (⟨w, hw⟩ : Fin n) ∈ ((S : Set (Fin n))ᶜ) := by simpa using hwS
      refine ⟨hw, hwm, hr.trans (Adj.reachable ?_)⟩
      exact hA)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨s, hsn⟩, hs0⟩, ?_⟩
  rintro ⟨w, hw⟩
  have hwS : w ∉ S := by simpa using hw
  obtain ⟨_, _, h3⟩ := hreach w.val ((alive w.val).mpr ⟨w.isLt, hwS⟩)
  exact h3

variable {sw : ℕ → ℕ → ℕ} {full : ℕ} {cands l : List ℕ} {fuel : ℕ}

/-- The walk over all sets of `j` nodes, passed by the test, gives: removing any `j` nodes
leaves the graph connected. -/
theorem connected_of_allExact
    (hadj : ∀ u w : Fin n, G.Adj u w ↔ ((u.val, w.val) ∈ mem ∨ (w.val, u.val) ∈ mem))
    (htbl : NodeCut.tblOk mem n tbl = true) (hsw : ∀ A R, sw A R = NodeCut.sweep A tbl R)
    (hfull : full = 2 ^ n - 1) (hl : l = List.range n) (j : ℕ)
    (h : NodeCut.allExact (NodeCut.okMask sw full cands fuel) l j 0 = true)
    (S : Finset (Fin n)) (hS : S.card = j) : (G.induce ((S : Set (Fin n))ᶜ)).Connected := by
  subst hl
  exact connected_of_conn G hadj htbl S (NodeCut.okMask_sound hsw hfull
    (NodeCut.allExact_sound _ _ _ _ h (nodeList S) (nodeList_sublist S)
      ((nodeList_length S).trans hS)))

/-- A table entry's mask is the neighbourhood of its node. -/
theorem testBit_tbl_iff
    (hadj : ∀ u w : Fin n, G.Adj u w ↔ ((u.val, w.val) ∈ mem ∨ (w.val, u.val) ∈ mem))
    (htbl : NodeCut.tblOk mem n tbl = true) {p : ℕ × ℕ} (hp : p ∈ tbl) (v : Fin n)
    (hv : p.1 = v.val) (i : ℕ) :
    p.2.testBit i = true ↔ ∃ hi : i < n, G.Adj v ⟨i, hi⟩ := by
  obtain ⟨_, hlt, hbits⟩ := NodeCut.tblOk_entry htbl hp
  constructor
  · intro h
    have hi : i < n := by
      by_contra hge
      have h2 : p.2 < 2 ^ i := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h2] at h
      exact Bool.noConfusion h
    refine ⟨hi, (hadj _ _).mpr ?_⟩
    have := (hbits i).mp h
    rw [hv] at this
    exact this
  · rintro ⟨hi, ha⟩
    refine (hbits i).mpr ?_
    rw [hv]
    exact (hadj _ _).mp ha

/-- The walk over all sets of `j` nodes with the "or a neighbourhood" test gives: removing `j`
nodes leaves the graph connected, unless the removed set is the neighbourhood of a node. -/
theorem connected_or_nbr_of_allExact [DecidableRel G.Adj]
    (hadj : ∀ u w : Fin n, G.Adj u w ↔ ((u.val, w.val) ∈ mem ∨ (w.val, u.val) ∈ mem))
    (htbl : NodeCut.tblOk mem n tbl = true) (hsw : ∀ A R, sw A R = NodeCut.sweep A tbl R)
    (hfull : full = 2 ^ n - 1) (hl : l = List.range n) (j : ℕ)
    (h : NodeCut.allExact (NodeCut.okOrNbr sw tbl full cands fuel) l j 0 = true)
    (S : Finset (Fin n)) (hS : S.card = j) :
    (G.induce ((S : Set (Fin n))ᶜ)).Connected ∨ ∃ v, S = G.neighborFinset v := by
  subst hl
  have hchk := NodeCut.allExact_sound _ _ _ _ h (nodeList S) (nodeList_sublist S)
    ((nodeList_length S).trans hS)
  rcases NodeCut.okOrNbr_sound hsw hfull hchk with hc | ⟨p, hp, hpD⟩
  · exact Or.inl (connected_of_conn G hadj htbl S hc)
  · right
    obtain ⟨hlt, _, _⟩ := NodeCut.tblOk_entry htbl hp
    refine ⟨⟨p.1, hlt⟩, ?_⟩
    ext w
    rw [mem_neighborFinset]
    have h1 := testBit_maskFin S w.val
    have h2 := testBit_tbl_iff G hadj htbl hp ⟨p.1, hlt⟩ rfl w.val
    have hpD' : p.2 = maskFin S := hpD
    rw [hpD'] at h2
    constructor
    · intro hw
      obtain ⟨_, ha⟩ := h2.mp (h1.mpr ⟨w.isLt, hw⟩)
      exact ha
    · intro ha
      obtain ⟨_, hw⟩ := h1.mp (h2.mpr ⟨w.isLt, ha⟩)
      exact hw

/-- No two nodes have the same neighbourhood. -/
theorem neighborFinset_injective_of_tblOk [DecidableRel G.Adj]
    (hadj : ∀ u w : Fin n, G.Adj u w ↔ ((u.val, w.val) ∈ mem ∨ (w.val, u.val) ∈ mem))
    (htbl : NodeCut.tblOk mem n tbl = true) :
    Function.Injective fun v : Fin n => G.neighborFinset v := by
  intro v w hvw
  have hvw' : G.neighborFinset v = G.neighborFinset w := hvw
  obtain ⟨p, hp, hpv⟩ := NodeCut.tblOk_cover htbl v.isLt
  obtain ⟨q, hq, hqw⟩ := NodeCut.tblOk_cover htbl w.isLt
  have hmask : p.2 = q.2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, testBit_tbl_iff G hadj htbl hp v hpv i,
      testBit_tbl_iff G hadj htbl hq w hqw i]
    constructor
    · rintro ⟨hi, ha⟩
      refine ⟨hi, ?_⟩
      rw [← mem_neighborFinset, ← hvw', mem_neighborFinset]
      exact ha
    · rintro ⟨hi, ha⟩
      refine ⟨hi, ?_⟩
      rw [← mem_neighborFinset, hvw', mem_neighborFinset]
      exact ha
  have h := NodeCut.tblOk_inj htbl hp hq (Or.inl hmask)
  exact Fin.ext (by omega)

/-- No two nodes have the same closed neighbourhood (the node with its neighbours). -/
theorem closedNeighborFinset_injective_of_tblOk [DecidableRel G.Adj]
    (hadj : ∀ u w : Fin n, G.Adj u w ↔ ((u.val, w.val) ∈ mem ∨ (w.val, u.val) ∈ mem))
    (htbl : NodeCut.tblOk mem n tbl = true) :
    Function.Injective fun v : Fin n => insert v (G.neighborFinset v) := by
  intro v w hvw
  have hvw' : insert v (G.neighborFinset v) = insert w (G.neighborFinset w) := hvw
  obtain ⟨p, hp, hpv⟩ := NodeCut.tblOk_cover htbl v.isLt
  obtain ⟨q, hq, hqw⟩ := NodeCut.tblOk_cover htbl w.isLt
  have key : ∀ (x : Fin n) (r : ℕ × ℕ), r ∈ tbl → r.1 = x.val → ∀ i : ℕ,
      (r.2 ||| NodeCut.bit r.1).testBit i = true ↔
        ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ insert x (G.neighborFinset x) := by
    intro x r hr hrx i
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_tbl_iff G hadj htbl hr x hrx i,
      NodeCut.testBit_bit, hrx]
    constructor
    · rintro (⟨hi, ha⟩ | he)
      · exact ⟨hi, Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ha)⟩
      · refine ⟨he ▸ x.isLt, ?_⟩
        have : (⟨i, he ▸ x.isLt⟩ : Fin n) = x := Fin.ext he.symm
        rw [this]
        exact Finset.mem_insert_self _ _
    · rintro ⟨hi, hm⟩
      rcases Finset.mem_insert.mp hm with he | hn
      · right
        exact (congrArg Fin.val he).symm
      · left
        exact ⟨hi, (mem_neighborFinset _ _ _).mp hn⟩
  have hmask : (p.2 ||| NodeCut.bit p.1) = (q.2 ||| NodeCut.bit q.1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, key v p hp hpv i, key w q hq hqw i, hvw']
  have h := NodeCut.tblOk_inj htbl hp hq (Or.inr hmask)
  exact Fin.ext (by omega)

end Bridge

end RelCount
