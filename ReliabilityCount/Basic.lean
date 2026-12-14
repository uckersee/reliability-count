/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# A counter for connecting link sets that the Lean kernel can run

For a graph on `Fin n` given by a list of links, the counter `cntL` walks through the list; for
every link it branches into "failed" and "working", and it keeps one label per node so that two
nodes carry the same label exactly when the working links chosen so far join them (`Rep`,
`rep_step`). At the end of the list a choice counts if all labels agree, i.e. if the working links
connect all nodes (`leaf_iff`). The result is the list "number of connecting link sets with exactly
`k` working links", `k = 0, 1, 2, …` (`cntL_spec`, `connected_count`), and the all-terminal
reliability polynomial `relPoly` is the sum of `count k * (1 - X) ^ k * X ^ (m - k)`
(`relPoly_eq_count`).

Terminology: nodes are vertices, links are edges.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2

open SimpleGraph

namespace RelCount

/-! ## Lists of labels -/

/-- Entry `i` of a list of numbers (0 beyond the end). -/
def look : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: L, i + 1 => look L i

theorem look_nil (k : ℕ) : look [] k = 0 := rfl

theorem look_map (f : ℕ → ℕ) (L : List ℕ) :
    ∀ i, i < L.length → look (L.map f) i = f (look L i) := by
  induction L with
  | nil =>
    intro i h
    exact absurd h (Nat.not_lt_zero i)
  | cons x L ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

/-- The list `s, s + 1, …` of length `k`. -/
def upFrom : ℕ → ℕ → List ℕ
  | _, 0 => []
  | s, k + 1 => s :: upFrom (s + 1) k

theorem upFrom_length (k : ℕ) : ∀ s, (upFrom s k).length = k := by
  induction k with
  | zero =>
    intro s
    rfl
  | succ k ih =>
    intro s
    show (upFrom (s + 1) k).length + 1 = k + 1
    rw [ih]

theorem look_upFrom (k : ℕ) : ∀ s i, i < k → look (upFrom s k) i = s + i := by
  induction k with
  | zero =>
    intro s i h
    exact absurd h (Nat.not_lt_zero i)
  | succ k ih =>
    intro s i h
    cases i with
    | zero =>
      show s = s + 0
      rfl
    | succ i =>
      show look (upFrom (s + 1) k) i = s + (i + 1)
      rw [ih (s + 1) i (Nat.lt_of_succ_lt_succ h)]
      omega

/-- All entries of the list equal `c`. -/
def allSame (c : ℕ) : List ℕ → Prop
  | [] => True
  | x :: L => x = c ∧ allSame c L

instance allSameDec (c : ℕ) : (L : List ℕ) → Decidable (allSame c L)
  | [] => isTrue trivial
  | x :: L =>
    match Nat.decEq x c, allSameDec c L with
    | isTrue h1, isTrue h2 => isTrue (And.intro h1 h2)
    | isFalse h1, _ => isFalse fun (h : x = c ∧ allSame c L) => h1 h.1
    | isTrue _, isFalse h2 => isFalse fun (h : x = c ∧ allSame c L) => h2 h.2

theorem allSame_iff (c : ℕ) (L : List ℕ) :
    allSame c L ↔ ∀ i, i < L.length → look L i = c := by
  induction L with
  | nil =>
    constructor
    · intro _ i h
      exact absurd h (Nat.not_lt_zero i)
    · intro _
      exact trivial
  | cons x L ih =>
    constructor
    · intro h i hi
      have h' : x = c ∧ allSame c L := h
      cases i with
      | zero => exact h'.1
      | succ i => exact ih.mp h'.2 i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      have h0 : x = c := h 0 (Nat.succ_pos _)
      have h1 : allSame c L := ih.mpr fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
      show x = c ∧ allSame c L
      exact And.intro h0 h1

/-- Give every node labelled like node `b` the label of node `a`. -/
def merge (L : List ℕ) (a b : ℕ) : List ℕ :=
  L.map fun x => if x = look L b then look L a else x

theorem merge_length (L : List ℕ) (a b : ℕ) : (merge L a b).length = L.length := by
  unfold merge
  exact List.length_map _

theorem merge_arith (x y ca cb : ℕ) :
    ((if x = cb then ca else x) = (if y = cb then ca else y)) ↔
      (x = y ∨ (x = ca ∧ cb = y) ∨ (x = cb ∧ ca = y)) := by
  by_cases hx : x = cb
  · by_cases hy : y = cb
    · rw [ite_eq_left hx, ite_eq_left hy]
      constructor
      · intro _
        omega
      · intro _
        rfl
    · rw [ite_eq_left hx, ite_eq_right hy]
      constructor
      · intro h
        omega
      · intro h
        omega
  · by_cases hy : y = cb
    · rw [ite_eq_right hx, ite_eq_left hy]
      constructor
      · intro h
        omega
      · intro h
        omega
    · rw [ite_eq_right hx, ite_eq_right hy]
      constructor
      · intro h
        omega
      · intro h
        omega

/-- The list with a single 1 at position `u`. -/
def unitAt : ℕ → List ℕ
  | 0 => [1]
  | u + 1 => 0 :: unitAt u

theorem look_unitAt : ∀ (u k : ℕ), look (unitAt u) k = if u = k then 1 else 0
  | 0, 0 => by
    show (1 : ℕ) = if (0 : ℕ) = 0 then 1 else 0
    rw [ite_eq_left (rfl : (0 : ℕ) = 0)]
  | 0, k + 1 => by
    show (0 : ℕ) = if 0 = k + 1 then 1 else 0
    have h : ¬ (0 = k + 1) := by omega
    rw [ite_eq_right h]
  | u + 1, 0 => by
    show (0 : ℕ) = if u + 1 = 0 then 1 else 0
    have h : ¬ (u + 1 = 0) := by omega
    rw [ite_eq_right h]
  | u + 1, k + 1 => by
    show look (unitAt u) k = if u + 1 = k + 1 then 1 else 0
    rw [look_unitAt u k]
    by_cases h : u = k
    · have h2 : u + 1 = k + 1 := by omega
      rw [ite_eq_left h, ite_eq_left h2]
    · have h2 : ¬ (u + 1 = k + 1) := by omega
      rw [ite_eq_right h, ite_eq_right h2]

/-- Entrywise sum of two lists (the longer one decides the length). -/
def addL : List ℕ → List ℕ → List ℕ
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => (a + b) :: addL A B

theorem look_addL : ∀ (A B : List ℕ) (k : ℕ), look (addL A B) k = look A k + look B k
  | [], B, k => by
    show look B k = look [] k + look B k
    rw [look_nil, Nat.zero_add]
  | a :: A, [], k => by
    show look (a :: A) k = look (a :: A) k + look [] k
    rw [look_nil, Nat.add_zero]
  | a :: A, b :: B, 0 => by
    show a + b = a + b
    rfl
  | a :: A, b :: B, k + 1 => by
    show look (addL A B) k = look A k + look B k
    exact look_addL A B k

/-! ## The counter -/

/-- A link given by its two end nodes, as an unordered pair. -/
def toSym {n : ℕ} (e : Fin n × Fin n) : Sym2 (Fin n) := s(e.1, e.2)

/-- The counter: for the remaining links `l`, node labels `L` and `used` working links so far,
the list whose entry `k` is the number of ways to choose working links among `l` such that all
nodes end up joined and `k` links work in total. -/
def cntL {n : ℕ} : List (Fin n × Fin n) → List ℕ → ℕ → List ℕ
  | [], L, used => if allSame (look L 0) L then unitAt used else []
  | e :: l, L, used =>
    addL (cntL l L used) (cntL l (merge L e.1.val e.2.val) (used + 1))

/-- The working links `S` connect all nodes. -/
def Conn (n : ℕ) (S : Finset (Sym2 (Fin n))) : Prop :=
  (fromEdgeSet (S : Set (Sym2 (Fin n)))).Connected

/-- The labels `L` describe the working links `S`: two nodes carry the same label exactly when
the links of `S` join them. -/
structure Rep (n : ℕ) (L : List ℕ) (S : Finset (Sym2 (Fin n))) : Prop where
  len : L.length = n
  reach : ∀ u v : Fin n, look L u.val = look L v.val ↔
    (fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable u v

/-- A labelling that is constant along links is constant along walks. -/
theorem eq_of_reachable {V : Type*} (H : SimpleGraph V) (g : V → ℕ)
    (hadj : ∀ x w, H.Adj x w → g x = g w) {u v : V} (hr : H.Reachable u v) : g u = g v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

theorem fromEdgeSet_insert_le {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) (e : Sym2 V) :
    fromEdgeSet (S : Set (Sym2 V)) ≤ fromEdgeSet ((insert e S : Finset (Sym2 V)) : Set (Sym2 V)) :=
  fromEdgeSet_mono fun _ hx =>
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))

/-- With no working links every node has its own label. -/
theorem rep_init (n : ℕ) : Rep n (upFrom 0 n) ∅ := by
  refine ⟨upFrom_length n 0, fun u v => ?_⟩
  rw [look_upFrom n 0 u.val u.isLt, look_upFrom n 0 v.val v.isLt, Finset.coe_empty,
    fromEdgeSet_empty, reachable_bot]
  constructor
  · intro h
    exact Fin.ext (by omega)
  · intro h
    rw [h]

/-- Adding the link `a — b` to the working links corresponds to merging the two labels. -/
theorem rep_step {n : ℕ} {L : List ℕ} {S : Finset (Sym2 (Fin n))} (hrep : Rep n L S)
    (a b : Fin n) : Rep n (merge L a.val b.val) (insert s(a, b) S) := by
  have hlen := hrep.len
  have hlook : ∀ u : Fin n, look (merge L a.val b.val) u.val
      = if look L u.val = look L b.val then look L a.val else look L u.val := by
    intro u
    have hu : u.val < L.length := by
      have := u.isLt
      omega
    exact look_map _ L u.val hu
  have hmono := fromEdgeSet_insert_le S s(a, b)
  have hab : (fromEdgeSet ((insert s(a, b) S : Finset (Sym2 (Fin n))) :
      Set (Sym2 (Fin n)))).Reachable a b := by
    by_cases h : a = b
    · subst h
      exact Reachable.refl _
    · have hadj : (fromEdgeSet ((insert s(a, b) S : Finset (Sym2 (Fin n))) :
          Set (Sym2 (Fin n)))).Adj a b := by
        rw [fromEdgeSet_adj]
        exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), h⟩
      exact hadj.reachable
  have hlabel : ∀ x w : Fin n,
      (fromEdgeSet ((insert s(a, b) S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Adj x w →
      look (merge L a.val b.val) x.val = look (merge L a.val b.val) w.val := by
    intro x w hxw
    have hxw' := hxw
    rw [fromEdgeSet_adj] at hxw'
    obtain ⟨hmem', hne⟩ := hxw'
    rw [hlook x, hlook w, merge_arith]
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem') with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        left
        exact ⟨by rw [h1], by rw [h2]⟩
      · right
        right
        exact ⟨by rw [h1], by rw [h2]⟩
    · left
      refine (hrep.reach x w).mpr ?_
      have hadj : (fromEdgeSet (S : Set (Sym2 (Fin n)))).Adj x w := by
        rw [fromEdgeSet_adj]
        exact ⟨Finset.mem_coe.mpr hmem, hne⟩
      exact hadj.reachable
  refine ⟨?_, fun u v => ⟨fun hg => ?_, fun hr => ?_⟩⟩
  · rw [merge_length]
    exact hlen
  · rw [hlook u, hlook v, merge_arith] at hg
    rcases hg with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Reachable.mono hmono ((hrep.reach u v).mp h)
    · exact ((Reachable.mono hmono ((hrep.reach u a).mp h1)).trans hab).trans
        (Reachable.mono hmono ((hrep.reach b v).mp h2))
    · exact ((Reachable.mono hmono ((hrep.reach u b).mp h1)).trans hab.symm).trans
        (Reachable.mono hmono ((hrep.reach a v).mp h2))
  · exact eq_of_reachable _ (fun x : Fin n => look (merge L a.val b.val) x.val) hlabel hr

/-- All labels agree exactly when the working links connect all nodes. -/
theorem leaf_iff {n : ℕ} (hn : 0 < n) {L : List ℕ} {S : Finset (Sym2 (Fin n))}
    (hrep : Rep n L S) : allSame (look L 0) L ↔ Conn n S := by
  have hlen := hrep.len
  show _ ↔ (fromEdgeSet (S : Set (Sym2 (Fin n)))).Connected
  rw [allSame_iff]
  constructor
  · intro h
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨0, hn⟩, fun w => ?_⟩
    refine (hrep.reach ⟨0, hn⟩ w).mp ?_
    have hw : w.val < L.length := by
      have := w.isLt
      omega
    exact (h w.val hw).symm
  · intro hc i hi
    have hi' : i < n := by omega
    exact (hrep.reach ⟨i, hi'⟩ ⟨0, hn⟩).mpr (hc.preconnected ⟨i, hi'⟩ ⟨0, hn⟩)

/-- **What the counter counts.** Entry `k` of the counter is the number of sets `T` of remaining
links for which `S ∪ T` connects all nodes and has exactly `k` links. -/
theorem cntL_spec {n : ℕ} (hn : 0 < n) [DecidablePred (Conn n)] (k : ℕ)
    (l : List (Fin n × Fin n)) :
    ∀ (L : List ℕ) (S : Finset (Sym2 (Fin n))), Rep n L S → (l.map toSym).Nodup →
      (∀ e ∈ l, toSym e ∉ S) →
      look (cntL l L S.card) k
        = ∑ T ∈ (l.map toSym).toFinset.powerset,
            if Conn n (S ∪ T) ∧ (S ∪ T).card = k then (1 : ℕ) else 0 := by
  induction l with
  | nil =>
    intro L S hrep _ _
    have hR : (∑ T ∈ (List.map toSym ([] : List (Fin n × Fin n))).toFinset.powerset,
        if Conn n (S ∪ T) ∧ (S ∪ T).card = k then (1 : ℕ) else 0)
        = if Conn n S ∧ S.card = k then (1 : ℕ) else 0 := by
      rw [List.map_nil, List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton,
        Finset.union_empty]
    refine Eq.trans ?_ hR.symm
    show look (if allSame (look L 0) L then unitAt S.card else []) k = _
    by_cases hc : Conn n S
    · have hall : allSame (look L 0) L := (leaf_iff hn hrep).mpr hc
      rw [ite_eq_left hall, look_unitAt]
      by_cases hk : S.card = k
      · have hk2 : Conn n S ∧ S.card = k := And.intro hc hk
        rw [ite_eq_left hk, ite_eq_left hk2]
      · have hk2 : ¬ (Conn n S ∧ S.card = k) := fun h => hk h.2
        rw [ite_eq_right hk, ite_eq_right hk2]
    · have hall : ¬ allSame (look L 0) L := fun h => hc ((leaf_iff hn hrep).mp h)
      have hk2 : ¬ (Conn n S ∧ S.card = k) := fun h => hc h.1
      have e1 : look (if allSame (look L 0) L then unitAt S.card else []) k = look [] k := by
        rw [ite_eq_right hall]
      have e2 : (if Conn n S ∧ S.card = k then (1 : ℕ) else 0) = 0 := ite_eq_right hk2
      exact e1.trans ((look_nil k).trans e2.symm)
  | cons e l ih =>
    intro L S hrep hnd hnot
    have hnd0 : (toSym e :: l.map toSym).Nodup := hnd
    have hnd' := List.nodup_cons.mp hnd0
    have heS : toSym e ∉ S := hnot e (List.mem_cons.mpr (Or.inl rfl))
    have hfin : (List.map toSym (e :: l)).toFinset = insert (toSym e) (l.map toSym).toFinset := by
      rw [List.map_cons, List.toFinset_cons]
    have hea : toSym e ∉ (l.map toSym).toFinset := fun h => hnd'.1 (List.mem_toFinset.mp h)
    have hnot1 : ∀ e' ∈ l, toSym e' ∉ S := fun e' he' =>
      hnot e' (List.mem_cons.mpr (Or.inr he'))
    have hnot2 : ∀ e' ∈ l, toSym e' ∉ insert (toSym e) S := by
      intro e' he' hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · have hm : toSym e' ∈ l.map toSym := List.mem_map.mpr ⟨e', he', rfl⟩
        rw [h] at hm
        exact hnd'.1 hm
      · exact hnot1 e' he' h
    have hrep' : Rep n (merge L e.1.val e.2.val) (insert (toSym e) S) := rep_step hrep e.1 e.2
    have h1 := ih L S hrep hnd'.2 hnot1
    have h2 := ih (merge L e.1.val e.2.val) (insert (toSym e) S) hrep' hnd'.2 hnot2
    rw [Finset.card_insert_of_notMem heS] at h2
    have h2' : look (cntL l (merge L e.1.val e.2.val) (S.card + 1)) k
        = ∑ T ∈ (l.map toSym).toFinset.powerset,
            if Conn n (S ∪ insert (toSym e) T) ∧ (S ∪ insert (toSym e) T).card = k
              then (1 : ℕ) else 0 :=
      h2.trans (Finset.sum_congr rfl fun T _ => by
        rw [Finset.insert_union, Finset.union_insert])
    have hadd := look_addL (cntL l L S.card) (cntL l (merge L e.1.val e.2.val) (S.card + 1)) k
    rw [h1, h2'] at hadd
    rw [hfin, Finset.sum_powerset_insert hea]
    exact hadd

/-! ## From the counts to the polynomial -/

theorem toFinset_card_nodup {α : Type*} [DecidableEq α] (l : List α) :
    l.Nodup → l.toFinset.card = l.length := by
  induction l with
  | nil =>
    intro _
    simp
  | cons a l ih =>
    intro h
    have h' := List.nodup_cons.mp h
    have ha : a ∉ l.toFinset := fun hm => h'.1 (List.mem_toFinset.mp hm)
    rw [List.toFinset_cons, Finset.card_insert_of_notMem ha, ih h'.2, List.length_cons]

/-- Sorting a sum over the sets with property `p` by the size of the set. -/
theorem sum_by_card {α : Type*} [DecidableEq α] (P : Finset (Finset α)) (m : ℕ)
    (hP : ∀ S ∈ P, S.card ≤ m) (p : Finset α → Prop) [DecidablePred p]
    (f : ℕ → Polynomial ℤ) :
    ∑ S ∈ P.filter p, f S.card
      = ∑ k ∈ Finset.range (m + 1),
          ((∑ S ∈ P, if p S ∧ S.card = k then (1 : ℕ) else 0 : ℕ) : Polynomial ℤ) * f k := by
  rw [Finset.sum_filter]
  have h1 : ∀ k ∈ Finset.range (m + 1),
      ((∑ S ∈ P, if p S ∧ S.card = k then (1 : ℕ) else 0 : ℕ) : Polynomial ℤ) * f k
        = ∑ S ∈ P, if p S ∧ S.card = k then f k else 0 := by
    intro k _
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : p S ∧ S.card = k
    · rw [ite_eq_left h, ite_eq_left h, Nat.cast_one, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero, zero_mul]
  refine Eq.trans ?_ (Finset.sum_congr rfl h1).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  by_cases hp : p S
  · have h2 : ∀ k ∈ Finset.range (m + 1),
        (if p S ∧ S.card = k then f k else 0) = if S.card = k then f k else 0 := by
      intro k _
      by_cases hk : S.card = k
      · have hk2 : p S ∧ S.card = k := And.intro hp hk
        rw [ite_eq_left hk2, ite_eq_left hk]
      · have hk2 : ¬ (p S ∧ S.card = k) := fun h => hk h.2
        rw [ite_eq_right hk2, ite_eq_right hk]
    have hmem : S.card ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hP S hS))
    rw [ite_eq_left hp]
    refine ((Finset.sum_congr rfl h2).trans ?_).symm
    rw [Finset.sum_ite_eq, ite_eq_left hmem]
  · have h2 : ∀ k ∈ Finset.range (m + 1), (if p S ∧ S.card = k then f k else 0) = 0 := by
      intro k _
      have hk2 : ¬ (p S ∧ S.card = k) := fun h => hp h.1
      rw [ite_eq_right hk2]
    rw [ite_eq_right hp]
    exact ((Finset.sum_congr rfl h2).trans Finset.sum_const_zero).symm

/-- The link set of a graph given by a list of links. -/
theorem edgeFinset_eq_of_list {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : List (Fin n × Fin n))
    (hadj : ∀ a b : Fin n, G.Adj a b ↔ ((a, b) ∈ l ∨ (b, a) ∈ l)) :
    G.edgeFinset = (l.map toSym).toFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | hf a b =>
    rw [SimpleGraph.mem_edgeFinset, List.mem_toFinset, List.mem_map]
    show G.Adj a b ↔ _
    rw [hadj a b]
    constructor
    · rintro (h | h)
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, (Sym2.eq_swap : s(b, a) = s(a, b))⟩
    · rintro ⟨⟨x, y⟩, hmem, heq⟩
      have heq' : s(x, y) = s(a, b) := heq
      rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [← h1, ← h2]
        exact hmem
      · right
        rw [← h1, ← h2]
        exact hmem

/-- **The counts.** For a graph on `Fin n` given by a duplicate-free list `l` of links, entry `k`
of the counter is the number of link sets with exactly `k` links that connect all nodes. -/
theorem connected_count {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidablePred (Conn n)] (l : List (Fin n × Fin n)) (hnd : (l.map toSym).Nodup)
    (hE : G.edgeFinset = (l.map toSym).toFinset) (k : ℕ) :
    (∑ S ∈ G.edgeFinset.powerset, if Conn n S ∧ S.card = k then (1 : ℕ) else 0)
      = look (cntL l (upFrom 0 n) 0) k := by
  have hs := cntL_spec hn k l (upFrom 0 n) ∅ (rep_init n) hnd
    (fun e _ => Finset.notMem_empty _)
  rw [Finset.card_empty] at hs
  rw [hs, hE]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.empty_union]

/-- The **all-terminal reliability polynomial** of a finite simple graph, in the variable
`X = q`, the probability that a link fails: the sum, over all sets `S` of links whose spanning
subgraph `fromEdgeSet S` is connected, of `(1 - X) ^ |S| * X ^ (m - |S|)`, where `m` is the number
of links. Its value at `q` is the probability that the graph stays connected when every link
fails independently with probability `q`. -/
noncomputable def relPoly {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] : Polynomial ℤ :=
  ∑ S ∈ @Finset.filter (Finset (Sym2 V))
      (fun S => (fromEdgeSet (S : Set (Sym2 V))).Connected)
      (fun _ => Classical.propDecidable _) G.edgeFinset.powerset,
    (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
      (Polynomial.X : Polynomial ℤ) ^ (G.edgeFinset.card - S.card)

/-- `relPoly` with any decidability instance for connectedness. -/
theorem relPoly_eq_sum {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [inst : DecidablePred fun S : Finset (Sym2 V) => (fromEdgeSet (S : Set (Sym2 V))).Connected] :
    relPoly G =
      ∑ S ∈ G.edgeFinset.powerset.filter (fun S : Finset (Sym2 V) =>
          (fromEdgeSet (S : Set (Sym2 V))).Connected),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (G.edgeFinset.card - S.card) := by
  have h : inst = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  subst h
  rfl

/-- **The whole polynomial.** The all-terminal reliability polynomial is the sum of
`count k * (1 - X) ^ k * X ^ (m - k)` over the numbers `k` of working links, where `m` is the
number of links and `count k` is entry `k` of the counter. -/
theorem relPoly_eq_count {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : List (Fin n × Fin n)) (hnd : (l.map toSym).Nodup)
    (hE : G.edgeFinset = (l.map toSym).toFinset) :
    relPoly G
      = ∑ k ∈ Finset.range (l.length + 1),
          ((look (cntL l (upFrom 0 n) 0) k : ℕ) : Polynomial ℤ) *
            ((1 - (Polynomial.X : Polynomial ℤ)) ^ k *
              (Polynomial.X : Polynomial ℤ) ^ (l.length - k)) := by
  have dec0 : DecidablePred fun S : Finset (Sym2 (Fin n)) =>
      (fromEdgeSet (S : Set (Sym2 (Fin n)))).Connected := fun _ => Classical.propDecidable _
  have hsum := relPoly_eq_sum G
  let dec1 : DecidablePred (Conn n) := dec0
  have hP : ∀ S ∈ G.edgeFinset.powerset, S.card ≤ G.edgeFinset.card := fun S hS =>
    Finset.card_le_card (Finset.mem_powerset.mp hS)
  have h := sum_by_card G.edgeFinset.powerset G.edgeFinset.card hP (Conn n)
    (fun k => (1 - (Polynomial.X : Polynomial ℤ)) ^ k *
      (Polynomial.X : Polynomial ℤ) ^ (G.edgeFinset.card - k))
  have hcard : G.edgeFinset.card = l.length := by
    rw [hE, toFinset_card_nodup _ hnd, List.length_map]
  have h' := hsum.trans h
  rw [hcard] at h'
  rw [h']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [connected_count hn G l hnd hE k]

end RelCount
