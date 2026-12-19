/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Node-failure reliability: every coefficient, from the checked tables.
`ReliabilityCount/Node/Count.lean` (core Lean only) defines two counters over the nodes in a fixed order,
`cnt` (the survivors stay joined) and `cntS` (every failed node keeps a surviving neighbour), and
checks their tables row by row. This file says what the counters count, in the words of
`ReliabilityCount/Node/Failure.lean`:
  * `gen_cnt_eq_sum`, `gen_cntS_eq_sum`: the packed counter is the sum over the ways the
    remaining nodes fail or survive (a union-find invariant `SInv` for `cnt`, a "failed with no
    surviving neighbour yet" invariant `WInv` for `cntS`);
  * `reach_iff`, `good_iff_not_nodeSplit`, `goodS_iff_not_nodeSilent`: the bridge to
    `NodeSplit` and `NodeSilent` on a graph on `Fin n`;
  * `split_counts`, `silent_counts`: from a checked table of the first step, the number of failed
    sets of each size that do not split the survivors (that are not silent);
  * `nodeSplitPoly_eq`, `nodeSilentPoly_eq`: the two probabilities as explicit polynomials.
-/
import ReliabilityCount.Node.Count
import ReliabilityCount.Node.Failure
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

open SimpleGraph Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RelCount
namespace NodeCount

open NodeCut (bit tb testBit_bit testBit_of_tb)

local notation "BB" => (18446744073709551616 : Nat)

/-! ## Reaching inside a set of nodes -/

section Reach

variable (adj : ℕ → ℕ → Prop)

/-- One step inside `X`. -/
def stp (X : Finset ℕ) (a b : ℕ) : Prop := a ∈ X ∧ b ∈ X ∧ adj a b

/-- `b` can be reached from `a` inside `X`. -/
def Rch (X : Finset ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (stp adj X)

variable {adj}

theorem rch_symm (hs : ∀ a b, adj a b → adj b a) {X : Finset ℕ} {a b : ℕ} (h : Rch adj X a b) :
    Rch adj X b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hs _ _ hbc.2.2⟩ ih

theorem rch_mono {X Y : Finset ℕ} (hXY : X ⊆ Y) {a b : ℕ} (h : Rch adj X a b) : Rch adj Y a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hXY hbc.1, hXY hbc.2.1, hbc.2.2⟩

/-- A way inside `X ∪ {v}` either stays in `X` or passes through `v`. -/
theorem rch_insert (hs : ∀ a b, adj a b → adj b a) {X : Finset ℕ} {v a b : ℕ} (hv : v ∉ X)
    (h : Rch adj (insert v X) a b) (ha : a ∈ X) :
    (b ∈ X → Rch adj X a b ∨ ((∃ w ∈ X, adj v w ∧ Rch adj X a w) ∧
      (∃ w ∈ X, adj v w ∧ Rch adj X b w))) ∧
    (b = v → ∃ w ∈ X, adj v w ∧ Rch adj X a w) := by
  induction h with
  | refl =>
    exact ⟨fun _ => Or.inl Relation.ReflTransGen.refl, fun h => absurd (h ▸ ha) hv⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, hadj⟩ := hbc
    rcases Finset.mem_insert.mp hc with rfl | hcX
    · refine ⟨fun h => absurd h hv, fun _ => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbX
      · exact ih.2 rfl
      · rcases ih.1 hbX with h1 | ⟨h1, _⟩
        · exact ⟨b, hbX, hs _ _ hadj, h1⟩
        · exact h1
    · refine ⟨fun _ => ?_, fun h => absurd (h ▸ hcX) hv⟩
      rcases Finset.mem_insert.mp hb with rfl | hbX
      · exact Or.inr ⟨ih.2 rfl, c, hcX, hadj, Relation.ReflTransGen.refl⟩
      · rcases ih.1 hbX with h1 | ⟨h1, w, hw, hvw, hbw⟩
        · exact Or.inl (Relation.ReflTransGen.tail h1 ⟨hbX, hcX, hadj⟩)
        · exact Or.inr ⟨h1, w, hw, hvw,
            Relation.ReflTransGen.head ⟨hcX, hbX, hs _ _ hadj⟩ hbw⟩

theorem rch_to_v (hs : ∀ a b, adj a b → adj b a) {X : Finset ℕ} {v a w : ℕ} (hw : w ∈ X)
    (hvw : adj v w) (h : Rch adj X a w) : Rch adj (insert v X) a v :=
  Relation.ReflTransGen.tail (rch_mono (Finset.subset_insert v X) h)
    ⟨Finset.mem_insert_of_mem hw, Finset.mem_insert_self v X, hs _ _ hvw⟩

end Reach

/-! ## What `mergeAll` does to the labels -/

theorem look_merge' (L : List ℕ) (v w i : ℕ) (hi : i < L.length) (hv : look L v = v) :
    look (merge L v w) i = if look L i = look L w then v else look L i := by
  rw [look_merge L v w i hi, hv]

theorem mergeAll_spec (A v : ℕ) : ∀ (E L : List ℕ), look L v = v → v < L.length →
    (∀ w ∈ E, w < L.length) → ∀ i, i < L.length →
    (look (mergeAll A v L E) i = v ∨ look (mergeAll A v L E) i = look L i) ∧
    (look (mergeAll A v L E) i = v ↔
      (look L i = v ∨ ∃ w ∈ E, tb A w = true ∧ look L i = look L w))
  | [], L, _, _, _, i, _ => by
    refine ⟨Or.inr rfl, ?_⟩
    show look L i = v ↔ _
    simp
  | w :: E, L, hv, hvl, hE, i, hi => by
    have hE' : ∀ w' ∈ E, w' < L.length := fun w' h => hE w' (List.mem_cons_of_mem _ h)
    have hw : w < L.length := hE w (List.mem_cons_self ..)
    show (look (mergeAll A v (bif tb A w then merge L v w else L) E) i = v ∨
        look (mergeAll A v (bif tb A w then merge L v w else L) E) i = look L i) ∧
      (look (mergeAll A v (bif tb A w then merge L v w else L) E) i = v ↔ _)
    cases htw : tb A w with
    | false =>
      obtain ⟨h1, h2⟩ := mergeAll_spec A v E L hv hvl hE' i hi
      refine ⟨h1, h2.trans ?_⟩
      constructor
      · rintro (h | ⟨w', hw', ht, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', ht, he⟩
      · rintro (h | ⟨w', hw', ht, he⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hw' with rfl | hw''
          · rw [htw] at ht; exact absurd ht (by decide)
          · exact Or.inr ⟨w', hw'', ht, he⟩
    | true =>
      show (look (mergeAll A v (merge L v w) E) i = v ∨
          look (mergeAll A v (merge L v w) E) i = look L i) ∧
        (look (mergeAll A v (merge L v w) E) i = v ↔ _)
      have hl1 : (merge L v w).length = L.length := merge_length L v w
      have key : ∀ j, j < L.length → look (merge L v w) j =
          if look L j = look L w then v else look L j := fun j hj => look_merge' L v w j hj hv
      have hv1 : look (merge L v w) v = v := by rw [key v hvl]; split <;> simp [hv]
      obtain ⟨h1, h2⟩ := mergeAll_spec A v E (merge L v w) hv1 (by omega)
        (fun w' h => by rw [hl1]; exact hE' w' h) i (by omega)
      rw [key i hi] at h1 h2
      refine ⟨?_, h2.trans ?_⟩
      · rcases h1 with h | h
        · exact Or.inl h
        · by_cases hc : look L i = look L w
          · rw [ite_eq_left hc] at h; exact Or.inl h
          · rw [ite_eq_right hc] at h; exact Or.inr h
      · constructor
        · rintro (h | ⟨w', hw', ht, he⟩)
          · by_cases hc : look L i = look L w
            · exact Or.inr ⟨w, List.mem_cons_self .., htw, hc⟩
            · rw [ite_eq_right hc] at h; exact Or.inl h
          · rw [key w' (hE' w' hw')] at he
            by_cases hc : look L i = look L w
            · exact Or.inr ⟨w, List.mem_cons_self .., htw, hc⟩
            · rw [ite_eq_right hc] at he
              by_cases hc' : look L w' = look L w
              · rw [ite_eq_left hc'] at he; exact Or.inl he
              · rw [ite_eq_right hc'] at he; exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', ht, he⟩
        · rintro (h | ⟨w', hw', ht, he⟩)
          · left; split <;> simp [h]
          · rcases List.mem_cons.mp hw' with rfl | hw''
            · left; rw [ite_eq_left he]
            · right; refine ⟨w', hw'', ht, ?_⟩
              rw [key w' (hE' w' hw''), he]

/-! ## The invariant of `cnt` -/

section SplitSpec

variable (adj : ℕ → ℕ → Prop)

/-- The state `(L, A)` after the processed nodes `P`, of which `X` survive. -/
structure SInv (n : ℕ) (P X : Finset ℕ) (L : List ℕ) (A : ℕ) : Prop where
  len : L.length = n
  sub : X ⊆ P
  lt : ∀ x ∈ P, x < n
  bits : ∀ i, i < n → (tb A i = true ↔ i ∈ X)
  rep : ∀ x ∈ X, ∀ y ∈ X, (look L x = look L y ↔ Rch adj X x y)
  fresh : ∀ u, u < n → u ∉ P → look L u = u
  lab : ∀ x ∈ X, look L x ∈ P

/-- The steps: each node is new, below `n`, and comes with exactly its processed neighbours. -/
def StepsAdj (n : ℕ) : Finset ℕ → List (ℕ × List ℕ) → Prop
  | _, [] => True
  | P, p :: s => p.1 < n ∧ p.1 ∉ P ∧ (∀ w, w ∈ p.2 ↔ w ∈ P ∧ adj p.1 w) ∧ StepsAdj n (insert p.1 P) s

/-- The nodes of the steps. -/
def nodesF : List (ℕ × List ℕ) → Finset ℕ
  | [] => ∅
  | p :: s => insert p.1 (nodesF s)

variable {adj}

theorem stepsAdj_notMem {n : ℕ} : ∀ (s : List (ℕ × List ℕ)) (P : Finset ℕ), StepsAdj adj n P s →
    ∀ x ∈ P, x ∉ nodesF s
  | [], _, _, _, _ => Finset.notMem_empty _
  | p :: s, P, ⟨_, hp, _, hs⟩, x, hx => by
    show x ∉ insert p.1 (nodesF s)
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h => hp (h ▸ hx), stepsAdj_notMem s _ hs x (Finset.mem_insert_of_mem hx)⟩

theorem stepsAdj_lt {n : ℕ} : ∀ (s : List (ℕ × List ℕ)) (P : Finset ℕ), StepsAdj adj n P s →
    ∀ x ∈ nodesF s, x < n
  | [], _, _, x, hx => absurd hx (Finset.notMem_empty _)
  | p :: s, P, ⟨hlt, _, _, hs⟩, x, hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hlt
    · exact stepsAdj_lt s _ hs x hx

theorem sInv_dead {n : ℕ} {P X : Finset ℕ} {L : List ℕ} {A v : ℕ} (h : SInv adj n P X L A)
    (hv : v < n) : SInv adj n (insert v P) X L A where
  len := h.len
  sub := h.sub.trans (Finset.subset_insert v P)
  lt := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact h.lt x hx
  bits := h.bits
  rep := h.rep
  fresh := fun u hu hP => h.fresh u hu (fun h' => hP (Finset.mem_insert_of_mem h'))
  lab := fun x hx => Finset.mem_insert_of_mem (h.lab x hx)

theorem sInv_alive (hs : ∀ a b, adj a b → adj b a) {n : ℕ} {P X : Finset ℕ} {L : List ℕ}
    {A v : ℕ} {E : List ℕ} (h : SInv adj n P X L A) (hv : v < n) (hvP : v ∉ P)
    (hE : ∀ w, w ∈ E ↔ w ∈ P ∧ adj v w) :
    SInv adj n (insert v P) (insert v X) (mergeAll A v L E) (Nat.lor A (bit v)) := by
  have hvX : v ∉ X := fun h' => hvP (h.sub h')
  have hLv : look L v = v := h.fresh v hv hvP
  have hEl : ∀ w ∈ E, w < L.length := fun w hw => by rw [h.len]; exact h.lt w ((hE w).mp hw).1
  have hvl : v < L.length := by rw [h.len]; exact hv
  have sp := fun i (hi : i < n) => mergeAll_spec A v E L hLv hvl hEl i (by rw [h.len]; exact hi)
  set L' := mergeAll A v L E with hL'
  -- the labels of surviving nodes are processed nodes, so never `v`
  have hlabv : ∀ x ∈ X, look L x ≠ v := fun x hx he => hvP (he ▸ h.lab x hx)
  have hxlt : ∀ x ∈ X, x < n := fun x hx => h.lt x (h.sub hx)
  -- `x` in `X` gets label `v` exactly when it reaches a surviving neighbour of `v`
  have hN : ∀ x ∈ X, (look L' x = v ↔ ∃ w ∈ X, adj v w ∧ Rch adj X x w) := by
    intro x hx
    rw [(sp x (hxlt x hx)).2]
    constructor
    · rintro (h1 | ⟨w, hwE, htw, he⟩)
      · exact absurd h1 (hlabv x hx)
      · have hwn : w < n := h.lt w ((hE w).mp hwE).1
        have hwX : w ∈ X := (h.bits w hwn).mp htw
        exact ⟨w, hwX, ((hE w).mp hwE).2, (h.rep x hx w hwX).mp he⟩
    · rintro ⟨w, hwX, hvw, hr⟩
      exact Or.inr ⟨w, (hE w).mpr ⟨h.sub hwX, hvw⟩, (h.bits w (hxlt w hwX)).mpr hwX,
        (h.rep x hx w hwX).mpr hr⟩
  have hL'v : look L' v = v := (sp v hv).2.mpr (Or.inl hLv)
  have hold : ∀ x ∈ X, look L' x ≠ v → look L' x = look L x := fun x hx hne =>
    ((sp x (hxlt x hx)).1.resolve_left hne)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL', mergeAll_length]; exact h.len
  · exact Finset.insert_subset_insert v h.sub
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact h.lt x hx
  · intro i hi
    rw [tb_lor_bit, Bool.or_eq_true, h.bits i hi, Finset.mem_insert, decide_eq_true_iff]
    exact ⟨fun h' => h'.elim Or.inr (fun e => Or.inl e.symm),
      fun h' => h'.elim (fun e => Or.inr e.symm) Or.inl⟩
  · -- the labels group the survivors as reaching does
    have both : ∀ x ∈ X, ∀ y ∈ X, (look L' x = look L' y ↔ Rch adj (insert v X) x y) := by
      intro x hx y hy
      constructor
      · intro he
        by_cases hxv : look L' x = v
        · obtain ⟨w, hw, hvw, hxw⟩ := (hN x hx).mp hxv
          obtain ⟨w', hw', hvw', hyw'⟩ := (hN y hy).mp (he ▸ hxv)
          exact (rch_to_v hs hw hvw hxw).trans (rch_symm hs (rch_to_v hs hw' hvw' hyw'))
        · have hyv : look L' y ≠ v := he ▸ hxv
          rw [hold x hx hxv, hold y hy hyv] at he
          exact rch_mono (Finset.subset_insert v X) ((h.rep x hx y hy).mp he)
      · intro hr
        rcases (rch_insert hs hvX hr hx).1 hy with h1 | ⟨hNx, hNy⟩
        · by_cases hxv : look L' x = v
          · obtain ⟨w, hw, hvw, hxw⟩ := (hN x hx).mp hxv
            have hyv : look L' y = v :=
              (hN y hy).mpr ⟨w, hw, hvw, (rch_symm hs h1).trans hxw⟩
            rw [hxv, hyv]
          · have hyv : look L' y ≠ v := by
              intro hyv
              obtain ⟨w, hw, hvw, hyw⟩ := (hN y hy).mp hyv
              exact hxv ((hN x hx).mpr ⟨w, hw, hvw, h1.trans hyw⟩)
            rw [hold x hx hxv, hold y hy hyv]
            exact (h.rep x hx y hy).mpr h1
        · rw [(hN x hx).mpr hNx, (hN y hy).mpr hNy]
    have withv : ∀ x ∈ X, (look L' x = look L' v ↔ Rch adj (insert v X) x v) := by
      intro x hx
      rw [hL'v, hN x hx]
      constructor
      · rintro ⟨w, hw, hvw, hxw⟩; exact rch_to_v hs hw hvw hxw
      · intro hr; exact (rch_insert hs hvX hr hx).2 rfl
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
      · rw [eq_comm, withv y hy']
        exact ⟨rch_symm hs, rch_symm hs⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact withv x hx'
      · exact both x hx' y hy'
  · intro u hu huP
    have huP' : u ∉ P := fun h' => huP (Finset.mem_insert_of_mem h')
    have huv : u ≠ v := fun e => huP (e ▸ Finset.mem_insert_self v P)
    have hne : look L' u ≠ v := by
      intro hne'
      rw [(sp u hu).2, h.fresh u hu huP'] at hne'
      rcases hne' with h1 | ⟨w, hwE, htw, he⟩
      · exact huv h1
      · have hwn : w < n := h.lt w ((hE w).mp hwE).1
        have hwX : w ∈ X := (h.bits w hwn).mp htw
        exact huP' (he ▸ h.lab w hwX)
    rw [(sp u hu).1.resolve_left hne, h.fresh u hu huP']
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hL'v]; exact Finset.mem_insert_self _ P
    · by_cases hxv : look L' x = v
      · rw [hxv]; exact Finset.mem_insert_self v P
      · rw [hold x hx' hxv]; exact Finset.mem_insert_of_mem (h.lab x hx')

/-- All survivors reach each other. -/
def Good (adj : ℕ → ℕ → Prop) (X : Finset ℕ) : Prop := ∀ x ∈ X, ∀ y ∈ X, Rch adj X x y

theorem okLeaf_iff_good {n : ℕ} {P X : Finset ℕ} {L : List ℕ} {A : ℕ} (h : SInv adj n P X L A) :
    okLeaf n A L = true ↔ Good adj X := by
  rw [okLeaf_iff]
  constructor
  · intro h1 x hx y hy
    have hxn := h.lt x (h.sub hx)
    have hyn := h.lt y (h.sub hy)
    exact (h.rep x hx y hy).mp (h1 x y hxn hyn ((h.bits x hxn).mpr hx) ((h.bits y hyn).mpr hy))
  · intro h1 i j hi hj hai haj
    have hiX := (h.bits i hi).mp hai
    have hjX := (h.bits j hj).mp haj
    exact (h.rep i hiX j hjX).mpr (h1 i hiX j hjX)

theorem gen_unitAt_ite (b : Bool) (u : ℕ) :
    gen (bif b then unitAt u else []) = if b = true then BB ^ u else 0 := by
  cases b
  · rfl
  · show gen (unitAt u) = _
    rw [gen_unitAt]; rfl

/-- **The counter `cnt` is the sum over the ways the remaining nodes fail or survive.** -/
theorem gen_cnt_eq_sum (hs : ∀ a b, adj a b → adj b a) (n : ℕ) :
    ∀ (s : List (ℕ × List ℕ)) (P X : Finset ℕ) (L : List ℕ) (A u : ℕ),
    SInv adj n P X L A → StepsAdj adj n P s →
    gen (cnt n s L A u) = ∑ T ∈ (nodesF s).powerset,
      if Good adj (X ∪ T) then BB ^ (u + ((nodesF s) \ T).card) else 0
  | [], P, X, L, A, u, h, _ => by
    show gen (bif okLeaf n A L then unitAt u else []) = _
    rw [gen_unitAt_ite]
    simp only [nodesF, Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty,
      Finset.sdiff_empty, Finset.card_empty, Nat.add_zero]
    by_cases hg : Good adj X
    · rw [ite_eq_left ((okLeaf_iff_good h).mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (fun h' => hg ((okLeaf_iff_good h).mp h')), ite_eq_right hg]
  | (v, E) :: s, P, X, L, A, u, h, hst => by
    obtain ⟨hv, hvP, hE, hst'⟩ := hst
    have hvs : v ∉ nodesF s := stepsAdj_notMem s _ hst' v (Finset.mem_insert_self v P)
    show gen (addL (cnt n s L A (u + 1)) (cnt n s (mergeAll A v L E) (Nat.lor A (bit v)) u)) =
      ∑ T ∈ (insert v (nodesF s)).powerset, _
    rw [gen_addL, Finset.sum_powerset_insert hvs,
      gen_cnt_eq_sum hs n s _ X L A (u + 1) (sInv_dead h hv) hst',
      gen_cnt_eq_sum hs n s _ _ _ _ u (sInv_alive hs h hv hvP hE) hst']
    congr 1
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hvT : v ∉ T := fun h' => hvs (Finset.mem_powerset.mp hT h')
      show _ = if Good adj (X ∪ T) then BB ^ (u + (insert v (nodesF s) \ T).card) else 0
      rw [Finset.insert_sdiff_of_notMem _ hvT,
        Finset.card_insert_of_notMem (fun h' => hvs (Finset.mem_sdiff.mp h').1), Nat.add_right_comm,
        Nat.add_assoc]
    · refine Finset.sum_congr rfl fun T hT => ?_
      show (if Good adj (insert v X ∪ T) then BB ^ (u + (nodesF s \ T).card) else 0) =
        if Good adj (X ∪ insert v T) then BB ^ (u + (insert v (nodesF s) \ insert v T).card) else 0
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hvs, Finset.union_insert,
        Finset.insert_union]

end SplitSpec

/-! ## The invariant of `cntS` -/

section SilentSpec

variable {adj : ℕ → ℕ → Prop}

theorem anyAlive_iff (Al : ℕ) : ∀ E : List ℕ, anyAlive Al E = true ↔ ∃ w ∈ E, tb Al w = true
  | [] => by simp [anyAlive]
  | w :: E => by
    show (tb Al w || anyAlive Al E) = true ↔ _
    rw [Bool.or_eq_true, anyAlive_iff Al E]
    constructor
    · rintro (h | ⟨w', hw', h⟩)
      · exact ⟨w, List.mem_cons_self .., h⟩
      · exact ⟨w', List.mem_cons_of_mem _ hw', h⟩
    · rintro ⟨w', hw', h⟩
      rcases List.mem_cons.mp hw' with rfl | hw''
      · exact Or.inl h
      · exact Or.inr ⟨w', hw'', h⟩

theorem tb_clearAll_iff (x : ℕ) : ∀ (E : List ℕ) (Un : ℕ),
    tb (clearAll Un E) x = true ↔ tb Un x = true ∧ x ∉ E
  | [], Un => by simp [clearAll]
  | w :: E, Un => by
    show tb (clearAll (bif tb Un w then Nat.xor Un (bit w) else Un) E) x = true ↔ _
    rw [tb_clearAll_iff x E]
    have h1 : tb (bif tb Un w then Nat.xor Un (bit w) else Un) x = true ↔
        tb Un x = true ∧ x ≠ w := by
      cases hw : tb Un w
      · show tb Un x = true ↔ _
        constructor
        · intro h; exact ⟨h, fun e => by rw [e, hw] at h; exact absurd h (by decide)⟩
        · exact fun h => h.1
      · show tb (Nat.xor Un (bit w)) x = true ↔ _
        rw [tb_xor_bit]
        by_cases e : w = x
        · subst e; rw [hw]; simp
        · rw [decide_eq_false e, Bool.xor_false]
          exact ⟨fun h => ⟨h, fun e' => e e'.symm⟩, fun h => h.1⟩
    rw [h1, List.mem_cons, not_or]
    tauto

/-- The state `(Al, Un)` after the processed nodes `P`, of which `X` survive: `Al` marks the
survivors, `Un` the failed nodes with no surviving neighbour among the processed ones. -/
structure WInv (adj : ℕ → ℕ → Prop) (n : ℕ) (P X : Finset ℕ) (Al Un : ℕ) : Prop where
  sub : X ⊆ P
  lt : ∀ x ∈ P, x < n
  bitsA : ∀ i, i < n → (tb Al i = true ↔ i ∈ X)
  bitsU : ∀ i, tb Un i = true ↔ (i ∈ P ∧ i ∉ X ∧ ∀ w ∈ X, ¬ adj i w)

theorem wInv_dead (hs : ∀ a b, adj a b → adj b a) {n : ℕ} {P X : Finset ℕ} {Al Un v : ℕ}
    {E : List ℕ} (h : WInv adj n P X Al Un) (hv : v < n) (hvP : v ∉ P)
    (hE : ∀ w, w ∈ E ↔ w ∈ P ∧ adj v w) :
    WInv adj n (insert v P) X Al (bif anyAlive Al E then Un else Nat.lor Un (bit v)) := by
  have hvX : v ∉ X := fun h' => hvP (h.sub h')
  have hany : anyAlive Al E = true ↔ ∃ w ∈ X, adj v w := by
    rw [anyAlive_iff]
    constructor
    · rintro ⟨w, hw, ht⟩
      have hwP := ((hE w).mp hw).1
      exact ⟨w, (h.bitsA w (h.lt w hwP)).mp ht, ((hE w).mp hw).2⟩
    · rintro ⟨w, hw, hvw⟩
      exact ⟨w, (hE w).mpr ⟨h.sub hw, hvw⟩, (h.bitsA w (h.lt w (h.sub hw))).mpr hw⟩
  refine ⟨h.sub.trans (Finset.subset_insert v P), ?_, h.bitsA, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact h.lt x hx
  · intro i
    cases ha : anyAlive Al E
    · show tb (Nat.lor Un (bit v)) i = true ↔ _
      have hno : ¬ ∃ w ∈ X, adj v w := fun e => by rw [hany.mpr e] at ha; exact absurd ha (by decide)
      rw [tb_lor_bit, Bool.or_eq_true, h.bitsU i, decide_eq_true_iff, Finset.mem_insert]
      constructor
      · rintro (⟨hi, hiX, hw⟩ | rfl)
        · exact ⟨Or.inr hi, hiX, hw⟩
        · exact ⟨Or.inl rfl, hvX, fun w hw hvw => hno ⟨w, hw, hvw⟩⟩
      · rintro ⟨rfl | hi, hiX, hw⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨hi, hiX, hw⟩
    · show tb Un i = true ↔ _
      obtain ⟨w0, hw0, hvw0⟩ := hany.mp ha
      rw [h.bitsU i, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hiX, hw⟩; exact ⟨Or.inr hi, hiX, hw⟩
      · rintro ⟨rfl | hi, hiX, hw⟩
        · exact absurd hvw0 (hw w0 hw0)
        · exact ⟨hi, hiX, hw⟩

theorem wInv_alive (hs : ∀ a b, adj a b → adj b a) {n : ℕ} {P X : Finset ℕ} {Al Un v : ℕ}
    {E : List ℕ} (h : WInv adj n P X Al Un) (hv : v < n) (hvP : v ∉ P)
    (hE : ∀ w, w ∈ E ↔ w ∈ P ∧ adj v w) :
    WInv adj n (insert v P) (insert v X) (Nat.lor Al (bit v)) (clearAll Un E) := by
  refine ⟨Finset.insert_subset_insert v h.sub, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact h.lt x hx
  · intro i hi
    rw [tb_lor_bit, Bool.or_eq_true, h.bitsA i hi, Finset.mem_insert, decide_eq_true_iff]
    exact ⟨fun h' => h'.elim Or.inr (fun e => Or.inl e.symm),
      fun h' => h'.elim (fun e => Or.inr e.symm) Or.inl⟩
  · intro i
    rw [tb_clearAll_iff, h.bitsU i, Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hi, hiX, hw⟩, hiE⟩
      have hiv : i ≠ v := fun e => hvP (e ▸ hi)
      refine ⟨Or.inr hi, fun h' => h'.elim hiv hiX, fun w hwm hiw => ?_⟩
      rcases Finset.mem_insert.mp hwm with rfl | hw'
      · exact hiE ((hE i).mpr ⟨hi, hs _ _ hiw⟩)
      · exact hw w hw' hiw
    · rintro ⟨hi, hiX, hw⟩
      have hiv : i ≠ v := fun e => hiX (Or.inl e)
      have hiP : i ∈ P := hi.resolve_left hiv
      refine ⟨⟨hiP, fun h' => hiX (Or.inr h'), fun w hw' => hw w (Finset.mem_insert_of_mem hw')⟩, ?_⟩
      intro hiE
      exact hw v (Finset.mem_insert_self v X) (hs _ _ ((hE i).mp hiE).2)

/-- Every failed node of `Pf` has a surviving neighbour. -/
def GoodS (adj : ℕ → ℕ → Prop) (Pf X : Finset ℕ) : Prop := ∀ i ∈ Pf, i ∉ X → ∃ w ∈ X, adj i w

theorem beq_zero_iff_goodS {n : ℕ} {P X : Finset ℕ} {Al Un : ℕ} (h : WInv adj n P X Al Un) :
    Nat.beq Un 0 = true ↔ GoodS adj P X := by
  rw [beq_true]
  constructor
  · intro h0 i hi hiX
    by_contra hno
    push Not at hno
    have := (h.bitsU i).mpr ⟨hi, hiX, hno⟩
    rw [h0, tb_eq, Nat.zero_testBit] at this
    exact absurd this (by decide)
  · intro hg
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, ← tb_eq]
    cases ht : tb Un i
    · rfl
    · obtain ⟨hi, hiX, hw⟩ := (h.bitsU i).mp ht
      obtain ⟨w, hwX, hiw⟩ := hg i hi hiX
      exact absurd hiw (hw w hwX)

/-- **The counter `cntS` is the sum over the ways the remaining nodes fail or survive.** -/
theorem gen_cntS_eq_sum (hs : ∀ a b, adj a b → adj b a) (n : ℕ) :
    ∀ (s : List (ℕ × List ℕ)) (P X : Finset ℕ) (Al Un u : ℕ),
    WInv adj n P X Al Un → StepsAdj adj n P s →
    gen (cntS s Al Un u) = ∑ T ∈ (nodesF s).powerset,
      if GoodS adj (P ∪ nodesF s) (X ∪ T) then BB ^ (u + ((nodesF s) \ T).card) else 0
  | [], P, X, Al, Un, u, h, _ => by
    show gen (bif Nat.beq Un 0 then unitAt u else []) = _
    rw [gen_unitAt_ite]
    simp only [nodesF, Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty,
      Finset.sdiff_empty, Finset.card_empty, Nat.add_zero]
    by_cases hg : GoodS adj P X
    · rw [ite_eq_left ((beq_zero_iff_goodS h).mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (fun h' => hg ((beq_zero_iff_goodS h).mp h')), ite_eq_right hg]
  | (v, E) :: s, P, X, Al, Un, u, h, hst => by
    obtain ⟨hv, hvP, hE, hst'⟩ := hst
    have hvs : v ∉ nodesF s := stepsAdj_notMem s _ hst' v (Finset.mem_insert_self v P)
    have hPf : insert v P ∪ nodesF s = P ∪ insert v (nodesF s) := by
      rw [Finset.insert_union, Finset.union_insert]
    show gen (addL (cntS s Al (bif anyAlive Al E then Un else Nat.lor Un (bit v)) (u + 1))
      (cntS s (Nat.lor Al (bit v)) (clearAll Un E) u)) = ∑ T ∈ (insert v (nodesF s)).powerset, _
    rw [gen_addL, Finset.sum_powerset_insert hvs,
      gen_cntS_eq_sum hs n s _ X Al _ (u + 1) (wInv_dead hs h hv hvP hE) hst',
      gen_cntS_eq_sum hs n s _ _ _ _ u (wInv_alive hs h hv hvP hE) hst', hPf]
    congr 1
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hvT : v ∉ T := fun h' => hvs (Finset.mem_powerset.mp hT h')
      show _ = if GoodS adj (P ∪ insert v (nodesF s)) (X ∪ T) then
        BB ^ (u + (insert v (nodesF s) \ T).card) else 0
      rw [Finset.insert_sdiff_of_notMem _ hvT,
        Finset.card_insert_of_notMem (fun h' => hvs (Finset.mem_sdiff.mp h').1), Nat.add_right_comm,
        Nat.add_assoc]
    · refine Finset.sum_congr rfl fun T hT => ?_
      show (if GoodS adj (P ∪ insert v (nodesF s)) (insert v X ∪ T) then
          BB ^ (u + (nodesF s \ T).card) else 0) =
        if GoodS adj (P ∪ insert v (nodesF s)) (X ∪ insert v T) then
          BB ^ (u + (insert v (nodesF s) \ insert v T).card) else 0
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hvs,
        show insert v X ∪ T = X ∪ insert v T by rw [Finset.union_insert, Finset.insert_union]]

end SilentSpec

/-! ## Reading off the counts -/

section Digits

theorem gen_eq_sum : ∀ c : List ℕ, gen c = ∑ k ∈ Finset.range c.length, c.getD k 0 * BB ^ k
  | [] => rfl
  | x :: c => by
    rw [List.length_cons, Finset.sum_range_succ', gen, gen_eq_sum c, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [Nat.add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem sum_digits_inj : ∀ (m : ℕ) (a b : ℕ → ℕ), (∀ k < m, a k < BB) → (∀ k < m, b k < BB) →
    ∑ k ∈ Finset.range m, a k * BB ^ k = ∑ k ∈ Finset.range m, b k * BB ^ k →
    ∀ k < m, a k = b k
  | 0, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, a, b, ha, hb, h, k, hk => by
    have split : ∀ f : ℕ → ℕ, ∑ k ∈ Finset.range (m + 1), f k * BB ^ k =
        f 0 + BB * ∑ k ∈ Finset.range m, f (k + 1) * BB ^ k := by
      intro f
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, Nat.add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [split a, split b] at h
    have ha0 := ha 0 (Nat.succ_pos m)
    have hb0 := hb 0 (Nat.succ_pos m)
    have hmod := congrArg (· % BB) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] at hmod
    have hdiv := congrArg (· / BB) h
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt ha0, Nat.div_eq_of_lt hb0, Nat.zero_add, Nat.zero_add] at hdiv
    rcases k with _ | k
    · exact hmod
    · exact sum_digits_inj m (fun k => a (k + 1)) (fun k => b (k + 1))
        (fun k hk => ha _ (by omega)) (fun k hk => hb _ (by omega)) hdiv k (by omega)

theorem sum_powerset_fiber (n : ℕ) (Q : Finset ℕ → Prop) :
    ∑ T ∈ (Finset.range n).powerset, (if Q T then BB ^ (0 + (Finset.range n \ T).card) else 0) =
    ∑ k ∈ Finset.range (n + 1), ((Finset.range n).powerset.filter
      (fun T => Q T ∧ (Finset.range n \ T).card = k)).card * BB ^ k := by
  have hmap : ∀ T ∈ (Finset.range n).powerset, (Finset.range n \ T).card ∈ Finset.range (n + 1) := by
    intro T _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc (Finset.range n \ T).card ≤ (Finset.range n).card :=
          Finset.card_le_card Finset.sdiff_subset
      _ = n := Finset.card_range n
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ∑ T ∈ (Finset.range n).powerset with (Finset.range n \ T).card = k,
        (if Q T then BB ^ (0 + (Finset.range n \ T).card) else 0)
      = ∑ T ∈ (Finset.range n).powerset with (Finset.range n \ T).card = k,
        (if Q T then BB ^ k else 0) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [(Finset.mem_filter.mp hT).2, Nat.zero_add]
    _ = (((Finset.range n).powerset.filter fun T => (Finset.range n \ T).card = k).filter Q).card *
          BB ^ k := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, Nat.add_zero]
    _ = _ := by
        rw [Finset.filter_filter]
        congr 2
        ext T
        simp only [Finset.mem_filter]
        tauto

theorem counts_of_gen (n : ℕ) (hn : 2 ^ n < BB) (Q : Finset ℕ → Prop) (c : List ℕ)
    (hlen : c.length = n + 1) (hc : ∀ x ∈ c, x < BB)
    (h : ∑ T ∈ (Finset.range n).powerset,
      (if Q T then BB ^ (0 + (Finset.range n \ T).card) else 0) = gen c) (k : ℕ) :
    ((Finset.range n).powerset.filter (fun T => Q T ∧ (Finset.range n \ T).card = k)).card =
      c.getD k 0 := by
  by_cases hk : k < n + 1
  · rw [sum_powerset_fiber, gen_eq_sum, hlen] at h
    refine sum_digits_inj (n + 1) _ _ (fun k _ => ?_) (fun k hk' => ?_) h k hk
    · calc _ ≤ (Finset.range n).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ n := by rw [Finset.card_powerset, Finset.card_range]
        _ < BB := hn
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hc _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro T _ ⟨_, hT⟩
    have : (Finset.range n \ T).card ≤ n :=
      (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range n).le
    omega

end Digits

/-! ## The bridge to a graph on `Fin n` -/

section Bridge

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Adjacency on node numbers. -/
def adjN (a b : ℕ) : Prop := ∃ ha : a < n, ∃ hb : b < n, G.Adj ⟨a, ha⟩ ⟨b, hb⟩

theorem adjN_symm : ∀ a b, adjN G a b → adjN G b a :=
  fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩

/-- The failed nodes when the nodes of `T` survive. -/
def failSet (n : ℕ) (T : Finset ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val ∉ T

theorem mem_compl_failSet {T : Finset ℕ} {x : Fin n} :
    x ∈ ((failSet n T : Set (Fin n))ᶜ) ↔ x.val ∈ T := by
  simp [failSet]

theorem reach_iff {T : Finset ℕ} (x y : Fin n) (hx : x ∈ ((failSet n T : Set (Fin n))ᶜ))
    (hy : y ∈ ((failSet n T : Set (Fin n))ᶜ)) :
    (G.induce ((failSet n T : Set (Fin n))ᶜ)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ↔
      Rch (adjN G) T x.val y.val := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    have key : ∀ u w : ((failSet n T : Set (Fin n))ᶜ : Set (Fin n)),
        Relation.ReflTransGen (G.induce ((failSet n T : Set (Fin n))ᶜ)).Adj u w →
        Rch (adjN G) T u.1.val w.1.val := by
      intro u w huw
      induction huw with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        refine Relation.ReflTransGen.tail ih ⟨mem_compl_failSet.mp (Subtype.prop _),
          mem_compl_failSet.mp (Subtype.prop _), ⟨Fin.isLt _, Fin.isLt _, ?_⟩⟩
        exact SimpleGraph.induce_adj.mp hbc
    exact key _ _ h
  · intro h
    have key : ∀ b, Rch (adjN G) T x.val b → ∀ (hb : b < n)
        (hmb : (⟨b, hb⟩ : Fin n) ∈ ((failSet n T : Set (Fin n))ᶜ)),
        (G.induce ((failSet n T : Set (Fin n))ᶜ)).Reachable ⟨x, hx⟩ ⟨⟨b, hb⟩, hmb⟩ := by
      intro b hr
      induction hr with
      | refl => intro hb hmb; exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        intro hc hmc
        obtain ⟨hbT, hcT, hb', hc', hadj⟩ := hbc
        have hmb : (⟨b, hb'⟩ : Fin n) ∈ ((failSet n T : Set (Fin n))ᶜ) := mem_compl_failSet.mpr hbT
        exact (ih hb' hmb).trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj))
    exact key y.val h y.isLt hy

theorem good_iff_not_nodeSplit {T : Finset ℕ} (hT : T ⊆ Finset.range n) :
    Good (adjN G) T ↔ ¬ NodeSplit G (failSet n T) := by
  unfold NodeSplit
  rw [not_not]
  constructor
  · rintro hg ⟨x, hx⟩ ⟨y, hy⟩
    have hxT := mem_compl_failSet.mp hx
    have hyT := mem_compl_failSet.mp hy
    exact (reach_iff G x y hx hy).mpr (hg _ hxT _ hyT)
  · intro hp x hx y hy
    have hxn : x < n := Finset.mem_range.mp (hT hx)
    have hyn : y < n := Finset.mem_range.mp (hT hy)
    have h1 := (reach_iff G ⟨x, hxn⟩ ⟨y, hyn⟩ (mem_compl_failSet.mpr hx) (mem_compl_failSet.mpr hy)).mp
      (hp _ _)
    exact h1

theorem goodS_iff_not_nodeSilent (T : Finset ℕ) :
    GoodS (adjN G) (Finset.range n) T ↔ ¬ NodeSilent G (failSet n T) := by
  unfold NodeSilent GoodS
  constructor
  · rintro hg ⟨v, hv, hall⟩
    have hvT : v.val ∉ T := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hwT, hvn, hwn, hadj⟩ := hg v.val (Finset.mem_range.mpr v.isLt) hvT
    have := hall ⟨w, hwn⟩ hadj
    exact (Finset.mem_filter.mp this).2 hwT
  · intro hns i hi hiT
    by_contra hno
    apply hns
    refine ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩, ?_⟩
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hwT => hno ⟨w.val, hwT, ?_⟩⟩
    exact ⟨Finset.mem_range.mp hi, w.isLt, hw⟩

theorem card_failSet (T : Finset ℕ) : (failSet n T).card = (Finset.range n \ T).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext a
  simp only [Finset.mem_map, failSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨ha, hT⟩; exact ⟨⟨a, ha⟩, hT, rfl⟩

theorem card_filter_failSet (k : ℕ) (Pf : Finset (Fin n) → Prop) (Q : Finset ℕ → Prop)
    (hPQ : ∀ T ⊆ Finset.range n, Pf (failSet n T) ↔ Q T) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ Pf S).card =
      ((Finset.range n).powerset.filter (fun T => Q T ∧ (Finset.range n \ T).card = k)).card := by
  let surv : Finset (Fin n) → Finset ℕ := fun S =>
    (Finset.range n).filter fun a => ∀ h : a < n, (⟨a, h⟩ : Fin n) ∉ S
  have hsurv : ∀ S, surv S ⊆ Finset.range n := fun S => Finset.filter_subset _ _
  have hinv1 : ∀ S, failSet n (surv S) = S := by
    intro S; ext i
    simp only [failSet, surv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · intro h; by_contra hi; exact h ⟨i.isLt, fun _ => hi⟩
    · rintro hi ⟨_, h⟩; exact h i.isLt hi
  have hinv2 : ∀ T ⊆ Finset.range n, surv (failSet n T) = T := by
    intro T hT; ext a
    simp only [failSet, surv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      not_not]
    constructor
    · rintro ⟨ha, h⟩; exact h ha
    · intro ha; exact ⟨Finset.mem_range.mp (hT ha), fun _ => ha⟩
  refine Finset.card_bij' (fun S _ => surv S) (fun T _ => failSet n T) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hc, hp⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsurv S), ?_, ?_⟩
    · rw [← hPQ _ (hsurv S), hinv1]; exact hp
    · rw [← card_failSet, hinv1, hc]
  · intro T hT
    obtain ⟨hTs, hq, hc⟩ := Finset.mem_filter.mp hT
    have hTs' := Finset.mem_powerset.mp hTs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [card_failSet, hc]
    · exact (hPQ T hTs').mpr hq
  · intro S _; exact hinv1 S
  · intro T hT; exact hinv2 T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

end Bridge

/-! ## The counts from a checked table -/

section Counts

theorem look_getD : ∀ (L : List ℕ) (i : ℕ), look L i = L.getD i 0
  | [], _ => by simp [look]
  | x :: L, 0 => by simp [look]
  | x :: L, i + 1 => by simp [look, look_getD L i]

theorem sInv_init (adj : ℕ → ℕ → Prop) (n : ℕ) : SInv adj n ∅ ∅ (List.range n) 0 where
  len := List.length_range
  sub := Finset.Subset.refl _
  lt := fun x hx => absurd hx (Finset.notMem_empty x)
  bits := fun i _ => by rw [tb_eq, Nat.zero_testBit]; simp
  rep := fun x hx => absurd hx (Finset.notMem_empty x)
  fresh := fun u hu _ => by
    rw [look_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hu)]
    simp
  lab := fun x hx => absurd hx (Finset.notMem_empty x)

theorem wInv_init (adj : ℕ → ℕ → Prop) (n : ℕ) : WInv adj n ∅ ∅ 0 0 where
  sub := Finset.Subset.refl _
  lt := fun x hx => absurd hx (Finset.notMem_empty x)
  bitsA := fun i _ => by rw [tb_eq, Nat.zero_testBit]; simp
  bitsU := fun i => by rw [tb_eq, Nat.zero_testBit]; simp

theorem nodesF_eq {adj : ℕ → ℕ → Prop} {n : ℕ} {S0 : List (ℕ × List ℕ)}
    (hS : StepsAdj adj n ∅ S0) (hcov : ∀ i < n, i ∈ nodesF S0) : nodesF S0 = Finset.range n := by
  ext i
  rw [Finset.mem_range]
  exact ⟨stepsAdj_lt S0 ∅ hS i, hcov i⟩

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- **The survivors-stay-joined counts.** From the checked table of the first step: the number of
failed sets of each size `k` that leave the survivors joined is entry `k` of `c`. -/
theorem split_counts (S0 : List (ℕ × List ℕ)) (hS : StepsAdj (adjN G) n ∅ S0)
    (hcov : ∀ i < n, i ∈ nodesF S0) {b mk K0 V0 wk wv : ℕ}
    (hT : Tab (gv n S0) (decL n b mk) K0 V0 wk wv 1)
    (hK : decL n b mk (rd K0 wk 0) = (List.range n, 0)) (c : List ℕ) (hV : rd V0 wv 0 = gen c)
    (hlen : c.length = n + 1) (hc : ∀ x ∈ c, x < BB) (hn : 2 ^ n < BB) (k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ ¬ NodeSplit G S).card =
      c.getD k 0 := by
  have h0 := hT 0 Nat.one_pos
  rw [hK, hV] at h0
  have hsum := gen_cnt_eq_sum (adjN_symm G) n S0 ∅ ∅ (List.range n) 0 0 (sInv_init _ n) hS
  rw [nodesF_eq hS hcov] at hsum
  simp only [Finset.empty_union] at hsum
  have hc' := counts_of_gen n hn (Good (adjN G)) c hlen hc (hsum.symm.trans h0) k
  rw [← hc']
  convert card_filter_failSet k (fun S => ¬ NodeSplit G S) (Good (adjN G))
    (fun T hT => (good_iff_not_nodeSplit G hT).symm)

/-- **The no-silent-failure counts.** From the checked table of the first step: the number of
failed sets of each size `k` in which every failed node keeps a surviving neighbour is entry `k`
of `c`. -/
theorem silent_counts (S0 : List (ℕ × List ℕ)) (hS : StepsAdj (adjN G) n ∅ S0)
    (hcov : ∀ i < n, i ∈ nodesF S0) {mk K0 V0 wk wv : ℕ}
    (hT : Tab (gvS S0) (decS n mk) K0 V0 wk wv 1)
    (hK : decS n mk (rd K0 wk 0) = (0, 0)) (c : List ℕ) (hV : rd V0 wv 0 = gen c)
    (hlen : c.length = n + 1) (hc : ∀ x ∈ c, x < BB) (hn : 2 ^ n < BB) (k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ ¬ NodeSilent G S).card =
      c.getD k 0 := by
  have h0 := hT 0 Nat.one_pos
  rw [hK, hV] at h0
  have hsum := gen_cntS_eq_sum (adjN_symm G) n S0 ∅ ∅ 0 0 0 (wInv_init _ n) hS
  rw [nodesF_eq hS hcov] at hsum
  simp only [Finset.empty_union] at hsum
  have hc' := counts_of_gen n hn (GoodS (adjN G) (Finset.range n)) c hlen hc
    (hsum.symm.trans h0) k
  rw [← hc']
  convert card_filter_failSet k (fun S => ¬ NodeSilent G S) (GoodS (adjN G) (Finset.range n))
    (fun T _ => (goodS_iff_not_nodeSilent G T).symm)

end Counts

/-! ## The polynomials -/

section Poly

theorem failPoly_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) :
    failPoly F = ∑ k ∈ Finset.range (Fintype.card V + 1),
      ((F.filter fun S => S.card = k).card : ℤ) •
        ((1 - (Polynomial.X : Polynomial ℤ)) ^ (Fintype.card V - k) * Polynomial.X ^ k) := by
  unfold failPoly
  have hmap : ∀ S ∈ F, S.card ∈ Finset.range (Fintype.card V + 1) := fun S _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (1 - (Polynomial.X : Polynomial ℤ)) ^
      (Fintype.card V - k) * Polynomial.X ^ k) (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
    Finset.sum_const]
  exact (natCast_zsmul _ _).symm

theorem card_card_eq {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card = k).card = n.choose k := by
  have : (Finset.univ.filter fun S : Finset (Fin n) => S.card = k) =
      Finset.powersetCard k Finset.univ := by
    ext S; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_event_eq {n : ℕ} (k : ℕ) (E : Finset (Fin n) → Prop) :
    (((Finset.univ.filter fun S : Finset (Fin n) => E S).filter fun S => S.card = k).card : ℤ) =
      (n.choose k : ℤ) -
        ((Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ ¬ E S).card : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun S : Finset (Fin n) => S.card = k) E
  rw [card_card_eq, Finset.filter_filter, Finset.filter_filter] at h
  have e1 : ((Finset.univ.filter fun S : Finset (Fin n) => E S).filter fun S => S.card = k) =
      Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ E S := by
    rw [Finset.filter_filter]; congr 1; ext S; exact and_comm
  rw [e1]
  omega

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- **The probability that the survivors split, as an explicit polynomial**, from the counts
`c` of failed sets that leave the survivors joined. -/
theorem nodeSplitPoly_eq (c : List ℕ)
    (hc : ∀ k, (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ ¬ NodeSplit G S).card =
      c.getD k 0) :
    nodeSplitPoly G = ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) - (c.getD k 0 : ℤ)) •
      ((1 - (Polynomial.X : Polynomial ℤ)) ^ (n - k) * Polynomial.X ^ k) := by
  unfold nodeSplitPoly
  rw [failPoly_eq_sum, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [card_event_eq k (fun S => NodeSplit G S), hc k]

/-- **The probability of a silent failure, as an explicit polynomial**, from the counts `c` of
failed sets in which every failed node keeps a surviving neighbour. -/
theorem nodeSilentPoly_eq (c : List ℕ)
    (hc : ∀ k, (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ ¬ NodeSilent G S).card =
      c.getD k 0) :
    nodeSilentPoly G = ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) - (c.getD k 0 : ℤ)) •
      ((1 - (Polynomial.X : Polynomial ℤ)) ^ (n - k) * Polynomial.X ^ k) := by
  unfold nodeSilentPoly
  rw [failPoly_eq_sum, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [card_event_eq k (fun S => NodeSilent G S), hc k]

end Poly

/-! ## Checking the step lists against the graph -/

section Check

theorem memB_iff {x : ℕ} : ∀ {L : List ℕ}, memB x L = true ↔ x ∈ L
  | [] => by simp [memB]
  | y :: L => by
    simp only [memB, Bool.or_eq_true, beq_true, List.mem_cons]
    rw [memB_iff]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
      fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩

/-- `(a, b)` is in the list. -/
def memP (a b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: L => (Nat.beq p.1 a && Nat.beq p.2 b) || memP a b L

theorem memP_iff (a b : ℕ) : ∀ L : List (ℕ × ℕ), memP a b L = true ↔ (a, b) ∈ L
  | [] => by simp [memP]
  | p :: L => by
    simp only [memP, Bool.or_eq_true, Bool.and_eq_true, beq_true, List.mem_cons]
    rw [memP_iff a b L]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · left; rw [← h1, ← h2]
      · exact Or.inr h
    · rintro (h | h)
      · left; rw [← h]; exact ⟨rfl, rfl⟩
      · exact Or.inr h

/-- Adjacency from the link list. -/
def adjB (mem : List (ℕ × ℕ)) (a b : ℕ) : Bool := memP a b mem || memP b a mem

/-- The step list check: each node is new and below `n`, with exactly its earlier neighbours. -/
def stepsAdjB (n : ℕ) (mem : List (ℕ × ℕ)) : List ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | P, p :: s => Nat.blt p.1 n && !memB p.1 P && p.2.all (fun w => Nat.blt w n) &&
      allBelow (fun w => memB w p.2 == (memB w P && adjB mem p.1 w)) n && stepsAdjB n mem (p.1 :: P) s

/-- Every node below `n` is in the step list. -/
def covB (n : ℕ) (s : List (ℕ × List ℕ)) : Bool := allBelow (fun i => memB i (s.map Prod.fst)) n

theorem mem_nodesF {i : ℕ} : ∀ {s : List (ℕ × List ℕ)}, i ∈ s.map Prod.fst → i ∈ nodesF s
  | [], h => absurd h (List.not_mem_nil)
  | p :: s, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_nodesF h')

theorem covB_sound {n : ℕ} {s : List (ℕ × List ℕ)} (h : covB n s = true) : ∀ i < n, i ∈ nodesF s :=
  fun i hi => mem_nodesF (memB_iff.mp ((allBelow_iff _ n).mp h i hi))

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem stepsAdj_of (mem : List (ℕ × ℕ))
    (hadj : ∀ u w : Fin n, G.Adj u w ↔ ((u.val, w.val) ∈ mem ∨ (w.val, u.val) ∈ mem)) :
    ∀ (s : List (ℕ × List ℕ)) (P : List ℕ), stepsAdjB n mem P s = true →
      StepsAdj (adjN G) n P.toFinset s
  | [], _, _ => trivial
  | (v, E) :: s, P, h => by
    simp only [stepsAdjB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hv, hvP⟩, hE⟩, hall⟩, hs⟩ := h
    have hvn : v < n := lt_of_blt hv
    refine ⟨hvn, ?_, ?_, ?_⟩
    · intro hm
      have := memB_iff.mpr (List.mem_toFinset.mp hm)
      rw [this] at hvP; exact absurd hvP (by decide)
    · intro w
      show w ∈ E ↔ w ∈ P.toFinset ∧ adjN G v w
      rw [List.mem_toFinset]
      by_cases hwn : w < n
      · have hw := (allBelow_iff _ n).mp hall w hwn
        rw [beq_iff_eq] at hw
        have hadjB : adjN G v w ↔ adjB mem v w = true := by
          unfold adjN adjB
          rw [Bool.or_eq_true, memP_iff, memP_iff]
          constructor
          · rintro ⟨_, _, h⟩; exact (hadj _ _).mp h
          · intro h; exact ⟨hvn, hwn, (hadj ⟨v, hvn⟩ ⟨w, hwn⟩).mpr h⟩
        rw [hadjB, ← memB_iff, ← memB_iff, hw, Bool.and_eq_true]
      · constructor
        · intro hwE; exact absurd (lt_of_blt (hE w hwE)) hwn
        · rintro ⟨_, _, hw', _⟩; exact absurd hw' hwn
    · have := stepsAdj_of mem hadj s (v :: P) hs
      rwa [List.toFinset_cons] at this

/-- `c + d` is the row of binomial coefficients: `d` counts the sets with the event. -/
def chooseB (n : ℕ) (c d : List ℕ) : Bool :=
  allBelow (fun k => Nat.beq (c.getD k 0 + d.getD k 0) (n.descFactorial k / k.factorial)) (n + 1)

theorem choose_sub_of {n : ℕ} {c d : List ℕ} (h : chooseB n c d = true) (k : ℕ) (hk : k < n + 1) :
    (n.choose k : ℤ) - (c.getD k 0 : ℤ) = (d.getD k 0 : ℤ) := by
  have h1 := (allBelow_iff _ _).mp h k hk
  rw [beq_true, ← Nat.choose_eq_descFactorial_div_factorial] at h1
  omega

end Check

/-! ## The polynomials with explicit counts -/

section Explicit

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem nodeSplitPoly_eq_of (c d : List ℕ) (hcd : chooseB n c d = true)
    (hc : ∀ k, (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ ¬ NodeSplit G S).card =
      c.getD k 0) :
    nodeSplitPoly G = ∑ k ∈ Finset.range (n + 1), (d.getD k 0 : ℤ) •
      ((1 - (Polynomial.X : Polynomial ℤ)) ^ (n - k) * Polynomial.X ^ k) := by
  rw [nodeSplitPoly_eq G c hc]
  exact Finset.sum_congr rfl fun k hk => by
    rw [choose_sub_of hcd k (Finset.mem_range.mp hk)]

theorem nodeSilentPoly_eq_of (c d : List ℕ) (hcd : chooseB n c d = true)
    (hc : ∀ k, (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ ¬ NodeSilent G S).card =
      c.getD k 0) :
    nodeSilentPoly G = ∑ k ∈ Finset.range (n + 1), (d.getD k 0 : ℤ) •
      ((1 - (Polynomial.X : Polynomial ℤ)) ^ (n - k) * Polynomial.X ^ k) := by
  rw [nodeSilentPoly_eq G c hc]
  exact Finset.sum_congr rfl fun k hk => by
    rw [choose_sub_of hcd k (Finset.mem_range.mp hk)]

end Explicit

end NodeCount
end RelCount
