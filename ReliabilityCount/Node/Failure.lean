/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Node-failure reliability: leading terms.

Nodes fail independently with probability `p`; links do not fail. Two events are counted:

  * **survivors split** (`NodeSplit`, from `ReliabilityCount/Node/Conn.lean`): the surviving nodes fall
    into more than one piece;
  * **silent failure** (`NodeSilent`): some failed node has no surviving neighbour, so nobody is
    left to notice it.

`nodeSplitPoly G` and `nodeSilentPoly G` are the two probabilities as polynomials in `p`: the sum
over the failed sets `S` with the event of `(1 - p) ^ (n - |S|) * p ^ |S|`. (The link version is
`relPoly` in `ReliabilityCount/Basic.lean`.)

Leading terms, for a `d`-regular graph on `n` nodes:
  * `X_pow_dvd_nodeSplitPoly`, `coeff_nodeSplitPoly`: if fewer than `d` failed nodes never split
    the survivors, and exactly `d` failed nodes split them only when they are the neighbourhood
    of a node, then `nodeSplitPoly = n p ^ d + (higher powers)`.
  * `X_pow_dvd_nodeSilentPoly`, `coeff_nodeSilentPoly`: always (given that no two nodes have the
    same closed neighbourhood) `nodeSilentPoly = n p ^ (d + 1) + (higher powers)`.
-/
import ReliabilityCount.Node.Conn
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

open SimpleGraph

set_option linter.unusedSectionVars false

namespace RelCount

/-! ## Counting failed sets by size -/

section Count

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The probability of an event on failed node sets, as a polynomial in the failure probability:
the sum over the failed sets `S` in `F` of `(1 - X) ^ (n - |S|) * X ^ |S|`. -/
noncomputable def failPoly (F : Finset (Finset V)) : Polynomial ℤ :=
  ∑ S ∈ F, (1 - (Polynomial.X : Polynomial ℤ)) ^ (Fintype.card V - S.card) *
    (Polynomial.X : Polynomial ℤ) ^ S.card

/-- If every set in `F` has at least `d` nodes, `X ^ d` divides the polynomial. -/
theorem X_pow_dvd_failPoly (F : Finset (Finset V)) (d : ℕ) (hF : ∀ S ∈ F, d ≤ S.card) :
    (Polynomial.X : Polynomial ℤ) ^ d ∣ failPoly F := by
  unfold failPoly
  refine Finset.dvd_sum fun S hS => ?_
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (hF S hS)) _

/-- If every set in `F` has at least `d` nodes, the coefficient of `X ^ d` is the number of sets
in `F` with exactly `d` nodes. -/
theorem coeff_failPoly (F : Finset (Finset V)) (d : ℕ) (hF : ∀ S ∈ F, d ≤ S.card) :
    (failPoly F).coeff d = ((F.filter fun S => S.card = d).card : ℤ) := by
  unfold failPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ S ∈ F, ((1 - (Polynomial.X : Polynomial ℤ)) ^ (Fintype.card V - S.card) *
      (Polynomial.X : Polynomial ℤ) ^ S.card).coeff d = if S.card = d then (1 : ℤ) else 0 := by
    intro S hS
    rw [Polynomial.coeff_mul_X_pow']
    have hge := hF S hS
    by_cases h : S.card = d
    · subst h
      simp [Polynomial.coeff_zero_eq_eval_zero]
    · have h4 : ¬ S.card ≤ d := by omega
      simp [h, h4]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

end Count

/-! ## Survivors split -/

section Split

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- The probability that the surviving nodes fall into more than one piece, as a polynomial in
the node failure probability. -/
noncomputable def nodeSplitPoly : Polynomial ℤ :=
  open scoped Classical in
  failPoly ((Finset.univ : Finset (Finset V)).filter fun S => NodeSplit G S)

/-- With exactly `d` failed nodes the survivors are split exactly when the failed nodes are the
neighbourhood of a node. -/
theorem nodeSplit_iff_of_card_eq (hreg : G.IsRegularOfDegree d)
    (hcard : d + 1 < Fintype.card V)
    (hex : ∀ S : Finset V, S.card = d →
      (G.induce ((S : Set V)ᶜ)).Connected ∨ ∃ v, S = G.neighborFinset v)
    (S : Finset V) (hS : S.card = d) : NodeSplit G S ↔ ∃ v, S = G.neighborFinset v := by
  constructor
  · intro h
    rcases hex S hS with hc | hv
    · exact absurd hc (not_connected_of_nodeSplit h)
    · exact hv
  · rintro ⟨v, rfl⟩
    obtain ⟨u, huv, hna⟩ := exists_non_neighbour G hreg hcard v
    exact nodeSplit_neighborFinset G v u huv hna

/-- **No term below `X ^ d`.** -/
theorem X_pow_dvd_nodeSplitPoly
    (hlow : ∀ S : Finset V, S.card < d → (G.induce ((S : Set V)ᶜ)).Connected) :
    (Polynomial.X : Polynomial ℤ) ^ d ∣ nodeSplitPoly G := by
  classical
  unfold nodeSplitPoly
  refine X_pow_dvd_failPoly _ d fun S hS => ?_
  by_contra hlt
  exact (Finset.mem_filter.mp hS).2 (hlow S (not_le.mp hlt)).preconnected

/-- **The leading coefficient** is the number of nodes. -/
theorem coeff_nodeSplitPoly (hreg : G.IsRegularOfDegree d) (hcard : d + 1 < Fintype.card V)
    (hlow : ∀ S : Finset V, S.card < d → (G.induce ((S : Set V)ᶜ)).Connected)
    (hex : ∀ S : Finset V, S.card = d →
      (G.induce ((S : Set V)ᶜ)).Connected ∨ ∃ v, S = G.neighborFinset v)
    (hinj : Function.Injective fun v : V => G.neighborFinset v) :
    (nodeSplitPoly G).coeff d = (Fintype.card V : ℤ) := by
  classical
  unfold nodeSplitPoly
  rw [coeff_failPoly _ d (fun S hS => by
    by_contra hlt
    exact (Finset.mem_filter.mp hS).2 (hlow S (not_le.mp hlt)).preconnected)]
  have himg : (((Finset.univ : Finset (Finset V)).filter fun S => NodeSplit G S).filter
      fun S => S.card = d) = Finset.univ.image fun v : V => G.neighborFinset v := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨v, hv⟩ := (nodeSplit_iff_of_card_eq G hreg hcard hex S hc).mp hs
      exact ⟨v, hv.symm⟩
    · rintro ⟨v, rfl⟩
      have hc : (G.neighborFinset v).card = d := by
        rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]
      exact ⟨(nodeSplit_iff_of_card_eq G hreg hcard hex _ hc).mpr ⟨v, rfl⟩, hc⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]

end Split

/-! ## Silent failure -/

section Silent

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- Some failed node has no surviving neighbour. -/
def NodeSilent (S : Finset V) : Prop := ∃ v ∈ S, ∀ w, G.Adj v w → w ∈ S

/-- The probability that some failed node has no surviving neighbour, as a polynomial in the
node failure probability. -/
noncomputable def nodeSilentPoly : Polynomial ℤ :=
  open scoped Classical in
  failPoly ((Finset.univ : Finset (Finset V)).filter fun S => NodeSilent G S)

theorem card_closedNeighborFinset (hreg : G.IsRegularOfDegree d) (v : V) :
    (insert v (G.neighborFinset v)).card = d + 1 := by
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree, hreg.degree_eq]

theorem closedNeighborFinset_subset_of_silent {S : Finset V} {v : V} (hv : v ∈ S)
    (hall : ∀ w, G.Adj v w → w ∈ S) : insert v (G.neighborFinset v) ⊆ S := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | h
  · exact hv
  · exact hall w ((G.mem_neighborFinset _ _).mp h)

/-- A silent failure needs at least `d + 1` failed nodes. -/
theorem card_of_nodeSilent (hreg : G.IsRegularOfDegree d) {S : Finset V} (h : NodeSilent G S) :
    d + 1 ≤ S.card := by
  obtain ⟨v, hv, hall⟩ := h
  rw [← card_closedNeighborFinset G hreg v]
  exact Finset.card_le_card (closedNeighborFinset_subset_of_silent G hv hall)

/-- With exactly `d + 1` failed nodes the failure is silent exactly when the failed nodes are a
node together with all its neighbours. -/
theorem nodeSilent_iff_of_card_eq (hreg : G.IsRegularOfDegree d) (S : Finset V)
    (hS : S.card = d + 1) : NodeSilent G S ↔ ∃ v, S = insert v (G.neighborFinset v) := by
  constructor
  · rintro ⟨v, hv, hall⟩
    refine ⟨v, (Finset.eq_of_subset_of_card_le
      (closedNeighborFinset_subset_of_silent G hv hall) ?_).symm⟩
    rw [card_closedNeighborFinset G hreg v, hS]
  · rintro ⟨v, rfl⟩
    exact ⟨v, Finset.mem_insert_self _ _, fun w hw =>
      Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hw)⟩

/-- **No term below `X ^ (d + 1)`.** -/
theorem X_pow_dvd_nodeSilentPoly (hreg : G.IsRegularOfDegree d) :
    (Polynomial.X : Polynomial ℤ) ^ (d + 1) ∣ nodeSilentPoly G := by
  classical
  unfold nodeSilentPoly
  exact X_pow_dvd_failPoly _ (d + 1) fun S hS =>
    card_of_nodeSilent G hreg (Finset.mem_filter.mp hS).2

/-- **The leading coefficient** is the number of nodes. -/
theorem coeff_nodeSilentPoly (hreg : G.IsRegularOfDegree d)
    (hinj : Function.Injective fun v : V => insert v (G.neighborFinset v)) :
    (nodeSilentPoly G).coeff (d + 1) = (Fintype.card V : ℤ) := by
  classical
  unfold nodeSilentPoly
  rw [coeff_failPoly _ (d + 1) (fun S hS =>
    card_of_nodeSilent G hreg (Finset.mem_filter.mp hS).2)]
  have himg : (((Finset.univ : Finset (Finset V)).filter fun S => NodeSilent G S).filter
      fun S => S.card = d + 1) = Finset.univ.image fun v : V => insert v (G.neighborFinset v) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨v, hv⟩ := (nodeSilent_iff_of_card_eq G hreg S hc).mp hs
      exact ⟨v, hv.symm⟩
    · rintro ⟨v, rfl⟩
      have hc := card_closedNeighborFinset G hreg v
      exact ⟨(nodeSilent_iff_of_card_eq G hreg _ hc).mpr ⟨v, rfl⟩, hc⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]

end Silent

end RelCount
