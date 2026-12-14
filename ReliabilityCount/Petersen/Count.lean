/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The Petersen graph: all counts of connecting link sets, by running the counter

The counter of `ReliabilityCount/Basic.lean` is run by the Lean kernel over all 2 ^ 15 sets of
working links (`petersen10_count`). Result: the number of link sets with exactly `k` working
links that connect all ten nodes is 2000, 2172, 1230, 445, 105, 15, 1 for `k = 9, …, 15` and 0
for `k < 9` (2000 is the number of spanning trees), and

  R = 2000 p⁹q⁶ + 2172 p¹⁰q⁵ + 1230 p¹¹q⁴ + 445 p¹²q³ + 105 p¹³q² + 15 p¹⁴q + p¹⁵,  p = 1 - q,

with `q = X` the link failure probability.
-/
import ReliabilityCount.Basic
import ReliabilityCount.Petersen.Graph
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open SimpleGraph

namespace RelCount

/-- The 15 links of the Petersen graph (same order as `petEdges`), as pairs of nodes. -/
def petL : List (Fin 10 × Fin 10) := [
  (0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]

/-- Number of link sets of the Petersen graph with exactly `k` working links that connect all
nodes, `k = 0, …, 15`. -/
def petCounts : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2000, 2172, 1230, 445, 105, 15, 1]

theorem petersen10_adj_petL :
    ∀ a b : Fin 10, petersen10.Adj a b ↔ ((a, b) ∈ petL ∨ (b, a) ∈ petL) := by
  decide +kernel

theorem petL_nodup : (petL.map toSym).Nodup := by
  decide +kernel

theorem petL_length : petL.length = 15 := rfl

theorem ten_pos : 0 < 10 := by decide

theorem petersen10_edgeFinset_eq : petersen10.edgeFinset = (petL.map toSym).toFinset :=
  edgeFinset_eq_of_list petersen10 petL petersen10_adj_petL

set_option maxRecDepth 100000 in
/-- **The kernel run**: the counter over all 2 ^ 15 sets of working links. -/
theorem petersen10_count : cntL petL (upFrom 0 10) 0 = petCounts := by
  decide +kernel

/-- **The counts**: the number of sets of exactly `k` links of the Petersen graph that connect
all ten nodes is entry `k` of `petCounts` (for `k = 9`: 2000 spanning trees). -/
theorem petersen10_connected_count [DecidablePred (Conn 10)] (k : ℕ) :
    (∑ S ∈ petersen10.edgeFinset.powerset, if Conn 10 S ∧ S.card = k then (1 : ℕ) else 0)
      = look petCounts k := by
  rw [connected_count ten_pos petersen10 petL petL_nodup petersen10_edgeFinset_eq k,
    petersen10_count]

/-- **The whole polynomial, as a sum over the number `k` of working links.** -/
theorem petersen10_relPoly_sum :
    relPoly petersen10
      = ∑ k ∈ Finset.range 16,
          ((look petCounts k : ℕ) : Polynomial ℤ) *
            ((1 - (Polynomial.X : Polynomial ℤ)) ^ k * (Polynomial.X : Polynomial ℤ) ^ (15 - k)) := by
  have h := relPoly_eq_count ten_pos petersen10 petL petL_nodup
    petersen10_edgeFinset_eq
  rw [petersen10_count, petL_length] at h
  exact h

/-- **The whole polynomial, written out.** With `q = X` the link failure probability and
`p = 1 - q`: `R = 2000 p⁹q⁶ + 2172 p¹⁰q⁵ + 1230 p¹¹q⁴ + 445 p¹²q³ + 105 p¹³q² + 15 p¹⁴q + p¹⁵`. -/
theorem petersen10_relPoly :
    relPoly petersen10
      = 2000 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 9 * Polynomial.X ^ 6
        + 2172 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 10 * Polynomial.X ^ 5
        + 1230 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 11 * Polynomial.X ^ 4
        + 445 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 12 * Polynomial.X ^ 3
        + 105 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 13 * Polynomial.X ^ 2
        + 15 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 14 * Polynomial.X
        + (1 - (Polynomial.X : Polynomial ℤ)) ^ 15 := by
  have e0 : look petCounts 0 = 0 := rfl
  have e1 : look petCounts 1 = 0 := rfl
  have e2 : look petCounts 2 = 0 := rfl
  have e3 : look petCounts 3 = 0 := rfl
  have e4 : look petCounts 4 = 0 := rfl
  have e5 : look petCounts 5 = 0 := rfl
  have e6 : look petCounts 6 = 0 := rfl
  have e7 : look petCounts 7 = 0 := rfl
  have e8 : look petCounts 8 = 0 := rfl
  have e9 : look petCounts 9 = 2000 := rfl
  have e10 : look petCounts 10 = 2172 := rfl
  have e11 : look petCounts 11 = 1230 := rfl
  have e12 : look petCounts 12 = 445 := rfl
  have e13 : look petCounts 13 = 105 := rfl
  have e14 : look petCounts 14 = 15 := rfl
  have e15 : look petCounts 15 = 1 := rfl
  rw [petersen10_relPoly_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7, e8,
    e9, e10, e11, e12, e13, e14, e15]
  ring

end RelCount
