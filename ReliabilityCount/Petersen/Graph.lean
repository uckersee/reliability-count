/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The Petersen graph on `Fin 10`, by its list of 15 links

Outer ring `0 … 4`, spokes `i — i + 5`, inner pentagram `5 … 9`.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Basic

open SimpleGraph

namespace RelCount

/-- The 15 links of the Petersen graph. -/
def petEdges : List (ℕ × ℕ) := [
  (0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]

/-- The Petersen graph on nodes `0 … 9`, adjacent iff joined by a link of `petEdges`. -/
def petersen10 : SimpleGraph (Fin 10) where
  Adj i j := (i.val, j.val) ∈ petEdges ∨ (j.val, i.val) ∈ petEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel petersen10.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val, j.val) ∈ petEdges ∨ (j.val, i.val) ∈ petEdges))

end RelCount
