/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The same polynomial as PaperLib's `SimpleGraph.reliabilityPoly`

PaperLib (google-deepmind/formal-papers) defines the all-terminal reliability polynomial through
multigraphs. Its theorem `SimpleGraph.reliabilityPoly_eq_sum` expands it as the sum that is the
definition of `RelCount.relPoly`. Hence the two agree, and the results of this library hold for
PaperLib's polynomial as well. Also: our Petersen graph is PaperLib's `SimpleGraph.petersenGraph`.
-/
import ReliabilityCount
import PaperLib.Combinatorics.Reliability.Basic
import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

open SimpleGraph

namespace RelCount

/-- PaperLib's all-terminal reliability polynomial is `relPoly`. -/
theorem reliabilityPoly_eq_relPoly {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.reliabilityPoly = relPoly G := by
  classical
  rw [G.reliabilityPoly_eq_sum, relPoly_eq_sum]

/-- The Petersen graph, PaperLib's polynomial, written out. -/
theorem petersen10_reliabilityPoly :
    petersen10.reliabilityPoly
      = 2000 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 9 * Polynomial.X ^ 6
        + 2172 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 10 * Polynomial.X ^ 5
        + 1230 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 11 * Polynomial.X ^ 4
        + 445 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 12 * Polynomial.X ^ 3
        + 105 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 13 * Polynomial.X ^ 2
        + 15 * (1 - (Polynomial.X : Polynomial ℤ)) ^ 14 * Polynomial.X
        + (1 - (Polynomial.X : Polynomial ℤ)) ^ 15 :=
  (reliabilityPoly_eq_relPoly petersen10).trans petersen10_relPoly

/-- The icosidodecahedral graph, PaperLib's polynomial, as a sum over the number of working
links. -/
theorem icosidodecahedron_reliabilityPoly_sum :
    icosidodecahedron.reliabilityPoly
      = ∑ k ∈ Finset.range 61,
          ((look icoCounts k : ℕ) : Polynomial ℤ) *
            ((1 - (Polynomial.X : Polynomial ℤ)) ^ k * (Polynomial.X : Polynomial ℤ) ^ (60 - k)) :=
  (reliabilityPoly_eq_relPoly icosidodecahedron).trans icosidodecahedron_relPoly_sum

/-! ## The same graph as PaperLib's Petersen graph -/

/-- Node `k` of our numbering is the library's node `(k mod 5, k ≥ 5)`: `false` marks the outer
ring, `true` the inner pentagram. -/
def petersenEquiv : Fin 10 ≃ Fin 5 × Bool where
  toFun := ![(0, false), (1, false), (2, false), (3, false), (4, false),
    (0, true), (1, true), (2, true), (3, true), (4, true)]
  invFun p := if p.2 then ![5, 6, 7, 8, 9] p.1 else ![0, 1, 2, 3, 4] p.1
  left_inv := fun k => by revert k; decide
  right_inv := fun p => by revert p; decide

/-- Our Petersen graph is PaperLib's `SimpleGraph.petersenGraph`, by an explicit isomorphism. -/
def petersen10Iso : petersen10 ≃g SimpleGraph.petersenGraph where
  toEquiv := petersenEquiv
  map_rel_iff' := by
    intro a b
    revert a b
    decide +kernel

theorem petersen10_iso_paperLib : Nonempty (petersen10 ≃g SimpleGraph.petersenGraph) :=
  ⟨petersen10Iso⟩

end RelCount

#print axioms RelCount.reliabilityPoly_eq_relPoly
#print axioms RelCount.petersen10_reliabilityPoly
#print axioms RelCount.icosidodecahedron_reliabilityPoly_sum
#print axioms RelCount.petersen10_iso_paperLib
