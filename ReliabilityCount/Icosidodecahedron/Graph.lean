/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The icosidodecahedral graph on `Fin 30`, by its list of 60 links

The graph of vertices and edges of the icosidodecahedron: 30 nodes, 60 links, 4-regular; it is
the line graph of the dodecahedral graph. This file only fixes the list of links. That the list
is a copy of the icosidodecahedral graph is checked outside Lean (`scripts/check_graphs.py`), not
proved here: every theorem of this library about `icosidodecahedron` is a statement about the
graph given by `icoEdges`.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Basic

open SimpleGraph

namespace RelCount

/-- The 60 links, as pairs of node numbers. -/
def icoEdges : List (ℕ × ℕ) := [
  (0, 1), (0, 3), (0, 5), (0, 8), (1, 2), (1, 5),
  (1, 11), (2, 4), (2, 11), (2, 21), (3, 4), (3, 8),
  (3, 23), (4, 21), (4, 23), (5, 7), (5, 10), (6, 7),
  (6, 8), (6, 12), (6, 13), (7, 10), (7, 12), (8, 13),
  (9, 10), (9, 11), (9, 16), (9, 17), (10, 16), (11, 17),
  (12, 14), (12, 20), (13, 15), (13, 24), (14, 15), (14, 20),
  (14, 28), (15, 24), (15, 28), (16, 18), (16, 20), (17, 19),
  (17, 22), (18, 19), (18, 20), (18, 27), (19, 22), (19, 27),
  (21, 22), (21, 25), (22, 25), (23, 24), (23, 26), (24, 26),
  (25, 26), (25, 29), (26, 29), (27, 28), (27, 29), (28, 29)]

/-- The graph on nodes `0 … 29`, adjacent iff joined by a link of `icoEdges`. -/
def icosidodecahedron : SimpleGraph (Fin 30) where
  Adj i j := (i.val, j.val) ∈ icoEdges ∨ (j.val, i.val) ∈ icoEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel icosidodecahedron.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val, j.val) ∈ icoEdges ∨ (j.val, i.val) ∈ icoEdges))

end RelCount
