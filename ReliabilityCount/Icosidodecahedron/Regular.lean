/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The icosidodecahedral graph `icosidodecahedron` is 4-regular, checked by the kernel node by node.
Used by the node-failure files (`NodeConn.lean`, `NodeCount.lean` in this folder).
-/
import ReliabilityCount.Icosidodecahedron.Graph

open SimpleGraph

namespace RelCount

/-- Every node of `icosidodecahedron` has exactly 4 neighbours. -/
theorem icosidodecahedron_regular : icosidodecahedron.IsRegularOfDegree 4 := by
  have h : ∀ v : Fin 30, (icosidodecahedron.neighborFinset v).card = 4 := by decide +kernel
  intro v
  rw [← card_neighborFinset_eq_degree]
  exact h v

end RelCount
