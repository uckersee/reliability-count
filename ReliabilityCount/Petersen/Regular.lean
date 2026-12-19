/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The Petersen graph `petersen10` is 3-regular, checked by the kernel node by node.
Used by the node-failure files (`NodeConn.lean`, `NodeCount.lean` in this folder).
-/
import ReliabilityCount.Petersen.Graph

open SimpleGraph

namespace RelCount

/-- Every node of `petersen10` has exactly 3 neighbours. -/
theorem petersen10_regular : petersen10.IsRegularOfDegree 3 := by
  have h : ∀ v : Fin 10, (petersen10.neighborFinset v).card = 3 := by decide +kernel
  intro v
  rw [← card_neighborFinset_eq_degree]
  exact h v

end RelCount
