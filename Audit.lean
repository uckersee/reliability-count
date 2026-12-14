/-
Axiom report: `lake env lean Audit.lean`.
No line should name an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
import ReliabilityCount

#print axioms RelCount.cntL_spec
#print axioms RelCount.connected_count
#print axioms RelCount.relPoly_eq_sum
#print axioms RelCount.relPoly_eq_count
#print axioms RelCount.cntL_congr
#print axioms RelCount.cntL_retire
#print axioms RelCount.cntL_zero
#print axioms RelCount.tab_final
#print axioms RelCount.tab_link
#print axioms RelCount.tab_ret
#print axioms RelCount.counts_of_tab
#print axioms RelCount.petersen10_count
#print axioms RelCount.petersen10_connected_count
#print axioms RelCount.petersen10_relPoly_sum
#print axioms RelCount.petersen10_relPoly
#print axioms RelCount.petersen10_frontier_count
#print axioms RelCount.icosidodecahedron_count
#print axioms RelCount.icosidodecahedron_connected_count
#print axioms RelCount.icosidodecahedron_spanning_tree_count
#print axioms RelCount.icosidodecahedron_relPoly_sum
