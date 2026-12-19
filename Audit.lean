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

-- Node failures: node connectivity, leading terms, every coefficient
#print axioms RelCount.vertexConnectivity_eq_of
#print axioms RelCount.X_pow_dvd_nodeSplitPoly
#print axioms RelCount.coeff_nodeSplitPoly
#print axioms RelCount.X_pow_dvd_nodeSilentPoly
#print axioms RelCount.coeff_nodeSilentPoly
#print axioms RelCount.petersen10_regular
#print axioms RelCount.petersen10_isKConnected
#print axioms RelCount.petersen10_not_isKConnected
#print axioms RelCount.petersen10_vertexConnectivity
#print axioms RelCount.petersen10_not_nodeSplit_of_card_lt
#print axioms RelCount.petersen10_nodeSplit_iff
#print axioms RelCount.petersen10_nodeSplitPoly_dvd
#print axioms RelCount.petersen10_nodeSplitPoly_coeff
#print axioms RelCount.petersen10_nodeSilentPoly_dvd
#print axioms RelCount.petersen10_nodeSilentPoly_coeff
#print axioms RelCount.petersen10_split_counts
#print axioms RelCount.petersen10_silent_counts
#print axioms RelCount.petersen10_nodeSplitPoly
#print axioms RelCount.petersen10_nodeSilentPoly
#print axioms RelCount.icosidodecahedron_regular
#print axioms RelCount.icosidodecahedron_isKConnected
#print axioms RelCount.icosidodecahedron_not_isKConnected
#print axioms RelCount.icosidodecahedron_vertexConnectivity
#print axioms RelCount.icosidodecahedron_not_nodeSplit_of_card_lt
#print axioms RelCount.icosidodecahedron_nodeSplit_iff
#print axioms RelCount.icosidodecahedron_nodeSplitPoly_dvd
#print axioms RelCount.icosidodecahedron_nodeSplitPoly_coeff
#print axioms RelCount.icosidodecahedron_nodeSilentPoly_dvd
#print axioms RelCount.icosidodecahedron_nodeSilentPoly_coeff
#print axioms RelCount.icosidodecahedron_split_counts
#print axioms RelCount.icosidodecahedron_silent_counts
#print axioms RelCount.icosidodecahedron_nodeSplitPoly
#print axioms RelCount.icosidodecahedron_nodeSilentPoly
