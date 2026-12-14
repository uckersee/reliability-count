"""Outside-Lean identification of the two graphs (needs networkx):
`petEdges` is the Petersen graph, and `icoEdges` is the icosidodecahedral graph, i.e. the line
graph of the dodecahedral graph. Usage: python3 scripts/check_graphs.py"""
import networkx as nx
from independent_count import pairs, read

pe = pairs(read('ReliabilityCount/Petersen/Graph.lean', 'def petEdges', 'def petersen10 '))
ie = pairs(read('ReliabilityCount/Icosidodecahedron/Graph.lean', 'def icoEdges', 'def icosidodecahedron '))
P, G = nx.Graph(pe), nx.Graph(ie)
assert nx.is_isomorphic(P, nx.petersen_graph())
assert G.number_of_nodes() == 30 and G.number_of_edges() == 60 and all(d == 4 for _, d in G.degree())
assert nx.is_isomorphic(G, nx.line_graph(nx.dodecahedral_graph()))
print('petEdges: Petersen graph. icoEdges: line graph of the dodecahedral graph (icosidodecahedral graph).')
