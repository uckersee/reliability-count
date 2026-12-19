# reliability-count

Kernel-checked all-terminal reliability polynomials in Lean 4.

The *all-terminal reliability polynomial* of a graph gives the probability that the graph stays
connected when every edge fails independently with probability `q`:

    R(q) = sum over k of  c_k * (1 - q)^k * q^(m - k)

where `m` is the number of edges and `c_k` is the number of sets of exactly `k` edges that connect
all vertices. This repository proves the numbers `c_k` for two graphs, and provides the general
machinery to do the same for others:

| Graph | Vertices / edges | Result | Method |
|---|---|---|---|
| Petersen graph | 10 / 15 | `c_9 … c_15 = 2000, 2172, 1230, 445, 105, 15, 1` | the kernel enumerates all 2^15 edge sets; and again by checked tables |
| Icosidodecahedral graph | 30 / 60 | all 61 counts, 208,971,104,256,000 spanning trees | checked tables (2^60 edge sets are not enumerated) |

The same two graphs are also treated under **node failures** (links reliable, every node fails
independently with probability `p`): vertex connectivity, and every coefficient of two
probabilities, that the surviving nodes split and that a failed node has no surviving neighbour
(see below).

Everything is checked by the Lean kernel (`decide +kernel`). `native_decide` is not used, and no
theorem depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

A short note describing the method is in [`paper/`](paper/).

## What is proved

In the source, vertices are called *nodes* and edges *links*.

- `RelCount.relPoly`: the reliability polynomial, defined as the sum over connecting edge sets.
- `RelCount.connected_count`, `RelCount.relPoly_eq_count` (`ReliabilityCount/Basic.lean`): a
  counter `cntL` that the kernel can run returns the list `c_0, c_1, …`, and `relPoly` is the
  matching sum.
- `RelCount.tab_final`, `tab_link`, `tab_ret`, `counts_of_tab` (`ReliabilityCount/Frontier.lean`):
  tables of a frontier computation that pass a row-by-row check give the same counts.
- `RelCount.petersen10_connected_count`, `petersen10_relPoly`, `petersen10_frontier_count`.
- `RelCount.icosidodecahedron_connected_count`, `icosidodecahedron_spanning_tree_count`,
  `icosidodecahedron_relPoly_sum`.

The icosidodecahedral graph is given by an explicit list of 60 edges
(`ReliabilityCount/Icosidodecahedron/Graph.lean`). That this list is the line graph of the
dodecahedral graph is checked by `scripts/check_graphs.py`, **not proved in Lean**. It is the graph of
nodes and members of the Ikosi-One frame ([ikosi.dev](https://ikosi.dev)), which motivated this work.

## Node failures

Nodes fail independently with probability `p`; links do not fail. For a set `S` of failed nodes:

- `NodeSplit G S`: the surviving nodes are not all joined to each other (no survivor or one
  survivor counts as joined);
- `NodeSilent G S`: some failed node has all its neighbours in `S` (no surviving neighbour is left
  to notice it).

`nodeSplitPoly G` and `nodeSilentPoly G` (`ReliabilityCount/Node/Failure.lean`) are the
probabilities `sum over k of e_k * p^k * (1 - p)^(n - k)`, with `e_k` the number of failed sets of
size `k` with the event.

| Graph | Vertex connectivity | Survivors split, `e_k` | Silent failure, `e_k` |
|---|---|---|---|
| Petersen | 3 | 0, 0, 0, 10, 65, 120, 140, 90, 30, 0, 0 | 0, 0, 0, 0, 10, 60, 135, 110, 45, 10, 1 |
| Icosidodecahedral | 4 | 0, 0, 0, 0, 30, 822, 10920, … (all 31 in `Icosidodecahedron/NodeCount.lean`) | 0, 0, 0, 0, 0, 30, 750, … |

Theorems (prefix `petersen10_` or `icosidodecahedron_`): `isKConnected`, `not_isKConnected`,
`vertexConnectivity`, `nodeSplit_iff` (with `d` failed nodes, `d` the degree, the survivors split
exactly when the failed nodes are the neighbourhood of a node), `nodeSplitPoly_coeff`,
`nodeSilentPoly_coeff` (leading terms `n p^d` and `n p^(d+1)`), `split_counts`, `silent_counts`,
`nodeSplitPoly`, `nodeSilentPoly` (every coefficient).

Method: `Node/CutCheck.lean` (core Lean, no Mathlib) is a bit-mask test that the kernel runs on
**every** set of at most `d` nodes (176 sets for Petersen, 31,931 for the icosidodecahedral
graph); `Node/Count.lean` holds two counters over the nodes (a union-find for "joined", a mask of
unserved failed nodes for "silent") and the row-by-row check of their tables;
`Node/CountSpec.lean` proves what the counters count. The definitions `IsKConnected` and
`vertexConnectivity` (`Node/Conn.lean`) are taken from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean`, Copyright 2025 The
Formal Conjectures Authors, Apache-2.0), unchanged apart from the namespace.

## Build

Needs [elan](https://github.com/leanprover/elan). Lean 4.36.0 and Mathlib `v4.36.0` are pinned.

    lake exe cache get      # prebuilt Mathlib
    lake build              # about two hours on a 2020 laptop
    lake env lean Audit.lean    # axiom report

Most of the build time is kernel computation: the enumeration for the Petersen graph
(`Petersen/Count.lean`), the twelve table files of the icosidodecahedral graph, and its three
node-count table files (`NodeSplitTabA`, `NodeSplitTabB`, `NodeSilentTab`; the two split files
need about 5 GB of memory each). Building the large table files one at a time, as the CI workflow
does, keeps the memory use down.

## Scripts (not trusted by the proofs)

Plain Python 3; `check_graphs.py` needs `networkx`.

- `scripts/gen_frontier.py .` regenerates `Petersen/Frontier.lean`,
  `Icosidodecahedron/Frontier1 … 12.lean` and `Icosidodecahedron/Count.lean`.
- `scripts/independent_count.py` recounts everything by a different program and compares the
  spanning-tree counts with the matrix-tree theorem.
- `scripts/sim_count.py` is the counter `cntL` in Python.
- `scripts/check_graphs.py` identifies the two graphs.
- `scripts/eval_poly.py 1/100 1/10` evaluates the disconnection probability `1 - R(q)` exactly.
- `scripts/node/regenerate.sh` regenerates all node-failure files (with `gen_nodecut.py`,
  `gen_nodecount.py`, `gen_nodecount_graph.py`) and compares them with the committed ones.
- `scripts/node/node_count_check.py` recounts the node-failure lists by a separate program (and
  by brute force for Petersen).

## PaperLib bridge

[`paperlib-bridge/`](paperlib-bridge/) is a separate small Lake package. It proves that
`SimpleGraph.reliabilityPoly` of PaperLib
([google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), Apache-2.0,
pinned at commit `91adefe`) equals `relPoly`, and that `petersen10` is PaperLib's
`SimpleGraph.petersenGraph`. The main package does not depend on PaperLib.
Build it with `lake build` inside that folder; Lake then fetches PaperLib and its dependencies.
It was checked here against a local, already built clone of PaperLib at that commit.

## Limits

The table checker packs vertex labels into 5 bits and counts into 64 bits: at most 32 vertices and
63 edges. Simple graphs, the all-terminal polynomial, and the two node-failure events only. The
node-count tables grow quickly with the graph: for 4-regular graphs on 60 nodes they would have
millions of rows.

## Licence and credits

Apache-2.0, see `LICENSE`. Built on [Mathlib](https://github.com/leanprover-community/mathlib4).
`ReliabilityCount/Node/Conn.lean` contains two definitions and three lemmas from
google-deepmind/formal-conjectures (Apache-2.0), as noted in that file.
The Lean development, the scripts and the note were written with the help of Claude (Anthropic),
an AI model, under the direction of the author; the theorems are checked by the Lean kernel.
