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

## Build

Needs [elan](https://github.com/leanprover/elan). Lean 4.36.0 and Mathlib `v4.36.0` are pinned.

    lake exe cache get      # prebuilt Mathlib
    lake build              # about 70 minutes on a 2020 laptop
    lake env lean Audit.lean    # axiom report

Most of the build time is kernel computation: the enumeration for the Petersen graph
(`Petersen/Count.lean`) and the twelve table files of the icosidodecahedral graph.

## Scripts (not trusted by the proofs)

Plain Python 3; `check_graphs.py` needs `networkx`.

- `scripts/gen_frontier.py .` regenerates `Petersen/Frontier.lean`,
  `Icosidodecahedron/Frontier1 … 12.lean` and `Icosidodecahedron/Count.lean`.
- `scripts/independent_count.py` recounts everything by a different program and compares the
  spanning-tree counts with the matrix-tree theorem.
- `scripts/sim_count.py` is the counter `cntL` in Python.
- `scripts/check_graphs.py` identifies the two graphs.
- `scripts/eval_poly.py 1/100 1/10` evaluates the disconnection probability `1 - R(q)` exactly.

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
63 edges. Simple graphs and the all-terminal polynomial only.

## Licence and credits

Apache-2.0, see `LICENSE`. Built on [Mathlib](https://github.com/leanprover-community/mathlib4).
The Lean development, the scripts and the note were written with the help of Claude (Anthropic),
an AI model, under the direction of the author; the theorems are checked by the Lean kernel.
