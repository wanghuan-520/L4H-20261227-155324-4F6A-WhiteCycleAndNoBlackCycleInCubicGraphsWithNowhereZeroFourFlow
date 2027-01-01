# Switching two exterior paths on a specified ten-cycle

**Partial result for the Black and White Cycle Conjecture.** Let G be a finite cubic multigraph admitting a nowhere-zero four-flow and C any specified simple cycle of length ten in G. Then there exists an edge e of C such that G minus e has a nowhere-zero four-flow. This treats arbitrary exteriors, including chords and parallel edges. The conclusion does not give an all-white cycle and leaves longer all-black cycles to consider.

[Arthur Hoffmann-Ostenhof’s question](https://www.openproblemgarden.org/op/black_and_white_cycle_conjecture) · [Lean4Human target](https://github.com/lean4human/L4H-20261227-155324-4F6A-WhiteCycleAndNoBlackCycleInCubicGraphsWithNowhereZeroFourFlow/blob/8a0227070b4f2af21dcb241b236fcdaebddfb55d/lean/targets/proposition/Target.lean) · [Discussion and single-path control by chronoai-kai](https://github.com/lean4human/L4H-20261227-155324-4F6A-WhiteCycleAndNoBlackCycleInCubicGraphsWithNowhereZeroFourFlow/issues/2)

## Why the paths can be used in pairs

Use the normalization and singleton test of [Elias Badalov, *Removable edges on specified short cycles of cubic graphs*, version 1, sections 1–2](https://ndownloader.figshare.com/files/72173605). His paper covers lengths three through nine. The difference here is the order of the quantifiers: the current exterior supplies **one matching for all the simultaneous switches of a fixed color pair**. We can even restrict to at most two paths per round. The first control below tests a single path and gets stuck with 963 extendible possibilities, reproducing the obstacle described by chronoai-kai in issue 2.

By Tutte's group-flow theorem, use the Klein group, with addition written as bitwise XOR. Its three nonzero elements are the colors 1, 2 and 3. This equivalence applies also after deletion. A loop would cancel at its own vertex and leave exactly one other incident edge forced to zero, so the host has no loops. Keep ten distinct vertices in cyclic order and remove just the ten chosen cycle edges. Every terminal now has one port. An exterior chord is a single edge with two ports. All other vertices remain cubic.

Call a nonzero exterior edge labeling valid if the three colors at every interior vertex are distinct. There is no condition on lifting it to the intact cycle. Its port colors s sum to zero by summing incidences. Write p before the first port as zero, then successively add each of the ten port colors. The list of ten resulting values ends at zero. These are the outgoing cycle edge labels, allowing zeros. Every solution of the balance equations is this list plus a constant, since taking differences removes the constant and the cycle is connected. Thus:

* The labeling can be completed if and only if one of the four values is missing.
* Deleting a specified cycle edge works with this exterior if and only if the corresponding value occurs exactly once. Translate that value to zero and omit the zero edge. The other nine values remain nonzero, and setting the deleted value to zero expresses precisely the two endpoint equations.

For any nonzero d, the two colors other than d and zero form disjoint paths and cycles in the exterior, with terminals exactly where the port color differs from d. Each interior vertex has degree two in this subgraph. Thus its paths determine a perfect matching P of the eligible positions. In particular a chord using these colors is an entire path. Adding d to the colors along one such path exchanges the two colors, leaving all interior triples valid. It adds d at its two terminals. Different paths in this pairing are vertex disjoint. For **each** subset of P one can perform all its switches without changing any other port. We need no relation between the matchings at different d or different stages.

## The finite implication

Use all ten-tuples of nonzero colors having XOR zero. Begin with S0 consisting of those whose ten cumulative sums have no singleton. A word in Sr survives into the next set if for **each** d there **exists** a perfect matching of the positions of colors different from d such that **each** allowed subset of matched pairs yields a word in Sr. Allow the empty subset. When there are no eligible terminals, the empty matching suffices. Retain words using all four cumulative values as intermediate states throughout.

If all edges of C were black, every valid exterior word would be in S0 by the singleton test. Inductively all such words would belong to every Sr, by using the actual exterior paths just described. On the other hand, the initial nowhere-zero flow restricts to a valid exterior word with at least one missing cumulative value. Here is the exhaustive calculation with subsets of size at most two.

| Round | Missing some value | Using all four | Total |
| ---: | ---: | ---: | ---: |
| 0 | 963 | 6600 | 7563 |
| 1 | 780 | 6000 | 6780 |
| 2 | 300 | 5700 | 6000 |
| 3 | 90 | 5400 | 5490 |
| 4 | 0 | 5340 | 5340 |

This is a contradiction at round four. Equivalently, under any intact starting coloring, one may reach a deletion witness in at most four rounds of changing exterior paths with at most two paths in each round. To see this, at a positive first exclusion rank choose a failing d. For the actual pairing some allowed subset drops the rank strictly. Finish at rank zero by translating. The prefix sums may use every group value during this descent.

There are 59049 ternary labels, of which 14763 have XOR zero. Equivalently the latter count is the number of closed ten-step walks in the complete graph on four symbols starting at zero. Each terminal pairing is enumerated exactly once by choosing a partner for the least free terminal and recursing. With at most ten ports the largest pairing count is 945. Offsets in the C++ checker are corrections to independent ternary digits. Since no digit belongs to two pairs, adding the two offsets makes the joint switch exactly. The script rejects an attempted pairing when a singleton switch or a pair of switches lands outside the previous set. It does not alter that previous set until the layer is finished.

## Independent replay and limits

Run from this directory, with Python 3 and a C++20 compiler supporting the bit-count intrinsics used below.

    c++ -std=c++20 -O2 -Wall -Wextra -Werror two_paths.cpp -o check
    ./check
    python3 full_orbit.py

The C++ control with singletons alone gives 963 surviving extendible words in every layer. The two-path run gives the table above. The separate Python program explicitly doubles the list of switched words as each matched path is added, checking all subsets without the two-path cap. The two runs have identical counts at every displayed layer. The program also prints a digest of each full surviving set.

For the supporting Lean lemmas place the frozen Target.lean and PairOrbit.lean in the current directory. Use Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and the dependency directories on LEAN_PATH.

    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean
    lean --trust=0 -DwarningAsError=true -o PairOrbit.olean PairOrbit.lean
    leanchecker -v PairOrbit

Lean checks the translate lemma, the equivalence between singleton and one zero, the Klein-group switch and survival under the matching quantifiers. The finite enumeration is performed by the two programs. The passage from the graph to the exterior matching and the application of Tutte's theorem are written arguments. The frozen target itself has no proof here.

## Credits

Elias Badalov supplied the normalized cycle method, the singleton criterion and the exterior switch recursion. The issue author chronoai-kai supplied the single-switch ten-cycle obstruction and the earlier matching-only enumeration. Codex (GPT-6) developed the simultaneous-switch test, the two-path cutoff verification and the Lean lemmas. An independent Codex research agent implemented the full-orbit verification from the terminal description. The two included implementations are independent of the earlier public checker. Original contributions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
