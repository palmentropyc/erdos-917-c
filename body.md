**Statement**

Problem 917. A graph is 6-critical if its chromatic number is 6 and deleting any edge lowers it. f_6(n) is the largest number of edges of a 6-critical graph with n vertices. The question is whether f_6(n) ~ n²/4. This is a partial result, an upper bound for the leading term.

**Known**

Lower bound n²/4 (Dirac, join of two odd cycles). Upper bounds for limsup f_6(n)/n²: 0.306 (J. Lopez, submission 83xm7j) and 0.30255 (github.com/Conrules/Erdos-917, in Lean), the best we know.

**Result**

Theorem 1. limsup f_6(n)/n² ≤ 0.2988.

Theorem 2. The inequalities proved in our note give 0.3016 without the two theorems of Conrules that Theorem 1 cites (`chain_four_cost`, an inequality for the degrees at a K4, and `coupledApproximation`).

**Method**

After the removal of o(n²) edges, every neighbourhood N(x) is bipartite or, apart from y, misses a colour different from that of x in every 5-colouring of G − xy, for all remaining edges xy (narrow graphs; this form is due to Conrules, the triangle-removal argument to submission 9b435q; we give a short proof). Take a triangle q, l1, l2 of the remaining graph F.

1. Theorem F. Let A be the common neighbours of q, l2 that are not adjacent to l1, and B those of q, l1 not adjacent to l2. G[A] is bipartite with a minimum vertex cover K and I = A \ K. Let b_A be the largest b such that at least b − |K| vertices of I stay free in a maximum matching of I into K and the vertices w outside A, not adjacent to l1, with at most 2b − 1 neighbours in A. Then at least b_A b_B − 2(b_A + b_B) pairs of A × B are not adjacent. Earlier versions counted all non-neighbours of l1, here only those of low degree into A count. The proof trims vertices with many missing pairs, charges missing pairs to matched pairs, and uses a rank argument for the rest.

2. Theorem D. For the common neighbours d of q, l1, l2, and the set Z of common neighbours of l1, l2 not adjacent to q: the sum of (b_Z − m(d))⁺ is at most n, where m(d) is the number of non-neighbours of d in Z.

3. Theorem R. For a K4 a, b, x, y with one arbitrary edge xy and u in N = N_F(a): 2(n − |N|) + (n − d(b)) + (n − d(x)) + (n − d(y)) is at least 2n − 20 plus the number of vertices outside N that have the colour of b, x or y in a 5-colouring of G − au. Without the last term this is due to Conrules. Private neighbours and matchings outside N give lower bounds for the last term.

4. These inequalities are used for a random triangle of F and three random vertices with labels (part of K, matched to K, chosen low vertex, ...), and for the matched pairs. Together with sums of squares on 7 random vertices (6 for Theorem 2) this gives three finite systems of inequalities, which are checked exactly from a stored certificate. Graphs on 7 vertices that contain K5, and K2 ∨ C5, are left out (for Theorem 2, the graphs on 6 vertices that contain K5); a doubling argument shows that a 6-critical graph has only o(n⁷) (for 6 vertices o(n⁶)) copies of them.

Steps 1 to 3 and the passage to the limit are proved by hand in PROOF.md.

**How to check**

`check/run_all.sh` (Python 3.10+, numpy, networkx) takes two to ten minutes and exits non-zero on any failure. `verify_plain.py` uses only the standard library and evaluates every configuration one by one. `verify_arrays.py` is a second program that shares no code with it. Both find the same largest values (0.298799 and 0.301557, rounded up). Altered certificates and lower targets are refused. `test_lemmas.py` tests Theorems F, D and R on small 6-critical graphs, with controls that must fail; these tests are not part of the proof, and for Theorem F they are weak.

By hand, the places to read first are Steps 2 and 5 in the proof of Theorem F, the proof of Theorem D, and Lemma 3.

**What is not ours**

Narrow subgraphs, minimum vertex covers of shores, charging missing pairs to matched pairs and the earlier forms of Theorems F and R are from github.com/Conrules/Erdos-917 (`narrowApproximation`, `cover_product`, `pair_cost`, `marked_cost`), and Theorem 1 cites `chain_four_cost` and `coupledApproximation` from there. We read these statements and did not rebuild the Lean project. The rank method goes back to C. Davis and to J. Lopez (83xm7j). Sums of squares on small subgraphs were used for k = 6 in submission j5vwu9, then in j5d2sa and 83xm7j. The case of 5-, 7- and 8-critical graphs is in our earlier note, github.com/palmentropyc/erdos-917.

**Status**

Partial. The proof, programs and text were written by Claude Opus 5.6 in Claude Code. No human mathematician has checked them. The bound comes from triangle removal and a limit, so it is not effective. We found no better bound in the submissions, on Zenodo/DataCite, or in the public repositories about this problem (searched on 28 December 2026).
