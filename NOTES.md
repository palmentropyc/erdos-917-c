# 917-c: notes

State of the question (is f_6(n) ~ n²/4?): open. This folder proves an upper bound only. Failed attempts on the complete question are listed at the end.
Labels: [hand] proved by hand, [exact] exact computation, [num] numerical only.

## Doubts and weak points
* The proof of Theorem F is the longest hand argument. Its test on small graphs is weak: only a few cases have b_A b_B > 0. The control (forget the low vertices) does fail, on joins of K2 with Toft's graphs.
* Lemma 1 and Theorem 1 use statements that also exist in Lean in [Con]. We read `coupledApproximation`, `Coupled`, `chain_four_cost` and the definitions. We did not rebuild the project. `chain_four_cost` needs `Coupled G F` (different omitted colours at the two ends), which our Lemma 1 does not give; so for the chain terms we use the subgraph F' of [Con].
* MISTAKE, corrected before any claim: an earlier version of our programme used the chain inequality without its term 4·#{vertices that miss all four}. That form is not a theorem. All values below use the correct form.
* The labels are chosen for each triangle; they are not a function on G. This is allowed, because (F2) is only used for the average over triangles.
* Test of the whole system [num]: the densities of two dense limits of 6-critical graphs with triangles (complete 3-partite or 4-partite graph plus independent classes that carry the gadgets of Toft's construction) are feasible for all constraints.

## Review before publication
* A referee (another Claude agent, 28 December) read the whole folder. Verdict: Theorem 2 correct; Theorem 1 had a gap: (F1) was stated for all graphs with 7 vertices and without K5, but it is false for K2 ∨ C5 (left side 0.5497). Both programs left this graph out without saying so.
* Repaired after the review: the definition of blocked edges, the new statement of (F1), Lemma 6 and the paragraph "The inequality (F1) in the limit" in PROOF.md. A second referee (another Claude agent) checked the repaired step by hand and the excluded list by program. The first referee's report proposed the same argument in two sentences; the text in PROOF.md is ours. The certificates did not change. `verify_plain.py` now prints the graphs that are left out, `verify_arrays.py` checks the list, and a control keeps K2 ∨ C5 and must fail.
* The referee wrote an independent program for (F1), (F2), (F3); it gives the same maxima.
* Credits to submissions 9b435q and j5vwu9, to C. Davis and to `cover_product`, `additive_cover`, `touch_lower` in [Con] were added after the review.
* Controls added after the review: K2 ∨ C5 kept, terms (a), (b), (f), (i) removed, μ and κ replaced by 0. Not covered by a control: removing the squares (h) or (k). Nothing tests by program the step from graphs to labelled terms in Section 6; the referee checked it by hand.
* The last run of `check/run_all.sh` was made on a rented machine (28 December).
* No human mathematician has checked the proof.

## Numerical values (semidefinite programme) [num]
All with Theorem F, the degree bound for P, and Theorem R at matched pairs. 6 vertices unless stated.
* chain terms, nothing else: .3022. With Corollary R1: .2996 (with D). With R1, R2, D: .29933. With the lines (h), X (M(K ∪ J, B) ≥ |K|(b − 2)) and three smaller ones: .29924. 7 vertices, R1, R2, D: .29879 (this is the certificate of Theorem 1).
* without chain terms: .30156.
* Inequality (4) of our earlier note and Theorem A of it do not change these values.
* One-sided changes that are not proved: if the vertices of P that are used for two shores had at most b (or no) neighbours in these shores in place of 2b, 6 vertices would give .2974 (.2958). So improvements of single constants gain about .002 each.
* A version of Theorem F with a factor 1/2 at the product of the unmatched parts and only half of the low vertices: .29954 alone, no gain.
* If there were no matched pairs (K always empty), 6 vertices would give .2971.
* The optimum looks like a tripartite graph: three shores of about .25 n with density about .96 between the unmatched parts, and three classes of about .06 n, each adjacent to one root, complete to the opposite shore, density about .42 to the other two.

## Searches (28 December 2026)
* `ops/mm.py 917`, `ops/status.py 917`: open for partials. `ops/ghprior.sh 917` with 'six-critical', '6-critical', 'chain_four_cost', '0.3025'; `ops/ghtree.py 917`; `ops/ztitle.py 917` (four records of Y. Yu of 2 and 3 December about three-part structures, no bound of this kind); `ops/prior.py` with 'Erdős Problem 917', 'six-critical graph maximum edges', '6-critical graphs edges upper bound 0.3', 'color-critical graphs dense six-chromatic'; `ops/dcs.py '6-critical graphs edges'`: nothing better than 0.30255.
* Conrules/Erdos-917: one branch, head 8df6ada of 27 December 17:21 UTC, bound 0.30255. Davis: eight commits about 917 on 27 December on branch `research`; all results need partition hypotheses, there is no unconditional bound.
* `ops/ghname.sh` with 'six critical graphs', '6-critical graph', 'critical graphs edges', 'color critical dense', 'dirac toft', 'toft critical', 'luo ma yang', 'yang critical graphs', 'stiebitz critical', 'chromatic critical edges', 'erdos dirac', 'critical graphs upper bound', 'k-critical graphs'. Two hits looked close: lean4human/…-QuarterEdgeCoefficientForSixChromaticCriticalGraphs and …-TuranAsymptoticForCriticalChromaticGraphs (17 December). Both only state the problem in Lean; there is no proof, no pull request and no other branch.
* Working report erdosproblemaday.com/report/917 (July): reductions and small cases, no bound of this kind. No Zenodo record has the bare number 917 as its title.

* Second round, 28 December, 08:45: `ops/hexagrep.py` with '917' + 'ritical', '(6|six)-(edge-)?critical', 'critical graph' + 'edges', 'chromatic' + 'Dirac': only 2612.00037 (Q. Gu, lower bounds for k ≥ 8). GitHub issues and pull requests with 'erdos 917', 'six-critical graphs edges', '6-critical graph n^2/4', 'critical graphs Toft Dirac maximum edges': Davis's issue 1387 (comments read up to 27 December, no unconditional bound), automatic sub-goals in lefttosolve2/open-math-agents, a design note in grandchallenge/MATH-PROGRAMME; no bound. DataCite by words of the abstract ("six-critical", "6-critical" + graph) and by author Conrules: nothing. Conrules/Erdos-917: head still 8df6ada.

## Submissions on the site and what they prove
* 83xm7j (J. Lopez): limsup f_6(n)/n² ≤ 0.306. Same question, weaker bound; sums of squares on 7 vertices with inequalities at triangles and four-cliques. We do not use its certificate. Its rank argument is credited.
* j5vwu9: f_6 ≤ 0.32; j62bgp: f_6 ≤ 0.332833; 9b435q: (1/2)(1 − 1/(k−3)) for every k, so 1/3 for k = 6. All weaker.
* j5d2sa: k = 7, 8 only. ktagf5: k = 4, 5 only. a2ekhm: f_6(12) = 47, a single value.
* Our own note (github.com/palmentropyc/erdos-917): k = 5, 7, 8; it claims nothing for k = 6.
* Outside the site: Conrules/Erdos-917, 0.30255 in Lean, the best earlier bound. The bound 0.2988 is not contained in it: `pair_cost` and `marked_cost` there are weaker than Theorems F and R. The nearest statement to Theorem D is `touch_lower`, a bound for the missing pairs between Z and D (README and theorem names searched; the project has 1645 Lean files and we did not read them all).

## Attempts on the complete question that failed
* Limits of 6-critical graphs with triangles and edge density close to 1/4 exist as finite patterns (4 + 4 classes, bipartite, minus 2 pairs, plus one inner pair: e = 1/4 − 1/64) [exact for the finite model, SAT]. So "no triangles" cannot be proved.
* "n − d(x) + n − d(y) + n − d(z) ≥ θn for every triangle" with θ = 1.6 would finish [num], but it is false for every θ > 1.
* Comparing all colourings φ_e with each other: if they agree up to o(n) vertices, then e ≤ 1/4 [hand]. A limit can have many different types of colourings, and then the argument stops.
* The pattern "one class of measure 7/16 complete to three classes of measure 3/16, of which two are joined" has e = 9/32. Theorems F, D and R do not exclude it. A version of Theorem D for vertices adjacent to only one root does [hand, not refereed, not used here], but in the programme it can be avoided by a small set of vertices with many missing pairs, so the gain was small [num].
* Better constants alone do not help: with "M ≥ 0.4·D1·D2" in place of the constant 1/4 of [P917], the older programme would still give 0.300 [num].
