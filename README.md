# Erdős problem 917: an upper bound for 6-critical graphs

Partial result. limsup f_6(n)/n² ≤ 0.2988, where f_6(n) is the largest number of edges of a 6-critical graph with n vertices. The best bound
known to us before was 0.30255 (github.com/Conrules/Erdos-917). The question f_6(n) ~ n²/4 stays open.
Without the two theorems of that repository that we cite (`chain_four_cost`, `coupledApproximation`), our inequalities give 0.3016.

* `PROOF.md`: statements, proofs, what is computed, credits, limits.
* `body.md`: short version.
* `check/run_all.sh [python]`: runs everything (two to ten minutes, one process, less than 1 GB; Python 3.10+, numpy, networkx). Exits non-zero on failure.
* `check/cert_chain.json` (for 0.2988), `check/cert_plain.json` (for 0.3016): integer certificates. `check/verify_plain.py` (standard library only) and `check/verify_arrays.py` check them in two ways.
* `check/controls.py`, `check/test_lemmas.py`: altered inputs that must be refused, and tests of the lemmas on small critical graphs.
* `logs/`: output of the last run. `NOTES.md`: doubts, searches, numerical values.

## Use of AI

Claude Opus 5.6 in Claude Code wrote the proof, the code and the text at the request of Daniel Seijo. No human mathematician has checked it.
