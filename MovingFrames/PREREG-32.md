# Pre-registration · phase 32: corrections after external review

Written 2027-01-01 at the Phase 31 commit, before any proof. An external
review of a5ee852 raised four findings. Each was checked here before this
file was written.

| Finding | Check here | Verdict |
|---|---|---|
| 1. The arithmetic bridge is conditional | README already says so | Agreed; no change to results |
| 2. `idealLabel` is not multiplicative on mixed ideals (M = 11, I = (11), J = (2+i)) | Re-derived: L(I) = L(IJ) = 1, L(J) ≠ 1 | Confirmed. The README only disclosed bad Euler factors, which understates it |
| 3. "(C U − 1)(1 + S) = 0 means U fixes every self-dual vector" fails over rings | Reproduced over ℤ/4 with U = diag(3,1,3,1) | Confirmed. The docstring and README overclaim; `not_SO_conjugate` is unaffected |
| 4. "Phases 07–08 recover the GL conjugacy class" | Jordan classification is used, not formalized | Confirmed as wording |

## Predictions

**P33 (Lean).** `idealLabel` is multiplicative on pairs of ideals that are
both coprime to M, in the sense that their generators are units mod M.

**P34 (Lean).** If 2 is a unit in R and S² = 1, then
(C U − 1)(1 + S) = 0 ⟺ C U v = v for every v with S v = v.

**P35 (script).** The ℤ/4 counterexample and the M = 11 non-multiplicativity
are reproduced by a control, which stays in check.sh as a regression.

Wording changes: Phase 23 and 26 docstrings, and README §23, §25 and §26.
Finding 4 stays open: a Lean proof that equal kernel profiles imply GL
conjugacy for nilpotents is a separate cycle, because Mathlib has no
Jordan normal form.

Kill condition: if P33 or P34 fails to compile, the wording is still
corrected and the failure is recorded.
