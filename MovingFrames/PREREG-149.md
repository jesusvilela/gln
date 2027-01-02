# Pre-registration · phase 149: Eisenstein primes (prediction)

Written 2027-01-02 at 8b03fea11, before any prime data beyond the p ≤ 1000
smoke check (43 primes, 15 Eisenstein, matching the exact script).
Breuer–Punch ([arXiv:2507.06579](https://arxiv.org/abs/2507.06579) §3.2
eq. (6), source-reported) fit P(p ∈ E) ≈ 1/3 − 0.148/p^{1/6} for primes
p ≡ 5 mod 8. That coefficient is smaller than the 0.201 for all squarefree d.
[eisenstein_fast.c](eisenstein_fast.c) now takes `--primes`.

Held-out range: primes 10⁶ < p ≤ 2·10⁸, p ≡ 5 mod 8.

* **P249:** the pooled count is within 3 SE of 1/3 − 0.148/p^{1/6}.
* **P250:** the squarefree coefficient 0.201, applied to primes, is rejected
  by more than 3 SE. That would mean primes are closer to 1/3, as the source says.
* The fitted coefficient is reported either way.

## Outcome (recorded after the run)

* **P249 held:** −0.27 SE.
* **P250 held:** 0.201 rejected by +9.08 SE.
* Fitted coefficient 0.1495 ± 0.0057; bins 0.146, 0.150, 0.147, 0.159.
