# Pre-registration · phase 146: Eisenstein discriminants, an independent check (prediction)

Written 2027-01-02 at d9cb47211. §139–§145 rest on the unit index of
ℤ[√d] in O_K. For squarefree d ≡ 5 mod 8, index 1 holds exactly when d is an
*Eisenstein discriminant*: ε_d ≡ 1 mod 2O_K, equivalently x² − dy² = 4 has
no odd solution. Stevenhagen conjectured the proportion is 1/3. Breuer and
Punch ([arXiv:2507.06579](https://arxiv.org/abs/2507.06579), computations to
d ≤ 10¹¹, source-reported and not checked here) fit
P(d ∈ E) ≈ 1/3 − 0.201/d^{1/6} (their eq. (4)), a secondary term of order
x^{5/6}.

[eisenstein_disc.py](eisenstein_disc.py) computes ε_d in exact integers
from the continued fraction of (1+√d)/2, with the norm checked. It agrees
with [unit_index.py](unit_index.py) on all d ≤ 2000. Development runs used
d ≤ 10⁴ only (914 d with 4 digits: 243 Eisenstein, −1.22 SE against (4)).

Test range: 10⁴ < d ≤ 3·10⁶, in digit bins (5, 6 and 7 digits).

* **P243:** in each bin, the Eisenstein count is within 3 SE (binomial) of the
  Breuer–Punch formula (4).
* **P244:** the flat 1/3 (no secondary term) is rejected by more than 5 SE
  in the pooled range.

This is a replication at a smaller scale than the source, so no novelty.

## Outcome (recorded after the run)

* **P243 held:** −1.36 SE (5 digits), −1.49 SE (6 digits), −1.24 and −0.71 SE
  (the two 7-digit runs; −1.38 SE combined).
* **P244 held:** flat 1/3 rejected by −8.4, −16.4, −14.2 and −12.5 SE (about
  −25 SE pooled).
* Exploratory: pooled −2.2 SE against the formula; fitted coefficient
  0.220 ± 0.009.
