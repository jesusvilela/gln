# Pre-registration · phase 139: the unit at higher powers (prediction)

Written 2027-01-02 at 4870f0152, before any computation. §138 fixes the
square class of the norm-one unit u in G. The Artin–Kummer factors of
§134–§136 assume the next classes are unbiased.

For every squarefree 2 ≤ d ≤ 50 and primes 5 ≤ p < 2·10⁶, p ∤ d·(2 + tr u)
([unit_higher.py](unit_higher.py)):

* **P229:** among p with 3 | n, the share with u^{n/3} = 1 is within 3 SE of
  1/3, for every d.
* **P230:** among p with 4 | n and u^{n/2} = 1, the share with u^{n/4} = 1 is
  within 3 SE of 1/2, for every d. (For d = 2 this bit is classically a
  quadratic-form condition, p = x² + 32y² at p ≡ 1 mod 8, which has density
  1/2.)

Any d outside 3 SE is reported as an exception and examined. With 30 d and
two tests, about 0.16 chance exceedances are expected.
