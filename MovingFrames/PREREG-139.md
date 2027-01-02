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

## Outcome (recorded after the run, p < 2·10⁶)

* **P229 failed for d = 5, 13, 21, 29:** u is a cube at every prime with
  3 | n (share 1.0000, +386 SE). All other 26 d are within 1.17 SE of 1/3.
* **P230 held:** all 30 d within 1.06 SE of 1/2.
* Post-hoc explanation, not yet tested: these are the d for which the
  maximal order has a unit η = (a + b√d)/2 (a, b odd) outside ℤ[√d]. Then
  ε = ±η³ (e.g. ((1+√5)/2)³ = 2+√5), so u is a cube in O_K/p = ℤ[√d]/p.
  d = 37, also ≡ 5 mod 8, has 6+√37 ∈ ℤ[√37], index 1, and is not an
  exception. The Artin–Kummer factor at 3 assumed in §134–§136 is therefore
  wrong for unit index 3. The rings tested there (d = 2, 3) have index 1.
  Tested in phase 140.
