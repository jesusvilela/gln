# Pre-registration · phase 124: the cubic unit law in ℤ[ω], held out (prediction)

Written 2027-01-02 after phase 123, before any run on these g or this range.
The law was read off the phase 123 tables (p < 2·10⁶), so it is tested here
on new g and new primes only.

**Law.** g = a + bω (ω² = −1 − ω), ℓ = N(g) ≡ 1 mod 3 prime; choose m ∈
{0,1,2} with ω^{−m}g ≡ ±1 mod 3 (primary). For a prime p ∤ 3ℓ,
p ≡ ε mod 3, put n = p − ε, w = −a·b⁻¹ mod ℓ (ω mod g), k with
(εp)^{(ℓ−1)/3} ≡ w^k mod ℓ. Then, in ℤ[ω]/p,

  z^{n/3} = ω^j with j ≡ m·(n/3) − ε·k mod 3, where z = ḡ/g.

* **P200:** 0 exceptions for every prime 2·10⁶ < p < 10⁷ and each of the 12 g
  (1+7ω, 7+ω, 4+9ω, 9+4ω, 2+9ω, 9+2ω, 1+9ω, 9+ω, 3+10ω, 10+3ω, 3+11ω,
  11+3ω; ℓ = 43, 61, 67, 73, 79, 97).
* The value m = "unit twist" is fixed by the rule above, not fitted.

Kill: any exception.

## Outcome (recorded after the run)

* **P200 held:** 6,187,752 cases (515,646 primes × 12 g), 0 exceptions;
  m = 0, 1, 2 all occur (m = 2 for both 43-g).
