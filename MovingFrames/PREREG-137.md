# Pre-registration · phase 137: is the 2-factor universal? (prediction)

Written 2027-01-02 at a2f965f50, before any computation for d ≠ 2, 3. The
factor 7/8 in §134 and §136 comes from the density of primes with
2 | [G : ⟨−1, u⟩]. Here u is the norm-one generator of the unit group of
ℤ[√d] (u = ε if N(ε) = +1, u = ε² if N(ε) = −1), and G is the norm-one group
mod p. That density is 1/4 for d = 2 (p ≡ 1 mod 8) and d = 3 (p ≡ 1, 19
mod 24). A hand argument gives 1/4 for d = 7 too (ε = (3+√7)²/2).
Equivalently: 4 | n and u^{n/2} = 1.

* **P226 (conjecture):** for every squarefree 2 ≤ d ≤ 50, the density over
  primes p < 10⁶ (p ∤ 2d) is within 3 SE of 1/4 (SE ≈ 0.0016).
* This is stated as a conjecture to be broken. Any d outside 3 SE is
  reported as an exception and then examined. That would not be a failure
  of the method.

The fundamental unit of ℤ[√d] (not of the maximal order) is found as the
least solution of x² − dy² = ±1 ([unit_two_density.py](unit_two_density.py)).

## Outcome (recorded after the run)

* **P226 held:** all 30 d within 3 SE (largest −1.16 SE, d = 37).
* Exploratory (not registered): all 30 deviations were negative. At 10⁷ the
  mean density is 0.249717 (28 of 30 negative), matching the deficit of
  p ≡ 1 mod 8 (0.24975). Read as Chebyshev bias. The 30 values share primes
  and are not independent.
