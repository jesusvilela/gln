# Pre-registration · phase 77: other split primes ℓ (measured)

Written 2027-01-01 at 00a3c1baa, before any computation for ℓ ≠ 5.
For a prime ℓ ≡ 1 mod 4, write ℓ = a² + b² and g = a + bi, and let r_ℓ(p)
be the order of z = g/ḡ in (ℤ[i]/p)^×/{±1, ±i}. It divides
B = (p ∓ 1)/4 by the same argument as §66–67 (not re-proved for ℓ ≠ 5).
The §74 argument only used gḡ = 5 and Frobenius, so it predicts:

* **P134 (square law):** for ℓ ∈ {13, 17, 29, 37} and every prime
  p < 10⁶ with p ∤ 2ℓ and 2 | B, r_ℓ(p) | B/2 iff (ℓ/p) = 1.
* **P135 (density):** the proportion of primes p < 2·10⁶ (p ∤ 2ℓ) with
  r_ℓ(p) = B is within 0.5% (relative) of
  C_ℓ = A·(1 + ℓ(ℓ−1)/(2(ℓ² − ℓ − 1))).
  This comes from averaging as in §75: F_ℓ = ½(1 − 1/(ℓ(ℓ−1))) + ¼
  replaces A's q = 2 and q = ℓ factors. At ℓ = 5 it gives 29/19.
  The values: C₁₃ ≈ 0.5764, C₁₇ ≈ 0.5774, C₂₉ ≈ 0.5788,
  C₃₇ ≈ 0.5794, tending to 1.5·A ≈ 0.5609 … (computed in the control).

Kill: any exception to P134, or a gap above 0.5% for any ℓ.
Control: `split_primes.py`.
