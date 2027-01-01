# Pre-registration · phase 86: held-out test of the density formula C_ℓ (measured)

Written 2027-01-01 at 4a3cad022, before running these ℓ. §77 checked
C_ℓ = A(1 + ℓ(ℓ−1)/(2(ℓ²−ℓ−1))) for ℓ ∈ {5, 13, 17, 29, 37}, where A is
Artin's constant. The formula accounts only for the square-law
entanglement. For ℓ ≡ 1 mod q, the degree-q subfield of ℚ(ζ_ℓ) is also
ramified only at ℓ, so an odd-q entanglement is conceivable. This is a
held-out test.

* **P147:** for each ℓ ∈ {53, 61, 73, 89, 97, 101}, at N = 2·10⁶, the
  proportion of primes with r_ℓ(p) = B is within 0.5% of C_ℓ. One sd is
  about 0.22%, so a false kill has chance ≈ 2% per ℓ and ≈ 12% over six.
* **P148:** the square law holds at every p < 10⁶ (proved, §78; a check
  of the code).

Kill: any |gap| ≥ 0.5%, reported as a possible odd-q entanglement, to be
checked by splitting on p mod q.
Code: `split_primes.py N l1,l2,…`, unchanged except for the ℓ list.
