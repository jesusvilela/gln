# Pre-registration · phase 123: is there a cubic law in ℤ[ω]? (prediction and control)

Written 2027-01-02 at b4caec437, before any computation. The archive has no
Eisenstein work. §113 found no cubic law in ℤ[i] and suggested, untested,
that this is because ζ₃ ∉ ℤ[i]. Test the suggestion in ℤ[ω] (ω² = −1 − ω,
units μ₆), with g ∈ {3+ω, 4+ω, 5+2ω, 6+ω, 7+3ω} (ℓ = 7, 13, 19, 31, 37).
For a prime p ∤ 3ℓ with p ≡ ε mod 3, z = ḡ/g lies in a cyclic group of
order p − ε.

* **P198 (specific guess, by analogy with the quartic law):** whenever
  9 | p − ε, z is a cube in its group (z^{(p−ε)/3} = 1 mod p) iff εp is a
  cube mod ℓ. No exceptions for p < 2·10⁶ and the five ℓ.
* **Q5 (question):** tabulate the cube bit by εp mod ℓ in the class
  3 ∥ p − ε too, and report deterministic classes.
* **P199 (control):** at p with 8 | p − ε and z a square, the fourth-power
  bit has no deterministic class of εp mod ℓ (every class rate strictly
  between 0.2 and 0.8, for ℓ = 7 and 13).

Kill: any P198 exception (then report the table instead), or P199 failing.

## Outcome (recorded after the run, p < 2·10⁶)

* **P198 held:** 0 exceptions over 49,602–49,603 primes with 9 | p − ε for
  each of the five g.
* **P199 held:** every fourth-power class rate lies in [0.483, 0.513].
* **Q5, exploratory (found after seeing the tables, not pre-registered):**
  the 0.5 rates are mixtures. Writing z^{(p−ε)/3} = ω^j and
  (εp)^{(ℓ−1)/3} ≡ w^k mod ℓ, where w ≡ ω mod g, the data fit
  j ≡ c_g·(p−ε)/3 − ε·k mod 3 with no exceptions, c_g = 1, 2, 0 for
  3+ω, 4+ω, 7+3ω. 7+3ω is primary (≡ 1 mod 3), and c_g looks like the
  unit twist g = ω^m·g₀. Tested on held-out data in phase 124.
