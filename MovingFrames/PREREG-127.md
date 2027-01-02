# Pre-registration · phase 127: Lucas–Wieferich primes in ℤ[ω] and ℤ[√−2] (prediction)

Written 2027-01-02 at d80127bbb, before any search of the registered
range. The archive has Lucas–Wieferich searches for ℤ[i] only (§80–§98),
where the 1/p heuristic fits (27 found against 30.4 expected, §87).

**Condition.** z^{p−ε} ≡ 1 mod p², with z = ḡ/g, tested as
ḡ^{p−ε} ≡ g^{p−ε} mod p² by [lw_rings.c](lw_rings.c) over 5 ≤ p < 10⁸,
p ≠ ℓ.

**Validation (outside the range).** On [10⁸, 10⁸ + 2·10⁵] the C code tests
the same 10,904 primes as an independent Python implementation. As a
positive control, with `LW_MODP=1` (mod p instead of p²) it reports every
one of them, for four g in both rings.

**g.** ℤ[ω]: 3+ω, 4+ω, 5+2ω, 6+ω, 7+3ω, 7+ω, 9+4ω, 9+2ω, 9+ω, 10+3ω
(ℓ = 7 … 79). ℤ[√−2]: 1+√−2, 3+√−2, 3+2√−2, 1+3√−2, 3+4√−2, 5+3√−2, 3+5√−2,
7+3√−2, 1+6√−2, 9+√−2 (ℓ = 3 … 83).

* **P206:** the total count over the 20 g lies in the Poisson 99% interval
  [30, 65] for λ = 46.11 (Σ 1/p per g, 2.3416, less 1/ℓ).
* **P207:** each ring's count lies in [12, 36] (λ = 23.0 and 23.11).

Kill: P206 or P207 failing. Small p dominate λ, so a failure would point to
small-prime structure rather than to the tail.

## Outcome (recorded after the run)

* **P206 held:** 38 in total, inside [30, 65].
* **P207 held:** ℤ[ω] 18, ℤ[√−2] 20, both inside [12, 36].
* All 38 confirmed by an independent Python computation; list in
  [lw_rings_1e8.txt](lw_rings_1e8.txt).
