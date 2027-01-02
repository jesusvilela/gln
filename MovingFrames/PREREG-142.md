# Pre-registration · phase 142: Wieferich primes for real quadratic units (prediction)

Written 2027-01-02 at b991a35c3. Search: primes 5 ≤ p < 4·10⁹, p ∤ d, with
u^{p−(d/p)} ≡ 1 mod p². Here u is the norm-one unit of ℤ[√d] from §137, for
the 30 squarefree 2 ≤ d ≤ 50 ([lw_units.c](lw_units.c)).

**Disclosed before registration:** smoke runs used only d = 2 (p < 2·10⁶:
13, 31, 1546463), d = 3 (p < 10⁸: 103) and d = 5 (p < 2·10⁶: none), plus a
mod-p positive control (d = 7: all 9,589 primes below 10⁵ print).

* **P235 (controls, from the literature):** d = 2 gives exactly 13, 31,
  1546463. These are the Pell–Wieferich primes, with none else below 10⁹
  ([Wikipedia](https://en.wikipedia.org/wiki/Wall%E2%80%93Sun%E2%80%93Sun_prime))
  or 10¹⁰ ([OEIS A238736](https://oeis.org/A238736)). d = 5 gives none: these
  are Wall–Sun–Sun primes, none known.
* **P236:** the total count over all 30 rings lies in the central 99%
  Poisson interval around λ = Σ_d Σ_p 1/p (about 75; the program prints each
  ring's λ).
* **P237:** per-ring counts are not over-dispersed: the Poisson dispersion
  statistic Σ (k_d − λ_d)²/λ_d has χ²₂₉ p-value above 0.01.

Kill: any P235 mismatch (a code error) or P236 failing.

## Outcome (recorded after the run)

* **P235 held:** d = 2 gives 13, 31, 1546463; d = 5 gives none.
* **P236 held:** 64 against λ = 73.035 (99% interval 52–96).
* **P237 held:** dispersion 27.59 on 29 df, p = 0.54.
* Exploratory: the index-3 rings have 3 against λ = 9.64 (P = 0.013, post hoc).
