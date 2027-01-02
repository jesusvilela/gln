# Pre-registration · phase 143: do index-3 rings have fewer unit-Wieferich primes? (prediction)

Written 2027-01-02 at 8d62757f0, before any search in these rings. §142
found 3 hits against λ = 9.64 in the four index-3 rings (post hoc,
P = 0.013). The 1/p heuristic gives no mechanism: for odd p,
O_K/p² = ℤ[√d]/p².

Rings ([units143.txt](units143.txt)): the 13 index-3 d in [51, 200] (I),
and as controls the 13 smallest index-1 d ≡ 5 mod 8 above 50 (C: 101, 141,
197, 269, 349, 373, 381, 389, 485, 557, 573, 677, 701), which have the same
congruence class. Search 5 ≤ p < 4·10⁹ ([lw_units.c](lw_units.c), which now
takes units as decimal strings; it reproduces the d = 2, 3 results).

* **P238 (the null):** the I count lies in the central 99% Poisson interval of
  its λ. If P(X ≤ k_I) < 0.01, the deficit is replicated. If it is ≥ 0.05,
  the deficit is not replicated, and §142's observation is retired as a
  chance selection. In between is inconclusive.
* **P239 (control):** the C count lies in its central 99% interval.

## Outcome (recorded after the run)

* **P238 inconclusive:** I has 20 hits against λ = 31.69 (P(X ≤ 20) = 0.018).
  That is between the registered thresholds, so the deficit is neither
  replicated nor retired.
* **P239 held:** C has 24 against λ = 32.54 (99% interval 19–48; P(X ≤ 24) = 0.074).
* Exploratory: the control rings fall short too. Pooled over all 56 rings of
  §142–§143 there are 108 hits against 137.3. By band: [5, 10²) 39 vs 50.3,
  [10², 10⁴) 29 vs 38.0, [10⁴, 10⁶) 10 vs 22.7, [10⁶, 4·10⁹) 30 vs 26.3.
  If real, this is a general shortfall against the 1/p heuristic at small
  and medium p, not an index-3 effect. Tested on new rings in phase 144.
