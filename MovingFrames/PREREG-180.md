# Pre-registration · phase 180: Taniguchi–Thorne shape against a plain p^{−1/3} (prediction)

Written 2027-01-02 at 22f0b6f3c. Before reading the local densities (§174),
the candidate was a plain sum X = Σ_{p|d} p^{−1/3}. The Taniguchi–Thorne
L = Σ log r(p) weights small primes far less (at p = 5, X adds 0.58 and L
adds 0.15). Both are fitted on the same cells: ω × L-quintile × X-tercile
([eisenstein_shape.py](eisenstein_shape.py);
[eisenstein_ram.c](eisenstein_ram.c) with T = −2, earlier modes unchanged).
The smoke run on d ≤ 4·10⁵ gave χ²(X) − χ²(L) = +1.3 (seen). Fresh range:
3.6·10⁸ < d ≤ 4.4·10⁸, with L and X never computed there.

* **P304:** χ²(X) − χ²(L) > 9 (same number of parameters), i.e. the
  Taniguchi–Thorne shape is clearly better.
* **Kill:** χ²(X) < χ²(L).

## Outcome (recorded after the run)

* **P304 held:** Δχ² = +25.0. The kill did not fire.
