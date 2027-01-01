# Pre-registration · phase 88: the search to 4·10⁹ for eleven ℓ (measured)

Written 2027-01-01 at 29fac2868, before the search. This is the same
code, test and eleven ℓ as §87, over [10⁹, 4·10⁹), the limit p² < 2⁶⁴ of
`wss_search.c`.

* **P151:** the number of new exceptional primes, summed over the eleven
  ℓ, lies in [0, 4], the 99% Poisson interval for
  λ = 11·ln(ln 4·10⁹ / ln 10⁹) ≈ 0.71. Zero has probability 0.49.

Each hit will be confirmed by `lucas_wieferich.py`'s matrix power.
Kill: more than 4.

## Outcome (recorded after the run)

* **P151 held:** 2 new primes (1585544039 for ℓ = 41, 1760321471 for
  ℓ = 53), inside [0, 4]. Both confirmed by the Lucas matrix power.
