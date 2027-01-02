# Pre-registration · phase 87: Lucas–Wieferich primes to 10⁹ for eleven ℓ (measured)

Written 2027-01-01 at aed45c52a, before the search. §80 and §82 searched
p < 10⁷ for ℓ ∈ {13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101}.

* **P149 (control):** a C generalisation of `wss_search.c` to any
  g = a+bi reproduces exactly the §80/§82 lists below 10⁷.
* **P150:** the number of new exceptional primes in [10⁷, 10⁹), summed
  over the eleven ℓ, lies in the 99% Poisson interval [0, 8] for
  λ = 11·ln(ln 10⁹ / ln 10⁷) ≈ 2.76.

The test is the collision mod p² at B = (p ∓ 1)/4. By §81 and §85 it is
exactly r_ℓ(p²) = r_ℓ(p). Only the C program is unverified, and P149
checks it.
Kill: P149 failing, or P150 above 8. The interval starts at 0, so no
count is too low.

## Outcome (recorded after the run)

* **P149 held:** the C program reproduced all eleven lists below 10⁷
  exactly, and 463 for 2+i.
* **P150 held:** 3 new primes (12021953, 74284513, 256205471) against
  λ = 2.76. Each was confirmed by the independent Lucas-sequence
  computation (U_{p−ε} ≡ 0 mod p²).
* Runtime: about 1 minute per ℓ on one core.
