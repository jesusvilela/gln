# Pre-registration · phase 89: the index distribution k = B/r(p) (measured)

Written 2027-01-01 at 5e4307ac7, before computing any index other than 1.
§73 and §75 modelled only k = 1 (r(p) = B).

Model, per prime p ≠ 2, 5, with B = (p ∓ 1)/4: z is uniform in the cyclic
group C_B (r(p) | B, proved). The square law (proved, §74) fixes one bit:
when 2 | B, z is a square iff p ≡ ±1 mod 5.
* B odd: P(k) = φ(B/k)/B.
* 2 | B and p ≡ ±1 mod 5: P(k) = 2φ(B/k)/B for even k, and 0 for odd k.
* 2 | B otherwise: P(k) = 2φ(B/k)/B for odd k, and 0 for even k.

(P(k) = 0 when k ∤ B.)

* **P152:** for each k = 1, …, 12, the observed count of primes
  p < 2·10⁶ with index k is within 4 sd of Σ_p P(k), where the variance
  is Σ P(1 − P).
* **P153:** no observed index is forbidden by the square law, i.e. none
  of the wrong parity given p mod 5 (a proved consequence; a code check).

Kill: any k ≤ 12 outside 4 sd, to be read as structure the model misses,
or any P153 violation.
Control: `index_dist.py`, exact r(p) by peeling prime factors off B.

## Outcome (recorded after the run)

* **P152 failed (kill):** k = 2, 4, 8, 10, 12 outside 4 sd (z = +9.40,
  −7.84, −5.89, −16.68, −4.51). Odd k fit.
* **P153 held:** no square-law parity violations.
* **Post hoc:** a fourth-power law, deterministic in 18,555 cases:
  when 4 | B and p ≡ ±1 mod 5, r(p) | B/4 iff p ≡ ±1 mod 80. Eighth
  powers look random. Adding this bit, all k ≤ 12 fit (|z| ≤ 2.26). This
  is exploratory; a held-out test is pre-registered separately (§90).
