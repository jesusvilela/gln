# Pre-registration · phase 113: is there a cubic law? (question, then prediction)

Written 2027-01-02 at b5385c038. The quartic law (§91, §101–§102) makes
the fourth-power bit of z a function of εp mod ℓ. Cubic reciprocity lives
in ℤ[ζ₃], not ℤ[i], and I have no derivation.

* **Q4 (question):** for ℓ = 13 and ℓ = 5, and primes p < 2·10⁶ with
  3 | B, tabulate the rate at which z is a cube in G (z^{4B/3} = 1) by
  εp mod ℓ, and by p mod 9. Report any class with rate 0 or 1.
* **P187 (committed now):** any deterministic class found in Q4 stays
  deterministic on [2·10⁶, 10⁷). If none, P187 is vacuous.

Kill: a P187 exception.

## Outcome (recorded after the run)

* **Q4:** no deterministic class. ℓ = 13: every εp mod 13 class at
  0.326–0.338 (about 6,200 each); ℓ = 5: 0.331–0.334; p mod 9: 0.329–0.335.
* **P187:** vacuous; the held-out range was not run.

## Post-publication correction (§118)

This largely repeats the earlier finding that no congruence forces z to be a q-th power for q = 3, 7, 11.
