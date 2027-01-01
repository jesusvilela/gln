# Pre-registration · phase 91: the general quartic law on held-out ℓ (measured)

Written 2027-01-01 after §90, before any ℓ other than 5 and 13 is examined.

* **P156:** for each ℓ ∈ {17, 29, 37, 41, 53, 61, 73, 89, 97, 101} and
  each prime p < 2·10⁶ with p ≠ ℓ, 4 | B and (ℓ/p) = 1:
  r_ℓ(p) | B/4 iff εp is a fourth power mod ℓ, where p ≡ ε mod 4. No
  exceptions.

Kill: any exception. If some ℓ fails, the failing classes
(p mod 16, p mod ℓ) will be reported.
Code: `quartic_law.py` with a flag to test the general law.

## Outcome (recorded after the run)

* **P156 held:** 0 exceptions for all ten ℓ (185,466 cases).
* Literature: the shape matches Burde's rational quartic reciprocity
  (seen in search summaries of arXiv 1310.6591 and 2002.02236, not read
  in full). It has not been derived from them.
