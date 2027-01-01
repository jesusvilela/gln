# Pre-registration · phase 54: the symplectic case

Written 2027-01-01 at 2500843cb, before the proof.

* **P90:** `isometry_of_conj` (§51) holds when Gᵀ = εG with ε² = 1. So
  over an algebraically closed field with 2 ≠ 0, nilpotents of 𝔰𝔭(G) for
  an invertible alternating G are Sp-conjugate iff their kernel profiles
  agree.

Control, exhaustive on 𝔰𝔭(4) over F₃: 3⁸ nilpotents. Predicted: four
profile classes [1⁴], [2,1,1], [2,2], [4], splitting into 1 + 2 + 2 + 2
Sp-orbits over F₃, so the closure hypothesis matters here too. Positive
check: the two [2,2] representatives with symmetric blocks diag(1,1) and
diag(1,−1) become congruent over F₉.

Not claimed: which partitions occur in 𝔰𝔭, or the count over finite fields.
Kill: an orbit meeting two profile classes, or no congruence over F₉.

## Outcome (recorded after the run)

* **P90 held:** `isometry_of_conj_eps`, `symplectic_classification`.
  Standard axioms only; no failed compiles.
* Control `sp4_control.py`, exhaustive over 𝔽₃: orbit sizes [1],
  [40, 40], [240, 480], [2880, 2880]. No orbit meets two classes, and the
  [2,2] blocks are congruent over 𝔽₉ but not 𝔽₃. Kill not triggered.
* Added alongside, outside the registration: `GUIDE.md`, a reading guide.
