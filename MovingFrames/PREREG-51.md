# Pre-registration · phase 51: every very even nilpotent splits

Written 2027-01-01 at 3a8cf519d, before the proof.

K is algebraically closed with 2 ≠ 0. G is an invertible symmetric matrix.

* **P80 (polynomial square root):** if m ≠ 0 and m(0) ≠ 0 then some p has
  m ∣ p² − X. Route: interpolate square roots at the roots of m, then
  Newton (`Mathlib.Dynamics.Newton`) in K[X]/(m).
* **P81:** if N, N′ are G-skew and gN = N′g with g invertible, then some X
  has XᵀGX = G and XN = N′X. Route: a = G⁻¹gᵀGg, h = p(a), X = gh⁻¹.
  With Phase 50, G-skew nilpotents are O-conjugate iff their kernel
  profiles agree.
* **P82 (one statement over all partitions):** let l be a list of s ≥ 1
  and N in so(split n), n > 0, with kernel profile that of the very even
  partition ∪[2s, 2s]. Then no X ∈ SO carries N to PNP.

Control, exhaustive over F₃ in so(4): all 729 skew matrices. Predicted:
[2,2] is one O-orbit and two SO-orbits. [3,1] is one GL-class but two
O-orbits, which shows that P81 fails without algebraic closure.

Scope: over a general field of characteristic ≠ 2, P82 is expected to hold
but is not claimed here.
Kill: [2,2] not splitting, or [3,1] being a single O-orbit (then the
closure hypothesis is not explained by this example).

## Outcome (recorded after the run)

* **P80 held:** `sqrt_poly`. **P81 held:** `isometry_of_conj` and
  `isometry_classification`. **P82 held:** `exists_witness` and
  `very_even_splits`. Standard axioms only.
* P82 gained a hypothesis that the registration left implicit: N is
  nilpotent. A kernel profile alone does not exclude an invertible part.
* Control `so4_control.py`, exhaustive over 𝔽₃: |O| = 1152 and 81
  nilpotents. [2,2] has O-orbits [16] and SO-orbits [8, 8]. [3,1] has
  O-orbits [32, 32]. Both predictions held; the kill was not triggered.
* The control ran before the Lean proof and after the registration.
* Failed compiles: rewriting m inside its own root count, the numeral 2
  through algebraMap, a `let` unfolded by rewriting, an explicit-argument
  lemma, a guessed lemma name, and two closing associativity steps.
* Not claimed: the converse for other types, and general fields.
