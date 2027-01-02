# Pre-registration · phase 53: ray characters extended by zero

Written 2027-01-01 at 71bd845f3, before the proof.

Finding 2 of the review was answered in §32 by restricting `idealLabel_mul`
to ideals coprime to M. §23 names the right object, the character extended
by zero, but it was never built, and §24 still takes its hypotheses on
twists by the non-multiplicative convention.

* **P87:** for χ : Ray M →* ℂˣ, let χ̃(I) = χ(label I) if I is coprime to
  (M), else 0. Then χ̃(IJ) = χ̃(I)χ̃(J) for *all* ideals, χ̃(1) = 1, and
  χ̃(0) = 0 when M is not a unit.
* **P88:** "coprime" can be stated as IsCoprime I (M), independently of
  generators.
* **P89:** `ray_factor` and `ray_count` hold with the twists taken by χ̃.

Control: M = 3, 7, 11 (inert, cyclic label groups of order 2, 12, 30),
characters valued in a finite field containing the roots of unity.
Predicted: χ̃ is multiplicative on all pairs of ideals tested, and
a_n = Σ_{N(I)=n} χ̃(I) is a multiplicative function of n. The old
convention fails both for some χ at each M.

Scope: this fixes the object in the hypothesis. It does not derive any
SameTail comparison, construct idele-class characters, or prove anything
about Hecke L-functions.
Kill: a multiplicativity failure for χ̃.

## Outcome (recorded after the run)

* **P87 held:** `rayChar`, `rayChar_zero`. **P88 held:**
  `isUnit_generator_iff`. **P89 held:** `rayChar_factor`,
  `rayChar_count`. Standard axioms only.
* Control `hecke_control.py`, exact in F₃, F₁₃, F₃₁: all 2, 12 and 30
  extended characters are multiplicative on the 105² pairs of ideals of
  norm ≤ 130, with a_n multiplicative for n ≤ 5M². The old convention
  fails both for 1, 11 and 29 characters: every one but the trivial.
  Kill not triggered.
* Failed compile: a cancellation instance missing on Ray M, and an
  untyped `if` in two `change` steps.
