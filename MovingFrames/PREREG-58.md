# Pre-registration · phase 58: every allowed partition occurs

Written 2027-01-01 at 9a899adb4, before the proof.

* **P97:** let K be a field with 2 ≠ 0 and len a finite list of block
  sizes with sum n. There are an invertible symmetric n × n matrix G and a
  nilpotent N with NᵀG + GN = 0 and Jordan blocks len, if and only if each
  even nonzero size occurs an even number of times.
* **P98:** the same for alternating G and odd sizes.

Construction: an involution τ of the blocks preserving size, with signs
s_i; G(e_{i,a}, e_{τi,b}) = s_i(−1)^a when a + b + 1 = len i, else 0. Then
G² = ±1. The direct part needs no hypothesis on 2.

Control: for every partition of n ≤ 9, build G and N with integer entries
when the multiplicities allow it and check symmetry, skewness, G² = ±1 and
the Jordan type over F₁₀₁. Predicted: all pass.

Not claimed: which partitions occur for a *given* G. The form is chosen to
fit, and over a field that is not closed this matters, as §57 shows.
Kill: an allowed partition where the construction fails.

## Outcome (recorded after the run)

* **P97 held:** `orthogonal_type_iff`. **P98 held:** `symplectic_type_iff`.
  Standard axioms only.
* Control `construct_control.py`: 46 orthogonal and 28 symplectic
  partitions of n ≤ 9 realized, all that parity allows. Kill not triggered.
* Failed compiles: two, all mechanical
  (dependent rewrites, deprecated `if_pos`, an unused hypothesis).
