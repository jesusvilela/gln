# Pre-registration · phase 57: multiplicities of Jordan blocks

Written 2027-01-01 at c7cf94bd9, before the proof.

2 ≠ 0, G invertible, NᵀG + GN = 0, N nilpotent.

* **P95:** a skew-symmetric matrix over a field with 2 ≠ 0 has even rank.
* **P96:** if G is symmetric, rank Nᵐ is even for odd m, and N has an even
  number of Jordan blocks of each even size. If G is alternating, rank Nᵐ
  is even for even m, and N has an even number of blocks of each odd size.

Route: G Nᵐ is skew for those m, and the number of blocks of size d is
rank Nᵈ⁻¹ − 2 rank Nᵈ + rank Nᵈ⁺¹.

Control, exhaustive over F₃: so(3), so(4) for a split and a non-split
form, so(5) and sp(4). Predicted types: so(3) {[3],[1³]}; so(5)
{[5],[3,1,1],[2,2,1],[1⁵]}; sp(4) {[4],[2,2],[2,1,1],[1⁴]}; so(4) split
{[3,1],[2,2],[1⁴]}, non-split the same without [2,2].

Not claimed: that every allowed partition occurs (the converse).
Kill: a forbidden type.

## Outcome (recorded after the run)

* **P95 held:** `even_rank_of_skew`. **P96 held:** `even_rank_pow`,
  `orthogonal_multiplicity`, `symplectic_multiplicity`. Standard axioms
  only.
* Control `types_control.py`, exhaustive over 𝔽₃: 9, 81, 81, 6561 and 6561
  nilpotents, with exactly the predicted types. Kill not triggered.
* Failed compile: one redundant rewrite.
