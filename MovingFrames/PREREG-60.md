# Pre-registration · phase 60: the orbit theorem in one statement

Written 2027-01-01 at b9103ecb2, before the proof.

§59 assembled the orbit description in words. This cycle states it in
Lean with Mathlib's `Nat.Partition` and none of this programme's
definitions. Say N has type p when dim ker Nᵐ = Σ_{q ∈ p} min(m, q) for
all m.

* **P101:** K algebraically closed, 2 ≠ 0, G invertible and symmetric.
  (a) every nilpotent G-skew N has exactly one type, and its even parts
  have even multiplicity; (b) every such partition is the type of some N;
  (c) N and N′ are O(G)-conjugate iff their types are equal. The same for
  alternating G, odd parts and Sp(G).
* **P102:** over any field with 2 ≠ 0, for symmetric G, every isometry
  commuting with N has determinant 1 iff all parts of its type are even.

Control: none new. These restate §51, 52, 54, 55, 57, 58 and 59, whose
controls apply. A small script checks that the type formula and the
partition determine each other for n ≤ 12.
Kill: two partitions of n with the same sums Σ min(m, q).

## Outcome (recorded after the run)

* **P101 held:** `orthogonal_orbits`, `symplectic_orbits`. **P102 held:**
  `det_one_iff_even_parts`. Standard axioms only.
* Control `partition_control.py`: 272 partitions of n ≤ 12 are
  distinguished. Kill not triggered.
* Failed compile: one, from missing lemma names and a dependent rewrite.
