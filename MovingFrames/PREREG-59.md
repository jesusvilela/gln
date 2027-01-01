# Pre-registration · phase 59: Jordan types for a fixed form

Written 2027-01-01 at e1358982f, before the proof.

K algebraically closed, 2 ≠ 0.

* **P99:** if G and G′ are invertible n × n matrices with Gᵀ = εG,
  G′ᵀ = εG′ and ε² = 1, then XᵀGX = G′ for some invertible X.
* **P100:** for *every* invertible symmetric (alternating) G, the Jordan
  types of its nilpotents are those of §58. The form is no longer chosen.

Route: A = G⁻¹G′ has AᵀG = GA; a polynomial square root a of A gives
aᵀGa = Ga² = G′.

Control: over F₁₀₁, for random G, G′ of both signs, whenever the
polynomial root can be computed in F₁₀₁ (A diagonalizable with nonzero
square eigenvalues), check aᵀGa = G′. Negative: over F₃, I₄ and
diag(1,1,1,−1) are not congruent, since their determinants differ by a
non-square.
Kill: a computed root that fails the identity.

## Outcome (recorded after the run)

* **P99 held:** `forms_congruent`. **P100 held:** `orthogonal_types`,
  `symplectic_types`. Standard axioms only; no failed compiles.
* Control `congruence_control.py`, seed 595959: a root existed in 𝔽₁₀₁ for
  242, 44 and 254 of 2000 pairs, and all gave G′. Kill not triggered.
* Deviation: the negative was run for diag(1,1) and diag(1,−1), not the
  4 × 4 forms registered, so that every X could be searched.
