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
