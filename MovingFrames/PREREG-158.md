# Pre-registration · phase 158: step or slope? (prediction)

Written 2027-01-02 at 128081fd2, before any d > 1.16·10⁸ with class
numbers. §157 found a step among primes (v₃ ≥ 2 equal to v₃ = 1). Model:
c = α + β(ω − 1) + δ₁[v₃ = 1] + δ₂[v₃ ≥ 2]
([eisenstein_beta.py](eisenstein_beta.py), categorical model). Fresh range:
all squarefree d ≡ 5 mod 8, 3 ∤ d, 1.16·10⁸ < d ≤ 1.24·10⁸.

* **P266 (step):** δ₂ − δ₁ is within 2 SE of 0 *and* more than 3 SE below δ₁.
* **P267 (slope):** δ₂ − δ₁ is within 2 SE of δ₁.
* If neither holds, or both do, it is inconclusive.
