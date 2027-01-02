# Pre-registration · phase 158: step or slope? (prediction)

Written 2027-01-02 at 128081fd2, before any d > 1.16·10⁸ with class
numbers. §157 found a step among primes (v₃ ≥ 2 equal to v₃ = 1). Model:
c = α + β(ω − 1) + δ₁[v₃ = 1] + δ₂[v₃ ≥ 2]
([eisenstein_beta.py](eisenstein_beta.py), categorical model). Fresh range:
all squarefree d ≡ 5 mod 8, 3 ∤ d, 1.16·10⁸ < d ≤ 1.24·10⁸.

* **P266 (step):** δ₂ − δ₁ is within 2 SE of 0 *and* more than 3 SE below δ₁.
* **P267 (slope):** δ₂ − δ₁ is within 2 SE of δ₁.
* If neither holds, or both do, it is inconclusive.

## Outcome (recorded after the run)

* **P266 failed:** δ₂ − δ₁ = 0.0863 ± 0.0417 (2.07 SE from 0; 1.5 SE below δ₁ = 0.150).
* **P267 held.**
* Disclosure: the categorical fit on the §154 data (δ₂ − δ₁ = 0.140 ± 0.043)
  was printed in the same command that wrote this file, before the commit.
  It is old data, not the test.
