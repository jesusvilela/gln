# Pre-registration · phase 145: the index-3 cube rule in Lean (proof)

Written 2027-01-02 at cb7db4821, before any Lean for it. §140–§141 used
the exact rule: if ε = ±η³ with η = x/2 a unit of O_K, then u is a cube in
G. Stated without half-integers: for x ∈ ℤ[√d] with x·x̄ = 4σ, σ^k = 1 and
x^{3k} = 8^k·u (k = 2 for norm −1, η^6 = ε² = u; k = 1 for norm +1, with
σ = 1), and 3 | p ∓ 1, the target is φ(u)^{(p∓1)/3} = 1.

* **P241:** `Phase145.lean` proves `cube_index_inert` and `cube_index_split`
  with standard axioms. Budget: at most 6 failed compiles.
* **P242 (exact; run right after this file was written, before it was committed):** the hypotheses hold for the 17 index-3 d ≤ 200 with
  explicit x, k, σ ([cube_witness.py](cube_witness.py)): 17 of 17.

## Outcome (recorded after the proof and the check)

* **P241 held:** both theorems, standard axioms, 2 failed compiles (a rewrite
  form, the unit lemma not imported, missing cancel instances; then the
  form of 4 as a unit).
* **P242 held:** 17 of 17 witnesses.
