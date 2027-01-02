# Pre-registration · phase 131: the split square law in every ℤ[√d] (proof)

Written 2027-01-02 at ab5118ec9, before any Lean is written. §130 covers
inert primes only.

* **P214:** `Phase131.lean` proves `frob_trivial`: for an odd prime p and
  (d mod p)^{(p−1)/2} = 1, any ring hom φ from ℤ[√d] to a commutative
  ring of characteristic p satisfies φ(x)^p = φ(x).
* **P215:** `square_law_split_sqrtd`: with those hypotheses, g·ḡ = ℓ ∈ ℤ
  and φ(ℓ) a unit, (φ(ḡ)·φ(g)⁻¹)^{(p−1)/2} = φ(ℓ)^{(p−1)/2}.
* Budget: at most 6 failed compiles.

Kill: budget exhausted.

## Outcome (recorded after the proof)

* **P214 held:** `frob_trivial`, standard axioms.
* **P215 held:** `square_law_split_sqrtd`, standard axioms.
* 2 failed compiles: a non-existent lemma name and an `rfl` pattern on a
  non-variable; then a rewrite order.
