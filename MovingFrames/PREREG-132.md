# Pre-registration · phase 132: the square law for ℤ[ω] via ℤ[√−3] (proof)

Written 2027-01-02 at e0a2acc10, before any Lean is written.

For g = a + bω ∈ ℤ[ω], h = 2g = (2a − b) + b√−3 lies in ℤ[√−3], with
h̄/h = ḡ/g and h·h̄ = 4ℓ. This identification is stated, not formalised.

* **P216:** `Phase132.lean` proves, for an odd prime p, any commutative ring A
  of characteristic p, any φ : ℤ[√−3] → A, and h with h·h̄ = 4ℓ and φ(ℓ) a
  unit:
  `square_law_eisenstein_split` ((−3 mod p)^{(p−1)/2} = 1):
  (φ(h̄)/φ(h))^{(p−1)/2} = φ(ℓ)^{(p−1)/2};
  `square_law_eisenstein_inert` ((−3 mod p)^{(p−1)/2} = −1):
  (φ(h̄)/φ(h))^{(p+1)/2} = φ(ℓ)^{(p−1)/2}.
* Budget: at most 5 failed compiles.

Kill: budget exhausted.

## Outcome (recorded after the proof)

* **P216 held:** `square_law_eisenstein_split`, `square_law_eisenstein_inert`
  (with `two_unit`, `four_mul_pow`), standard axioms.
* 1 failed compile (an equation orientation, a cast after `simpa`, a
  non-existent lemma name; fixed together).
* The identification h = 2g: checked numerically (h̄·g = h·ḡ and
  h·h̄ = 4ℓ) for all 1,681 pairs |a|, |b| ≤ 20; not formalised.
