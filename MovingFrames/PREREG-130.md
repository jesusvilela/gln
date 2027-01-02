# Pre-registration · phase 130: the inert square law in every ℤ[√d] (proof)

Written 2027-01-02 at 1115beb92, before any Lean is written. The archive
proves the square law only in ℤ[i] (§78, §114–§115). §126–§129 used it
in ℤ[√−2] unproved.

* **P212:** `Phase130.lean` proves `frob_star`: for an odd prime p, d ∈ ℤ
  with (d mod p)^{(p−1)/2} = −1, any commutative ring A of characteristic
  p, and any ring hom φ : ℤ[√d] → A, φ(x̄) = φ(x)^p.
* **P213:** `square_law_inert_sqrtd`: with the same hypotheses, g ∈ ℤ[√d],
  ℓ = g·ḡ ∈ ℤ and φ(g) a unit, (φ(ḡ)·φ(g)⁻¹)^{(p+1)/2} = φ(ℓ)^{(p−1)/2}.
  The right side is the image of the Legendre symbol (ℓ/p). This holds for
  every d at once, including −1, −2 and −5, and in rings with class number
  > 1.
* Budget: at most 6 failed compiles. Partial outcome if only the monoid
  step is proved.

Kill: budget exhausted.

## Outcome (recorded after the proof)

* **P212 held:** `frob_star`, standard axioms.
* **P213 held:** `square_law_inert_sqrtd`, standard axioms.
* 3 failed compiles: a `simpa` closing to `True`; two rewrite-chain
  orientations.
