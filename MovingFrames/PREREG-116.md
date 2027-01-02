# Pre-registration · phase 116: non-squares give unit order 4 (proof)

Written 2027-01-02 at 25afc4687, before any Lean is written. This
combines §106 (least depth ρ/gcd(ρ, 4)) with §115 (squareness ⟺ (ℓ/p)).

* **P190 (a):** in any field, if 4 ∣ n, zⁿ = 1 and z^{n/2} ≠ 1, then
  gcd(orderOf z, 4) = 4.
* **P190 (b):** for inert p (p ≡ 3 mod 4, p ≠ ℓ, ℓ ≡ 1 mod 4 prime,
  gḡ = ℓ) with p not a square mod ℓ: in ℤ[i]/p, made a field,
  gcd(ρ, 4) = 4 for ρ = orderOf(ḡ/g). So by `coll_least` the unit at the
  first collision has order 4, and the depth is ρ/4.
* **Stretch:** the split analogue mod π.
* Budget: at most 8 failed compiles.

Kill: budget exhausted without (a) and (b).
