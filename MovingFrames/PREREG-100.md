# Pre-registration · phase 100: explaining the unit order (derived, then checked)

Written 2027-01-02 at d21fed998, before the check.
Derivation: z lies in a cyclic group G of order 4B (F_p^× split,
norm-one group inert), and μ₄ is its subgroup of order 4. The least k with
z^k ∈ μ₄ is ρ/gcd(ρ, 4). So **ρ/r = gcd(ρ, 4)**, and
v₂(ρ) = v₂(4B) − s, where s = the largest j ≤ v₂(4B) with z a 2^j-th
power in G.

* **P168:** ρ/r = gcd(ρ, 4) for every p < 10⁶ (ℓ = 5), with ρ computed
  directly as the order of z.
* **P169:** in the §99 class (9, 1), i.e. p ≡ 9 mod 16 and p ≡ 1 mod 5,
  where ρ/r is never 4, z is always a fourth power in F_p. This is read
  off the derivation and checked directly.

Kill: any exception.

## Outcome (recorded after the run)

* **P168 held:** 0 exceptions in 78,496 primes.
* **P169 held:** 2,447 of 2,447.
