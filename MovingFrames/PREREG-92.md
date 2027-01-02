# Pre-registration · phase 92: reducing the quartic law to a reciprocity statement (derived, then checked)

Written 2027-01-01 after §91, before the check.

Derivation (on paper). Take p ≡ 1 mod 16 with (ℓ/p) = 1, π = a+bi | p,
and i ≡ −a·b⁻¹ mod π. Modulo π, r_ℓ(p) | B/4 says z^{(p−1)/16} ∈ μ₄,
i.e. z^{(p−1)/4} = 1: z is a fourth power in F_p. Since z = g²/ℓ and ℓ is
a square mod p, this holds iff (g mod π / p)₂ = (ℓ/p)₄, where
(ℓ/p)₄ = ℓ^{(p−1)/4} mod p ∈ {±1}. The step from π to p is assumed
(as in §74/§78).

* **P157:** for every ℓ among the twelve split primes of §90/§91 and every
  prime p < 2·10⁶ with p ≡ 1 mod 16 and (ℓ/p) = 1, the collision test at
  B/4 agrees with (g mod π / p)₂ = (ℓ/p)₄.
* Consequence, if P157 holds: on this branch the §91 law is equivalent to
  (g mod π / p)₂ · (ℓ/p)₄ = (p/ℓ)₄. This is a Burde-type rational quartic
  reciprocity statement, and it stays unproved here.

Kill: any disagreement (the derivation would be wrong).

## Outcome (recorded after the run)

* **P157 held:** 0 disagreements in 111,140 cases.
* Not done: matching to Burde's law, and the inert branch p ≡ 15 mod 16.
