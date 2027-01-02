# The quartic law: a paper proof from Gauss's quartic reciprocity

Status: **derived on paper, not formalised**, except for the two
reductions: `quartic_inert` (Phase 94) and `quartic_split` (Phase 95) are
Lean theorems. Only quartic reciprocity itself is taken on trust. It uses Gauss's quartic
reciprocity law (Eisenstein's form) as a black box, and the step from π to
p in the split case is `lift_pi_gen` (Phase 78), now used inside
`quartic_split`. Each reduction
step was checked numerically (§92, §93).

**Theorem.** Let ℓ = g·ḡ be a prime with ℓ ≡ 1 mod 4, and p ≠ ℓ an odd
prime with p ≡ ε mod 4. Put B = (p − ε)/4 and suppose 4 | B, i.e.
16 | p − ε. Then g and ḡ collide mod p at depth B/4 (r_ℓ(p) | B/4) iff εp
is a fourth power mod ℓ.

For ℓ = 5 this says r(p) | B/4 iff p ≡ ±1 mod 80.

**Tools.**
* (α/β)₄ ∈ {±1, ±i} is the quartic residue symbol:
  (α/β)₄ ≡ α^{(Nβ−1)/4} mod β.
* A prime of ℤ[i] is *primary* if it is ≡ 1 mod (2+2i). Every odd prime
  has exactly one primary associate.
* **Quartic reciprocity:** for distinct primary primes α and β,
  (α/β)₄ = (β/α)₄ · (−1)^{((Nα−1)/4)·((Nβ−1)/4)}.

Replace g by its primary associate g₀. Then ḡ₀ is the primary associate
of ḡ, and z = g/ḡ changes only by a unit, which does not affect
collisions.

**Split case (ε = +1, 16 | p − 1).** Write p = π·π̄ and let π₀ be primary.
A collision mod p at depth j is equivalent to one mod π (Phase 78's
`lift_pi_gen`). Mod π we are in F_p, and the collision says z^j ∈ μ₄. So
z^{B/4} ∈ μ₄ iff z^{(p−1)/4} = 1, iff z is a fourth power in F_p, iff
(g₀/π₀)₄ = (ḡ₀/π₀)₄. The reciprocity sign is +1 because (p − 1)/4 is
even, so the condition becomes (π₀/g₀)₄ = (π₀/ḡ₀)₄. Complex conjugation
gives (π₀/ḡ₀)₄ = conj((π̄₀/g₀)₄) = (π̄₀/g₀)₄⁻¹. So the condition is
(π₀π̄₀/g₀)₄ = (p/g₀)₄ = 1. Since ℤ[i]/g₀ ≅ F_ℓ, that says p is a fourth
power mod ℓ.

**Inert case (ε = −1, 16 | p + 1).** Here ℤ[i]/p = F_{p²}, and Frobenius
is conjugation (`frob_three`, Phase 79). So z = g^{1−p} lies in the
cyclic group U of norm-one elements, which has order p + 1 and contains
μ₄. The collision says z^{(p+1)/4} = 1, i.e. z ∈ U⁴. The map
x ↦ x^{1−p} sends F_{p²}^× onto U with kernel F_p^×, and
F_p^× = (F_{p²}^×)^{p+1} consists of fourth powers. So z ∈ U⁴ iff g is a
fourth power in F_{p²}, iff (g₀/p)₄ = 1. Now −p is primary with norm p².
The sign is +1 because (p² − 1)/4 is even, so
(g₀/−p)₄ = (−p/g₀)₄. That equals 1 iff −p is a fourth power mod ℓ.

**Extension (§101).** The same argument works when only 8 | p − ε. In the
split case, (−1/π)₄ = (−1)^{(p−1)/4} = 1 and the sign exponent
(p − 1)/4 is even. In the inert case, 8 | p + 1 still puts F_p^× inside the
fourth powers, and (i/p)₄ = 1. So z is a fourth power in its cyclic group
of order 4B iff εp is a fourth power mod ℓ. This was checked in 470,647
cases with no exception (`quartic_eight.py`).

**B odd (§102).** For p ≡ ±3 mod 8 the unit factors no longer vanish:
(−1/π)₄ = −1 when p ≡ 5 mod 8, and (ε/p)₄ = ε² when p ≡ 3 mod 8. Writing
g = ε_g·g₀, ε_g² = (−1)^b for g = a+bi. So, if (ℓ/p) = 1, z is a fourth
power in G iff (εp)^{(ℓ−1)/4} ≡ (−1)^b mod ℓ. This was checked in 235,643
cases with no exception (`quartic_odd.py`); replacing (−1)^b by 1 fails
exactly when b is odd.

**Remark.** No hypothesis (ℓ/p) = 1 is needed. If (ℓ/p) = −1, then z
is not a square (§78), and εp is not even a square mod ℓ, by quadratic
reciprocity. Numerically, 124,414 cases with p < 5·10⁵ across twelve ℓ,
with no filter, gave no exception.

**Literature.** Quartic reciprocity is classical (Gauss, Eisenstein);
see [Wikipedia](https://en.wikipedia.org/wiki/Quartic_reciprocity). The
statement proved here is close to Burde's rational quartic reciprocity
([Lemmermeyer, arXiv 1310.6591](https://arxiv.org/pdf/1310.6591)) and is
very likely known. No novelty is claimed.
