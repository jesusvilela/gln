# The collision depth of Gaussian ray labels

For the same questions in ℤ[ω], ℤ[√−2] and ℤ[√2], see [RINGS.md](RINGS.md).

A standalone summary of phases 21–24 and 63–183. Every statement marked
**proved** is a Lean theorem checked with only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Statements marked
**measured** are computations, not proofs, and **conjectural** marks a
heuristic prediction.

## The question

Fix an integer M prime to 5. Label each ideal of ℤ[i] prime to M by its
class in the ray group (ℤ[i]/M)^× / {±1, ±i}. The two primes above 5 are
(2+i) and (2−i). The **collision depth** r(M) is the least j ≥ 1 at which
(2+i)^j and (2−i)^j receive the same label. Up to depth r(M) − 1 the
labels tell the ideals of norm 5^j apart.

In the literature's terms, r(p) is the rank of apparition of p in the
Lucas sequence U(4, 5), whose roots are 2 ± i, taken modulo the units. More
generally, for a split prime ℓ = gḡ, r_ℓ(p) is the order of g/ḡ in
(ℤ[i]/p)^×/{±1, ±i}. Write (2+i)^j = a_j + b_j·i, and B = (p ∓ 1)/4 for
a prime p ≡ ±1 mod 4.

## What is proved

**Collisions and orders**

| Statement | Lean |
|---|---|
| Labels agree at depth j iff M divides 2a_j, 2b_j, a_j+b_j or a_j−b_j | [`collide_iff`](Phase64.lean) |
| Labels agree at depth j iff r(M) divides j | [`collide_order`](Phase66.lean) |

**Bounds**

| Statement | Lean |
|---|---|
| Lower bound: if 4·5^B < M², then r(M) > B | [`ray_sep`](Phase24.lean), [`order_gt`](Phase66.lean) |
| The lower bound is attained for moduli of every size, and exactly by the M dividing 2a, 2b, a+b or a−b at j = B+1 | [`sharp_unbounded`](Phase63.lean), [`tight_iff`](Phase64.lean) |
| Upper bound at primes: r(p) divides B (p ≠ 5) | [`order_dvd_prime`](Phase66.lean), [`order_dvd_prime_one`](Phase67.lean) |
| The same upper bound for every split ℓ (any g when p ≡ 3 mod 4) | [`gen_bound_three`, `gen_bound_one`](Phase79.lean) |

**How r is put together**

| Statement | Lean |
|---|---|
| Coprime moduli: r(MN) = lcm(r(M), r(N)) · ord(u_M/u_N), where u_M, u_N are the local units at depth lcm (M, N ≥ 3) | [`order_mul`](Phase68.lean), [`order_mul_exact`](Phase76.lean) |
| Step law: r(p^k) divides r(p^(k+1)), which divides p·r(p^k) (k ≥ 1) | [`order_prime_pow`](Phase69.lean), [`order_step`](Phase71.lean) |
| After one factor p, every later step has factor p: if r(p²) = p·r(p), then r(p^(k+1)) = p^k·r(p) | [`all_steps`](Phase72.lean) |
| r(p²) = r(p) iff p² divides 2a, 2b, a+b or a−b at depth B | [`exceptional_iff_three`, `exceptional_iff_one`](Phase70.lean) |
| The same criterion for every split ℓ, without orders: a collision mod p² at a depth 0 < B < p where p collides makes the collision depths mod p and p² coincide | [`gen_exceptional_iff`](Phase81.lean) |
| r(463) = r(463²) = 116, and r(463^(k+2)) = 463^k·116 for all k | [`exceptional_463`](Phase69.lean), [`depth_463`](Phase72.lean) |

**The square and quartic laws**

| Statement | Lean |
|---|---|
| Square law: if 2 divides B, then r(p) divides B/2 iff p ≡ ±1 mod 5 | [`square_law_seven`, `square_law_one`](Phase74.lean) |
| z is a square in its group iff p is a square mod ℓ, at every odd p ≠ ℓ | [`square_all_inert`, `square_all_split`](Phase115.lean) |
| If p is not a square mod ℓ, gcd(ρ, 4) = 4: the unit at the first collision has order 4 | [`unit_four_inert`, `unit_four_split`](Phase116.lean) |
| The other rows of the unit-order table, given the fourth-power bit | [`gcd_two_of_square`, `gcd_four_of_square_even`, `gcd_one_of_fourth`](Phase117.lean) |
| At every inert p, z is a fourth power iff g^((p²−1)/4) = 1 mod p | [`quartic_inert_all`](Phase121.lean) |
| At every split p, z is a fourth power iff g^((p−1)/2) = ℓ^((p−1)/4) mod π | [`quartic_split_all`](Phase122.lean) |
| In any ℤ[√d], at inert p: Frobenius is conjugation, and (ḡ/g)^((p+1)/2) = ℓ^((p−1)/2) | [`frob_star`, `square_law_inert_sqrtd`](Phase130.lean) |
| In any ℤ[√d], at split p: Frobenius is trivial, and (ḡ/g)^((p−1)/2) = ℓ^((p−1)/2) | [`frob_trivial`, `square_law_split_sqrtd`](Phase131.lean) |
| ℤ[ω] via h = 2g ∈ ℤ[√−3]: the square law at split and inert p | [`square_law_eisenstein_split`, `square_law_eisenstein_inert`](Phase132.lean) |
| In ℤ[√d]: a norm −1 unit squared is a non-square at inert p, a square at split p | [`unit_sq_inert`, `unit_sq_split`](Phase135.lean) |
| In ℤ[√d], a norm-one unit's square class is ((2 + tr u)/p) | [`unit_sq_class_split`, `unit_sq_class_inert`](Phase138.lean) |
| Unit index 3 makes u a cube: x^{3k} = 8^k u, x x̄ = 4σ ⇒ φ(u)^{(p∓1)/3} = 1 | [`cube_index_inert`, `cube_index_split`](Phase145.lean) |
| For every split ℓ = gḡ: if 2 divides B, then r_ℓ(p) divides B/2 iff ℓ is a square mod p | [`gen_square_law_seven`, `gen_square_law_one`](Phase78.lean) (restated, redundantly, in [Phase114](Phase114.lean)) |
| Quartic reduction, inert: at p ≡ 15 mod 16, r_ℓ(p) ∣ B/4 iff g^{(p²−1)/4} ≡ 1 mod p | [`quartic_inert`](Phase94.lean) |
| Quartic reduction, split: at p ≡ 1 mod 16, r_ℓ(p) ∣ B/4 iff g^{(p−1)/4} ≡ ḡ^{(p−1)/4} mod π | [`quartic_split`](Phase95.lean) |

The quartic reductions plus Gauss's quartic reciprocity, which is classical
but not in Mathlib, give the **quartic law**: if 4 | B, then r_ℓ(p) | B/4
iff εp is a fourth power mod ℓ, where p ≡ ε mod 4. For ℓ = 5 it reads:
iff p ≡ ±1 mod 80. The paper proof is [QUARTIC_LAW.md](QUARTIC_LAW.md). It extends to 8 | p − ε,
as "z is a fourth power in its cyclic group" (§101). When B is odd the
same holds with the sign (−1)^b for g = a+bi (§102), so the fourth-power
bit is determined for every p at which z is a square.

Together: r(M) is fixed by the depths at the primes dividing M, by whether
each prime is exceptional (r(p²) = r(p)), and by the local units that fix
the factor 1, 2 or 4 between coprime parts. At a prime, r(p) lies between
about log₅ p and B, and the square and quartic laws say exactly when r(p) | B/2 and
r(p) | B/4.

## What is measured

* **463 is the only odd prime below 4·10⁹, other than 5, with
  r(p²) = r(p)**, equivalently the only Lucas–Wieferich prime of U(4, 5)
  there (proved equivalence, §85). [wss_search.c](wss_search.c) covers 189,961,810 primes
  and runs the proved criterion of Phase 70; only the C program itself is
  unverified. It agrees with an independent Python search below 10⁶
  ([power_control.py](power_control.py)).
* **Other split primes have their own 463s** (§80,
  [wss_split.py](wss_split.py)). Below 10⁷: 73 for ℓ = 13, 313 for
  ℓ = 17, none for ℓ = 29, 41, 223919 and 4242247 for ℓ = 37, and 3, 7, 11
  and 31247 for ℓ = 41. That is 9 in total against 12.5 expected under the
  1/p heuristic. On six held-out ℓ (53 to 101) there were 15 against
  15.2 expected (§82). Between 10⁷ and 10⁹ there are three more: 12021953
  (ℓ = 13), 74284513 (ℓ = 53) and 256205471 (ℓ = 89), against 2.8
  expected (§87). Up to 4·10⁹ two more: 1585544039 (ℓ = 41) and
  1760321471 (ℓ = 53); 29 in all against 31.1 expected (§88).
* **How often the upper bound is attained.** A random-element model
  undercounts by 1.7%. The square law accounts for the gap: with it, the
  model fits to 0.1% ([bound_density.py](bound_density.py)).
* **The density constant** (*conjectural*). The proportion of primes with
  r(p) = B should be (29/19)·A ≈ 0.570775, where A is Artin's constant;
  below 5·10⁶ it is 0.570866 ([density_constant.py](density_constant.py)).
  For a general split ℓ the formula is
  C_ℓ = A·(1 + ℓ(ℓ−1)/(2(ℓ² − ℓ − 1))). It matches to 0.33% for
  ℓ = 13, 17, 29 and 37, and to 0.22% on six held-out ℓ from 53 to
  101 (§86); it tends to 1.5·A ([split_primes.py](split_primes.py)).
  No congruence forces z to be a q-th power for q = 3, 7 or 11.
* **The quartic law, empirically** (§89–§91). It was found post hoc,
  after a pre-registered model of the index k = B/r(p) failed (§89). It
  then held with no exceptions on held-out primes and on ten held-out ℓ,
  about 3.7·10⁵ cases in all. With both the square and quartic bits fixed,
  the index distribution fits every k ≤ 12
  ([index_dist.py](index_dist.py)). The next bit, eighth powers, looks
  random: there is no dependence on p mod 800 across 93,559 primes
  ([octic_classes.py](octic_classes.py), §96), nor on the representations
  p = c² + d² or x² + 2y² (§104).
* **Unit order** (*measured*, §99). ρ(p)/r(p), the order of the unit at
  depth r(p), is fixed by (p mod 16, p mod 5) in 28 of 32 classes, with no
  exception in 236,316 held-out primes. The four mixed classes are those
  where the next 2-adic bit is free. Explained by ρ/r = gcd(ρ, 4), a
  fact proved in Lean for any field (`coll_least`, §106; checked in all
  primes below 10⁶, §100). With the square and quartic laws this predicts
  ρ/r for every ℓ wherever the 2-adic position is fixed: 825,099 cases, no
  exceptions (§103). The remaining cases fit independent fair higher bits
  (χ² p ≈ 0.95, §105).
* **Maximal depth, re-tested** (*measured*, §107–§110). This is the
  density constant C_ℓ above, rediscovered in §108 (§118 records the
  duplication). It held on further held-out ranges up to 6·10⁷, also branch
  by branch: each branch (B odd; B even with (ℓ/p) = ∓1) fits on held-out
  ranges (§109–§110), and with 2.3 million primes, ℓ = 13 and 17 also
  reject the uncorrected constant.
* **Two ℓ at once** (*measured*, §119–§120). Maximal depth for both 2+i and
  2+3i occurs at 0.37699 of primes below 2·10⁷, against a joint model's
  0.37667 (+0.74 SE). Independence is off by +131 SE. Two held-out pairs
  also fit (+0.94, +0.91 SE; §120).
* **Average depth** (*measured*, §111–§112). E[r/B] fits a Stephens-type
  constant once ℓ | B is entangled with both the square law and the
  quartic law (εp ≡ 1 mod ℓ is a fourth power). The model without the
  quartic entanglement was killed at +4.9 SE for ℓ = 5. The cube bit shows
  no analogous law (§113, which repeats the q = 3 finding above).
* **The cubic analogue** (*measured*, §123–§124). In ℤ[ω], which contains
  ζ₃, z = ḡ/g obeys an exact cubic law: z^((p−ε)/3) = ω^j with
  j = m·(p−ε)/3 − ε·k, where m is the unit twist of g and k the cubic
  character of εp mod ℓ. 0 exceptions in 6.19 million held-out cases. This
  is what cubic reciprocity predicts, and it explains §113's missing cubic
  law in ℤ[i]. The maximal-depth density in ℤ[ω] fits an a-priori model
  entangling both laws (within 0.7 SE for ℓ = 7 to 37; the unentangled
  model is off by 17 SE at ℓ = 7; §125). In ℤ[√−2] (units ±1) only the
  square law appears and the same recipe fits five ℓ within 0.7 SE (§126).
  Lucas–Wieferich counts in both rings fit the 1/p heuristic: 38 found
  below 10⁸ for twenty g against 46.1 expected (§127). Mean depth in both
  rings fits a parameter-free model (z uniform given the laws) within
  0.63 SE for six g (§128), and the whole index distribution fits
  (χ² p = 0.988, 0.978; §129). In ℤ[√2], with infinitely many units, depth
  modulo the unit image H_p fits the same model with |H_p| computed per
  prime: ten comparisons within 1.23 SE (§133). A closed-form constant,
  (7/8)·∏_{q odd}(1 − 1/(q²(q−1))) = 0.813752 away from ℓ, fits six new g
  on 10⁷ ≤ p < 4·10⁷ within 0.69 SE (§134). ℤ[√3], with a norm +1 unit,
  reaches the same constant by a different 2-adic rule (p ≡ 1, 19 mod 24):
  six g within 0.63 SE (§136). The underlying 2-density is 1/4 in all 30
  rings ℤ[√d], squarefree d ≤ 50 (§137), and is exactly 1/4 for every
  non-square d (§138: the square class of u is ((2 + tr u)/p)). The
  3-factor is not universal: when the unit index is 3 (d = 5, 13, 21, 29,
  53, …), u is a cube at every prime (§139, §140), and the ℤ[√5] depth
  constant drops to 0.719 accordingly: six g within 1.1 SE, generic
  constant rejected by 283 SE (§141). Index 1 is the Eisenstein case:
  its share among d ≡ 5 mod 8 follows Breuer–Punch's 1/3 − 0.201/d^{1/6}
  within 1.5 SE per bin on 3·10⁵ held-out d (§146), and −1.9 SE on
  1.7·10⁶ d up to 2·10⁷ (§147; effective coefficient 0.211 ± 0.005), and
  −2.9 SE on 1.8·10⁷ d up to 2·10⁸ (§148; 0.208 ± 0.002, drifting toward 0.201).
  Primes follow their own fit 1/3 − 0.148/p^{1/6}: −0.3 SE on 2.75·10⁶
  primes (§149). The share falls steadily with ω(d): c_ω = 0.150, 0.172,
  0.227, 0.281, 0.342 for ω = 1..5 (§150; the registered ω = 1 → 2 step was
  +1.8 SE, short of 2). It tracks the count of prime factors, not their size
  (§151: d divisible by 3 is no different, −0.4 SE), and not the unit's norm
  either (§152: within ω = 2, 3, −0.6 and −1.5 SE). 3-torsion matters
  separately: d with 3 | h(−3d) are less often Eisenstein, 0.294 against
  0.319 (+7.2 SE in c, §153), with a dose-response in v₃(h(−3d)):
  0.321, 0.310, 0.298, 0.296 (§154). A joint ω + v₃ model predicts fresh
  cells (χ² 14.4 on 13), though v₃ alone nearly does as well (§155). At
  d ~ 10⁸ the two act independently: ω slope 0.037 ± 0.010 with or without
  v₃, v₃ slope 0.120 ± 0.012 (§156). Among primes 3-torsion acts as a step
  (c = 0.11, 0.22, 0.22 for v₃ = 0, 1, ≥ 2), not a slope (§157). For all d it
  is a slope: δ₂ − δ₁ = 0.086 ± 0.042 against δ₁ = 0.150 ± 0.030 (§158). The
  drop sits with the Scholz rank jump: shares 0.3225 / 0.3040 / 0.3129 for no
  3-torsion / imaginary only / real as well (§159), replicated on fresh d
  (γ_R = −0.100 ± 0.037, §160), and among primes alone (+2.2 SE, §161). Within the jump cell the prime
  share does not depend on v₃ (§162, again in §163). The effect is one case
  of a wider pattern: ε a local cube at ℓ = 3, 7 or 13 lowers the share
  (§165), and so does every nontrivial cube condition at ℓ ≤ 43, with a dose
  (§166). The effect fades with d, faster than d^{−1/6} (θ ≈ 0.195, §167),
  then, on fresh data, about like d^{−1/6} to 10⁹ (§168–§169). It masks the ω
  trend rather than explaining it (§170). Unit-Wieferich primes below 4·10⁹
  in the 30 rings: 64 against λ = 73.0, controls exact (§142). A suspected
  shortfall (§143) was retired on 1,767 fresh rings: ratio 0.979, −1.2 SE
  (§144).
* The coprime factor 1, 2 or 4 occurs 1418, 678 and 966 times over 3062
  pairs with MN < 3000 ([factor_control.py](factor_control.py)).

## Context and limits

* 463² divides U₄₆₄ for U(4, 5): 463 is a **Lucas–Wieferich prime** for
  (4, 5). For other ℓ the §80/§82 lists agree with the Lucas–Wieferich
  primes of U(2a, ℓ), except where p | b (§83). This is
  proved for p ∤ 2bℓ ([`lucas_wieferich_iff`](Phase85.lean)). 463 is not
  a Wieferich prime to base 5 or to base 2+i.
* **Heuristic count.** Each prime is exceptional with probability about
  1/p, since r(p²) = r(p) is one condition mod p², given that it holds
  mod p. Below 4·10⁹ that predicts Σ 1/p ≈ 2.66 exceptional primes; seeing
  at most one has Poisson probability 0.26 (computed after the search was
  known). Its assumption, that the Wieferich quotient is uniform, passes
  a direct χ² test at split and inert primes for ℓ = 5 and 13 (§97, §98). The heuristic
  predicts infinitely many, growing like log log x.
  Nothing here proves that.
* **Literature.** Primes of maximal rank and densities of primes with
  d | rank are established topics: Moree; Sanna; Cera Da Conceição,
  arXiv 2604.20014. The square law is a special case of Lemma 4 of the
  last paper, which gives the Kummer entanglement for norm-one elements.
  The constant (29/19)·A and the lists of exceptional primes were not
  found in what was read (abstracts, and about 40% of that paper). They
  are recorded as likely known in principle. The term Lucas–Wieferich prime
  is due to McIntosh and Roettger (2007); that paper could not be accessed.
  The quartic law follows from Gauss's quartic reciprocity and is close to
  Burde's rational quartic reciprocity, so it is very likely known. No
  novelty is claimed; see README §75, §83 and §91 for links.
* **Not proved:**
  * any formula for r(p) itself;
  * that the density of primes attaining the bound exists (a GRH-type
    statement);
  * the full step law for ℓ ≠ 5 (the §80 criterion no longer needs it:
    §81);
  * whether there are infinitely many primes like 463;
  * quartic reciprocity in Lean, the one classical input to the quartic law.

Pre-registrations with outcomes and failed attempts:
[PREREG-63](PREREG-63.md) … [PREREG-183](PREREG-183.md).
