# The collision depth of Gaussian ray labels

A standalone summary of phases 21–24 and 63–96. Every statement marked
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

**The square law**

| Statement | Lean |
|---|---|
| If 2 divides B, then r(p) divides B/2 iff p ≡ ±1 mod 5 | [`square_law_seven`, `square_law_one`](Phase74.lean) |
| Inert quartic reduction: at p ≡ 15 mod 16, r_ℓ(p) ∣ (p+1)/16 iff g^{(p²−1)/4} ≡ 1 mod p | [`quartic_inert`](Phase94.lean) |
| Split quartic reduction: at p ≡ 1 mod 16, r_ℓ(p) ∣ (p−1)/16 iff g^{(p−1)/4} ≡ ḡ^{(p−1)/4} mod π | [`quartic_split`](Phase95.lean) |
| For every split ℓ = gḡ: if 2 divides B, then r_ℓ(p) divides B/2 iff ℓ is a square mod p | [`gen_square_law_seven`, `gen_square_law_one`](Phase78.lean) |

Together: r(M) is fixed by the depths at the primes dividing M, by whether
each prime is exceptional (r(p²) = r(p)), and by the local units that fix
the factor 1, 2 or 4 between coprime parts. At a prime, r(p) lies between
about log₅ p and B, and the square law says exactly when r(p) | B/2.

## What is measured

* **463 is the only odd prime below 4·10⁹, other than 5, with
  r(p²) = r(p).** [wss_search.c](wss_search.c) covers 189,961,810 primes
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
* **Quartic law** (*measured*, §89–§91; *derived on paper from Gauss's
  quartic reciprocity*, [QUARTIC_LAW.md](QUARTIC_LAW.md), §93). If
  4 | B (the hypothesis (ℓ/p) = 1 turns out unnecessary), then
  r_ℓ(p) | B/4 iff εp is a fourth power mod ℓ, where p ≡ ε mod 4. There
  were no exceptions in about 3.7·10⁵ cases across twelve ℓ. For ℓ = 5 this
  reads: iff p ≡ ±1 mod 80. It was found post hoc, after a pre-registered
  model failed (§89), then held on held-out primes and held-out ℓ. It is
  likely a consequence of Burde-type rational quartic reciprocity. For
  p ≡ 1 mod 16 it reduces (derived, checked in 111,140 cases, §92) to
  (g mod π / p)₂ · (ℓ/p)₄ = (p/ℓ)₄. Eighth
  powers look random: no dependence on p mod 800 across 93,559 primes
  (§96).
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
  known). The heuristic predicts infinitely many, growing like log log x.
  Nothing here proves that.
* **Literature.** Primes of maximal rank and densities of primes with
  d | rank are established topics: Moree; Sanna; Cera Da Conceição,
  arXiv 2604.20014. The square law is a special case of Lemma 4 of the
  last paper, which gives the Kummer entanglement for norm-one elements.
  The constant (29/19)·A and the lists of exceptional primes were not
  found in what was read (abstracts, and about 40% of that paper). They
  are recorded as likely known in principle. No novelty is claimed; see
  README §75 for links.
* **Not proved:**
  * any formula for r(p) itself;
  * that the density of primes attaining the bound exists (a GRH-type
    statement);
  * the full step law for ℓ ≠ 5 (the §80 criterion no longer needs it:
    §81);
  * whether there are infinitely many primes like 463.

Pre-registrations with outcomes and failed attempts:
[PREREG-63](PREREG-63.md) … [PREREG-96](PREREG-96.md).
