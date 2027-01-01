# The collision depth of Gaussian ray labels

A standalone summary of phases 21–24 and 63–80. Every statement marked
**proved** is a Lean theorem checked with only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Statements marked
**measured** are computations, not proofs.

## The question

Fix an integer M prime to 5. Label each ideal of ℤ[i] prime to M by its
class in the ray group (ℤ[i]/M)^× / {±1, ±i}. The two primes above 5 are
(2+i) and (2−i). The **collision depth** r(M) is the least j ≥ 1 at which
(2+i)^j and (2−i)^j receive the same label. Up to depth r(M) − 1 the
labels tell the ideals of norm 5^j apart.

Write (2+i)^j = a_j + b_j·i throughout.

## What is proved

| Statement | Lean |
|---|---|
| Labels agree at depth j iff M divides 2a_j, 2b_j, a_j+b_j or a_j−b_j | [`collide_iff`](Phase64.lean) |
| Labels agree at depth j iff r(M) divides j, where r(M) is the order of label(2+i)/label(2−i) | [`collide_order`](Phase66.lean) |
| **Lower bound.** If 4·5^B < M², then r(M) > B | [`ray_sep`](Phase24.lean), [`order_gt`](Phase66.lean) |
| The lower bound is attained for moduli of every size | [`bound_sharp`, `sharp_unbounded`](Phase63.lean) |
| Exactly which M attain it: those dividing 2a, 2b, a+b or a−b at j = B+1 | [`tight_iff`](Phase64.lean) |
| **Upper bound at primes.** r(p) divides (p+1)/4 if p ≡ 3 mod 4 | [`order_dvd_prime`](Phase66.lean) |
| r(p) divides (p−1)/4 if p ≡ 1 mod 4 and p ≠ 5 | [`order_dvd_prime_one`](Phase67.lean) |
| **Coprime moduli.** lcm(r(M), r(N)) divides r(MN), which divides 4·lcm(r(M), r(N)) | [`order_mul`](Phase68.lean) |
| **Exact factor.** For M, N ≥ 3 coprime: r(MN) = lcm · ord(u_M/u_N), the mismatch of the local units | [`order_mul_exact`](Phase76.lean) |
| **Prime powers.** r(p) divides r(p^(k+1)), which divides p^k·r(p) | [`order_prime_pow`](Phase69.lean) |
| **Step law.** r(p^k) divides r(p^(k+1)), which divides p·r(p^k), for k ≥ 1 | [`order_step`](Phase71.lean) |
| **Exact steps.** For odd p ≠ 5, if r(p²) = p·r(p) then r(p^(k+1)) = p^k·r(p) for all k | [`all_steps`](Phase72.lean) |
| r(463^(k+2)) = 463^k·116 for all k | [`depth_463`](Phase72.lean) |
| **Square law.** If 8 divides p ∓ 1, then r(p) divides (p ∓ 1)/8 iff p ≡ ±1 mod 5 | [`square_law_seven`, `square_law_one`](Phase74.lean) |
| Depth bound r_ℓ(p) ∣ (p ∓ 1)/4 for every split ℓ | [`gen_bound_three`, `gen_bound_one`](Phase79.lean) |
| Square law for every split ℓ (g ḡ = ℓ, 8 ∣ p ∓ 1) | [`gen_square_law_seven`, `gen_square_law_one`](Phase78.lean) |
| r(463) = r(463²) = 116 (kernel computation) | [`exceptional_463`](Phase69.lean) |
| r(p²) = r(p) iff p² divides 2a, 2b, a+b or a−b at depth (p ∓ 1)/4 | [`exceptional_iff_three`, `exceptional_iff_one`](Phase70.lean) |

Together: r is determined by its values at prime powers and by the local
units, which fix the factor of 1, 2 or 4 for each pair of coprime factors
(Phase 76). At a prime power, each step
from p^k to p^(k+1) multiplies r by 1 or by p (proved, Phase 71). After
the first factor p, every later factor is p (proved, Phase 72). So the
tower is fixed by r(p) and whether r(p²) = r(p). Below 4·10⁹ that happens
only at 463, whose tower is 116, 116, 463·116, 463²·116, … (proved). The
first-step data rests on the C search. At
a prime p, the depth lies between about log₅ p and (p ∓ 1)/4 (proved).

## What is measured

* The prime upper bound is usually attained: r(p) = (p ∓ 1)/4 for 1304 of
  the 2260 primes below 20000 other than 2 and 5
  ([prime_control.py](prime_control.py)).
* The square law (proved in Phase 74, see above) explains the density: With it, the count of primes attaining the bound matches a
  random-element model to within 0.1%; without it the model is 1.7% low
  ([bound_density.py](bound_density.py)).
* With the square law, the proportion of primes attaining the bound
  should be (29/19)·A ≈ 0.570775, where A is Artin's constant
  (*conjectural*). Below 5·10⁶ it is 0.570866
  ([density_constant.py](density_constant.py)).
* The same square law and density formula hold for 5 replaced by other
  split primes ℓ = 13, 17, 29, 37 (*measured*, §77):
  C_ℓ = A·(1 + ℓ(ℓ−1)/(2(ℓ² − ℓ − 1))), which tends to 1.5·A.
* Across coprime moduli all three factors occur: r(MN)/lcm is 1, 2 or 4
  for 1819, 876 and 966 of the 3661 pairs with MN < 3000
  ([lcm_control.py](lcm_control.py)).
* **463 is the only odd prime below 4·10⁹, other than 5, with
  r(p²) = r(p)** ([wss_search.c](wss_search.c), 189,961,810 primes). The
  test it runs is the proved criterion of Phase 70; only the C program is
  unverified. It agrees with an independent Python search below 10⁶
  ([power_control.py](power_control.py)).

## Context and limits

* Equivalently, 463² divides U₄₆₄ for the Lucas sequence U(4, 5), whose
  roots are 2 ± i. This is a Wall–Sun–Sun-type condition for that
  sequence. 463 is not a Wieferich prime to base 5 or to base 2+i.
* The prime bounds are of classical rank-of-apparition type and are
  probably known. A web search found nothing on U(4, 5) or on 463, but
  such searches over Lucas parameters may exist. No novelty is claimed.
* Not explained: why 463 is exceptional. Under the usual heuristic, p is
  exceptional with probability about 1/p: r(p²) = r(p) is one condition
  mod p², given it holds mod p. Then the expected number of exceptional
  primes below 4·10⁹ (odd, not 5) is Σ 1/p ≈ 2.66, and finding at most
  one has Poisson probability 0.26 (*derived*, computed after the search
  was known). So one hit is unremarkable, and the heuristic predicts
  infinitely many, growing like log log x. Nothing here proves that.
  Other split primes have their own: 73 for ℓ = 13, 313 for ℓ = 17, and
  41, 223919, 4242247 for ℓ = 37, below 10⁷. That is 9 across five ℓ,
  against 12.5 expected (*measured*, §80).
* Not proved: any formula for r(p) itself, which primes attain the
  upper bound, or whether there are infinitely many primes like 463.

Pre-registrations with outcomes and failed attempts:
[PREREG-63](PREREG-63.md) … [PREREG-80](PREREG-80.md).
