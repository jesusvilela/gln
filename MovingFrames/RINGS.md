# z = ḡ/g in five rings: what the roots of unity decide

A standalone summary of phases 121–190. It sits alongside
[RAY_DEPTH.md](RAY_DEPTH.md) (ℤ[i]) and [QUARTIC_LAW.md](QUARTIC_LAW.md).
**Proved** means a Lean theorem with the standard axioms only; **measured**
means a pre-registered computation. Everything here is what classical
power reciprocity and Chebotarev density predict, so no novelty is claimed.
The value is in the checks and the formal pieces.

## Setting

Take g in a quadratic ring O, let ℓ = N(g) be prime, and let p ∤ ℓ·disc be
an odd prime with ε = ±1 according as p splits or is inert. Then
z = ḡ/g mod p lies in the cyclic group G of norm-one elements, of order
n = p − ε. The *depth* of z is its order modulo the image of the units of
O, and it is *maximal* when z generates that quotient.

## One principle

A power law for z (a congruence rule, in terms of p mod ℓ, deciding whether
z is a k-th power) appears exactly for the k with ζ_k ∈ O. Every other bit
of z behaves like a fair random choice.

| ring | roots of unity | laws for z | evidence |
|---|---|---|---|
| ℤ[i] | ±1, ±i | square, quartic | §78, §101–§102; no cubic law (§113) |
| ℤ[ω] | sixth roots | square, cubic | cubic: 0 exceptions in 6,187,752 held-out cases (§124); no quartic law (§123) |
| ℤ[√−2] | ±1 | square only | cube rates 0.325–0.342 in every class (§126) |
| ℤ[√2] | ±1, plus infinitely many units | square only | §133 |
| ℤ[√3] | ±1, plus infinitely many units | square only | §136 |

The cubic law in ℤ[ω]: write g = ω^m·g₀ with g₀ ≡ ±1 mod 3, and let k be
the cubic character of εp mod ℓ. Then z^{(p−ε)/3} = ω^j, with
j ≡ m·(p−ε)/3 − ε·k mod 3 (§124, measured).

## What is proved in Lean

* The **square law** in every ℤ[√d]: z^{(p−ε)/2} = (ℓ/p), at inert primes
  (`frob_star`, `square_law_inert_sqrtd`, §130) and split primes
  (`frob_trivial`, `square_law_split_sqrtd`, §131). Both are stated for any
  ring hom into a ring of characteristic p, so no class-number assumption
  is needed.
* The square law for **ℤ[ω]**, through h = 2g ∈ ℤ[√−3] (§132). The
  identification h = 2g is stated and checked numerically, not
  formalised.
* In **ℤ[i]**, the fourth-power bit reduced to a quartic character at every
  inert prime (`quartic_inert_all`, §121) and at every split prime
  (`quartic_split_all`, §122). Evaluating that character through p mod ℓ is
  quartic reciprocity, which is not formalised.
* The square class of a norm −1 unit ε: ε² is a non-square in G at inert
  p and a square at split p (`unit_sq_inert`, `unit_sq_split`, §135). This
  is the exact step behind §134's factor 7/8.
* The square class of any norm-one unit: ū^{(p∓1)/2} = ((2 + tr u)/p)
  (`unit_sq_class_split`, `unit_sq_class_inert`, §138). With a paper
  argument (2 + tr u is never a square for the generator) and Dirichlet, the
  2-density is exactly 1/4 in every ℤ[√d].
* The index-3 cube rule: x^{3k} = 8^k·u with x·x̄ = 4σ, σ^k = 1 gives
  φ(u)^{(p∓1)/3} = 1 (`cube_index_inert`, `cube_index_split`, §145).
* Not proved: the cubic law, and anything about densities beyond that.

## One model for all the statistics

For each actual prime, take z uniform in G, conditioned only on the laws
above, and reduce it modulo the unit image. The expected depth statistic
then follows exactly from the factorisation of n, with no fitted
parameter. Averaged over primes, it predicts:

| statistic | ring | result |
|---|---|---|
| maximal-depth density | ℤ[ω], ℓ = 7 … 37 | within 0.7 SE; unentangled model +17 SE at ℓ = 7 (§125) |
| maximal-depth density | ℤ[√−2], ℓ = 3 … 41 | within 0.7 SE; unentangled model +86 SE at ℓ = 3 (§126) |
| mean depth | ℤ[ω], ℤ[√−2], six g | within 0.63 SE; unconditioned model up to +49.5 SE (§128) |
| full index distribution | 3+ω, 1+√−2 | χ² p = 0.988, 0.978; unconditioned χ² ≈ 5,400 and 50,000 (§129) |
| mean and maximal share modulo units | ℤ[√2], five g | ten comparisons within 1.23 SE (§133) |
| closed-form maximal constant C(N) | ℤ[√2], six new g, 10⁷ ≤ p < 4·10⁷ | within 0.69 SE; exact step 2 ∣ [G : H_p] ⟺ p ≡ 1 mod 8 with 0 exceptions (§134) |
| the same constant | ℤ[√3], norm +1 unit, six g | within 0.63 SE; 2 ∣ [G : H_p] ⟺ p ≡ 1, 19 mod 24 with 0 exceptions (§136) |
| density of 2 ∣ [G : ⟨−1, u⟩] | all 30 ℤ[√d], squarefree d ≤ 50 | 1/4 within 1.16 SE; a small negative offset tracks the Chebyshev bias (§137) |
| cube bit of u, given 3 ∣ n | 30 d ≤ 50; then 91 d in [51, 200] | 1/3 for unit index 1; identically 1 for unit index 3 (d = 5, 13, 21, 29; 13 new d held) (§139, §140) |
| maximal depth, unit index 3 | ℤ[√5], six g | C = 0.719 within 1.1 SE; generic 0.815 off by 283 SE (§141) |
| unit-Wieferich primes, p < 4·10⁹ | 30 ℤ[√d], d ≤ 50 | 64 against λ = 73.0; Pell–Wieferich and Wall–Sun–Sun controls exact (§142) |
| the 1/p rate | 1,767 fresh ℤ[√d], p < 10⁶ | 3,415 against 3,486.7 (−1.2 SE); the index-3 deficit of §142–§143 retired (§144) |
| share of index 1 (Eisenstein d) | 302,943 squarefree d ≡ 5 mod 8, 10⁴ < d ≤ 3·10⁶ | matches 1/3 − 0.201/d^{1/6} (Breuer–Punch) within 1.5 SE per bin; flat 1/3 off by 25 SE (§146) |
| the d^{−1/6} coefficient | 1,722,467 d, 3·10⁶ < d ≤ 2·10⁷ | 0.211 ± 0.005: −1.9 SE from 0.201, +1.7 SE from 0.220; inconclusive (§147) |
| the same, larger d | 18,237,827 d, 2·10⁷ < d ≤ 2·10⁸ | 0.2077 ± 0.0023: −2.9 SE from 0.201, +5.3 SE from 0.220; the §146 value retired (§148) |
| Eisenstein primes | 2,750,174 primes p ≡ 5 mod 8, 10⁶ < p ≤ 2·10⁸ | 1/3 − 0.148/p^{1/6} within 0.3 SE (fit 0.150 ± 0.006); 0.201 off by 9 SE (§149) |
| Eisenstein share by ω(d) | 4,052,856 d, 10⁷ < d ≤ 5·10⁷ | c_ω = 0.150, 0.172, 0.227, 0.281, 0.342 (ω = 1..5); first step +1.8 SE, registered bar 2 SE not met (§150) |
| the same by smallest factor | 5,066,033 d, 5·10⁷ < d ≤ 10⁸ | ω trend replicates; within ω = 2 no dependence on the smallest factor (3 | d: −0.4 SE vs factors > 1000) (§151) |
| the same by N(ε_d) | 5,066,092 d, 10⁸ < d ≤ 1.5·10⁸ | no difference within ω = 2, 3 (−0.6, −1.5 SE); the ω trend is unexplained (§152) |
| the same by 3 ∣ h(−3d) | 74,463 d, 2·10⁴ < d ≤ 10⁶, 3 ∤ d | share 0.294 against 0.319 (+7.2 SE in c); the ω trend persists inside each stratum (§153) |
| the same by v₃(h(−3d)) | 151,976 d, 10⁶ < d ≤ 3·10⁶ | share 0.321, 0.310, 0.298, 0.296 for v₃ = 0, 1, 2, ≥ 3; replication +6.5 SE, dose step +3.3 SE (§154) |
| joint ω + v₃ model, coefficients fixed | 113,779 fresh d, 3·10⁶ < d ≤ 4.5·10⁶ | χ² 14.4 on 13 cells (p 0.35); ω-only 36.5; v₃-only 17.1, so ω adds less than registered (§155) |
| ω and v₃ at d ~ 10⁸ | 1,215,866 d, 10⁸ < d ≤ 1.16·10⁸ | ω slope 0.037 ± 0.010 unchanged by v₃ (independent); v₃ slope 0.120 ± 0.012 (§156) |
| 3-torsion among primes | 298,070 primes, 10⁶ < p ≤ 2·10⁷ | c = 0.110, 0.216, 0.219 for v₃ = 0, 1, ≥ 2: a step; slope 0.066 ± 0.016, 3.4 SE below §156 (§157) |
| step or slope, all d | 607,927 d, 1.16·10⁸ < d ≤ 1.24·10⁸ | slope: δ₁ = 0.150, δ₂ = 0.236 (δ₂ − δ₁ = 0.086 ± 0.042); primes and composites differ (§158) |
| real 3-torsion 3 ∣ h(d) | 303,965 d, 10⁶ < d ≤ 5·10⁶ | γ_R = −0.098 ± 0.032 beyond the proxy: the effect sits with the Scholz rank jump (§159) |
| rank-jump replication | 303,963 fresh d, 5·10⁶ < d ≤ 9·10⁶ | γ_R = −0.100 ± 0.037; shares 0.3248 / 0.3083 / 0.3161 (§160) |
| rank jump among primes | 131,089 primes, 10⁶ < p ≤ 9·10⁶ | 0.3262 / 0.3118 / 0.3211; both minus jump +2.2 SE (§161) |
| v₃ dose inside the jump cell | same data | primes flat (+0.18 SE); all d −1.8 SE (registered bar 2 missed); exploratory −3.0 SE in the both-cell (§162) |
| both-cell dose, fresh d | 455,938 d, 9·10⁶ < d ≤ 1.5·10⁷ | −1.99 SE (bar 2: failed narrowly); primes +0.40 SE (§163) |
| ε a local cube at ℓ = 3, 7, 13 | 7.6·10⁶ fresh d, 2·10⁸ < d ≤ 3·10⁸ | −22.4, −16.7, −14.7 SE; not special to 3; the tame control failed (§165) |
| every nontrivial cube condition | 10,131,129 fresh d, 3·10⁸ < d ≤ 4·10⁸ | all ten ℓ ≤ 43 lower the share (−14 to −22 SE); dose 0.3290 → 0.2967; forced cubes null (§166) |
| decay of the cube effect | 1.0·10⁶ fresh d near 5·10⁶ vs §166 | ratio 2.285 ± 0.078: fades (not constant, +16.5 SE), faster than d^{−1/6} (−3.3 SE); θ ≈ 0.195 (§167) |
| cube effect at 10⁹ | 3,039,625 fresh d, 10⁹ < d ≤ 1.03·10⁹ | −0.00599 ± 0.00023: slower decay than predicted (−3.0 SE); fall from §166 only 1.9 SE (§168) |
| large-ℓ stall, fresh d | 6,079,294 d, 1.03·10⁹ < d ≤ 1.09·10⁹ | not replicated (−0.50 SE); pooled −0.00523 ± 0.00017 follows d^{−1/6}; §168 window 2.7 SE off (§169) |
| ω with the cube count | 5,066,022 fresh d, 4·10⁸ < d ≤ 4.5·10⁸ | ω −0.00166 → −0.00253 with K: K masks ω, does not explain it (§170) |
| genus split orientation, d = pq | 1,187,608 fresh d, 4.5·10⁸ < d ≤ 5·10⁸ | pooled −0.77 SE (none); (5,1) vs (1,5) −2.94 SE, exploratory (§171) |
| (5,1) orientation, fresh | 2,365,031 d, 5·10⁸ < d ≤ 6·10⁸ | +1.49 SE: kill fired; genus split has no effect (§172) |
| 4-rank > 0 at fixed ω | 455,938 d, 9·10⁶ < d ≤ 1.5·10⁷ | −0.86 SE: kill fired; 2-torsion beyond genus does not matter (§173) |
| cubic-field ramified factor | 4,052,823 fresh d, 6·10⁸ < d ≤ 6.4·10⁸ | across ω β = 1.14 (model 1); within ω γ = −0.02 ± 0.18, underpowered (model 0.20) (§174) |
| factor size with power, d-binned | 10,132,121 fresh d, 2·10⁷ < d ≤ 1.2·10⁸ | γ = 0.274 ± 0.090 (model 0.216, zero excluded at 3.0 SE); β = 1.26 (§175) |
| composites predict primes | 8,105,706 fresh d, 1.2·10⁸ < d ≤ 2·10⁸ | prime c 0.1528 ± 0.0106 against the composite-only prediction 0.1516 (+0.10 SE); β = 1.20 (§177) |
| exponent for small vs large primes | 8,105,689 fresh d, 2·10⁸ < d ≤ 2.8·10⁸ | βs = 1.23 ± 0.14 and βl = 1.18 ± 0.16, difference +0.05 ± 0.20 (§178) |
| exponent by p mod 3 | 8,105,716 fresh d, 2.8·10⁸ < d ≤ 3.6·10⁸ | β₁ = 1.36 ± 0.16 (p ≡ 1) and β₂ = 1.18 ± 0.14, difference +0.19 ± 0.20 (§179) |
| shape: log r(p) vs p^{−1/3} | 8,105,667 fresh d, 3.6·10⁸ < d ≤ 4.4·10⁸ | χ² 34.2 against 59.2 on the same 57 cells; Δχ² = +25 for Taniguchi–Thorne (§180) |
| factors of r(p) | 8,105,658 fresh d, 4.4·10⁸ < d ≤ 5.2·10⁸ | pre-registered two-factor test invalid (omitted W); exploratory three-factor fit a/b = 1.98 (model 2), w/b = 0.89 (model 1) (§181) |
| three factors confirmed | 16,211,399 fresh d, 6.4·10⁸ < d ≤ 8·10⁸ | a − 2b = +0.01 ± 0.34, w − b = −0.05 ± 0.56; β = 1.28 (1.20–1.36) (§182) |
| exponent by 3 \| h(−3d) | 3,039,641 d, 1.2·10⁸ < d ≤ 1.6·10⁸ | β₀ = 1.23 (0.90–1.56), β₁ = 1.12 (0.96–1.27); A 0.091 against 0.230 (§183) |
| the excess without 3-torsion | 9,118,893 d, 1.6·10⁸ < d ≤ 2.8·10⁸ | β₀ = 1.38 (new), 1.35 pooled, 2.2 half-widths above 1; β₁ = 1.17 (§184) |
| estimator check on synthetic bits | real d, ω, L of the §182 range; 15 seeds at true β = 1 | fitted β mean 0.963 ± 0.021, SD 0.083 ≈ half-width; no upward bias (§185) |
| β by d mod 3; new range | 8,105,701 fresh d, 8·10⁸ < d ≤ 8.8·10⁸ | β 0.92 / 1.18 / 0.76 for d ≡ 0/1/2 mod 3 (agree); pooled 0.94; five-range mean 1.21 ± 0.04, χ² 6.7/4 (§186) |
| β at 1.1·10⁹ | 8,105,649 fresh d, 1.1·10⁹ < d ≤ 1.18·10⁹ | β = 1.14 (1.02–1.27); six-range mean 1.20 ± 0.04, χ² 6.9/5 (§187) |
| β at small d; drift model | 2,006,163 d, 2·10⁵ < d ≤ 2·10⁷ | β = 1.33 (1.22–1.43); seven-range free line: asymptote 1.02 ± 0.13 (§188) |
| large sample above 10⁹ | 50,660,611 fresh d, 1.2·10⁹ < d ≤ 1.7·10⁹ | β = 1.115 (1.065–1.165); eight-range asymptote 0.97 ± 0.10; drift preferred by Δχ² 4.8 (§189) |
| fourth-power bit of u, given a square and 4 ∣ n | 30 d ≤ 50 | 1/2 within 1.06 SE (§139) |

The "entanglement" is concrete. If ℓ | n, then εp ≡ 1 mod ℓ, so the laws
force z to be a square (and a cube in ℤ[ω]). That is why, for 3+ω, an
index of exactly 7 occurs about half as often as for a uniformly random
z (§129).

## Lucas–Wieferich primes

These are primes with z^{p−ε} ≡ 1 mod p². The 1/p heuristic fits in all
three imaginary rings:

* ℤ[i]: 27 found against 30.4 expected, up to the bounds of §87.
* ℤ[ω] and ℤ[√−2]: 38 found below 10⁸ for twenty g, against 46.1 expected
  (99% interval [30, 65], §127).

## Open

* Quartic and cubic reciprocity in Lean: the one classical input to the
  quartic and cubic laws.
* Existence of the densities and the mean as limits. The models are
  heuristic fits, not theorems.
* In ℤ[√2], a proof of the constant of §134, which rests on Artin-type
  independence for ε = 1+√2 (GRH-conditional at best).
* Infinitely many Lucas–Wieferich primes in any of these rings.
* Why the Eisenstein coefficient grows with ω(d), from 0.15 for primes by
  about 0.055 per extra factor (§150–§152). It is not the size of the
  factors, and not the sign of N(ε_d). Breuer–Punch do not discuss ω(d).
  It is not a 3-torsion proxy: at d ~ 10⁸ its slope is the same with or
  without v₃(h(−3d)) (§156).

The Eisenstein-discriminant thread (§139–§190) is summarised in
[EISENSTEIN.md](EISENSTEIN.md).

Pre-registrations: [PREREG-121](PREREG-121.md) … [PREREG-190](PREREG-190.md).
