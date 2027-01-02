# Eisenstein discriminants: what phases 139–190 found

For squarefree d ≡ 5 mod 8, ℤ[√d] has unit index 1 or 3 in O_K. Index 1
holds exactly when d is an **Eisenstein discriminant**: the fundamental unit
satisfies ε_d ≡ 1 mod 2O_K, i.e. x² − dy² = 4 has no odd solution.
Stevenhagen conjectured that a third of such d are Eisenstein. This thread
reached the question from unit statistics (§139) and then measured it. All
results are pre-registered. Failures are listed with the rest.

## Current best description (§175–§187)

Write the Eisenstein share as 1/3 − c(d)/d^{1/6}. Then, on about 10⁸
fresh d from 2·10⁷ to 1.18·10⁹,

  c(d) ≈ A · ∏_{p | d} r(p)^β,  A ≈ 0.15,  β_eff ≈ 1 + 4.7·d^{−1/6} (1.3 near 10⁷,
  1.1 near 1.5·10⁹; asymptote 0.97 ± 0.10, §189),
  r(p) = (1+x)²(1−x)(1+1/p+1/p²) / ((1−p^{−5/3})(1+1/p)), x = p^{−1/3}.

Here r(p) is the Taniguchi–Thorne ratio of secondary to main local density
at a prime that is partially ramified in a cubic field.

* **Primes.** Fitted on composite d alone, this law predicts the
  coefficient for primes (§177).
* **Fixed ω.** It reproduces the rise with ω(d) (§150, §174) and the
  factor-size slope within ω (§175).
* **The exponent.** It is the same for small and large prime factors
  (§178), and for p ≡ 1 and p ≢ 1 mod 3
  (§179).
* **The shape.** It beats the plain Σ p^{−1/3} weighting by Δχ² = 25 on the
  same cells (§180). Exploratory: its three factors enter in the published
  proportions, a/b = 1.98 and w/b = 0.89 (§181). The pre-registered version of
  that test was invalid. Confirmed on 1.6·10⁷ fresh d (§182): a − 2b =
  +0.01 ± 0.34, w − b = −0.05 ± 0.56, and β = 1.28, 3.5 half-widths above 1.
* **3-torsion.** Splitting by 3 | h(−3d) changes A (0.09 against 0.23) but not
  β (1.23 against 1.12, §183). Whether the excess survives in the
  3-torsion-free group was not decided (too little power). With 3.5 times
  the data it is decided (§184): pooled β₀ = 1.35, 2.2 half-widths above 1, and
  β₁ = 1.17. The excess is not a 3-torsion effect.
* **Not an artefact.** On synthetic bits with true β = 1, the pipeline returns
  0.963 ± 0.021 over 15 seeds, with a spread that matches the reported
  half-widths (§185).
* **Range to range.** On 8·10⁸ < d ≤ 8.8·10⁸, β = 0.94. The five-range mean is
  1.21 ± 0.04, with heterogeneity χ² 6.7 on 4 df (§186). A downward drift at
  large d is not excluded. At 1.1·10⁹ (§187), β = 1.14. The six-range mean is
  1.20 ± 0.04, with χ² 6.9 on 5 df, so there is no drift. But with small d
  added (§188, β = 1.33), a fit β = a + k·d^{−1/6} gives the asymptote
  a = 1.02 ± 0.13. So β → 1 (the first-order heuristic) is not excluded, and is
  mildly preferred. With 5·10⁷ d above 10⁹ (§189), β = 1.115. The
  eight-range asymptote is 0.97 ± 0.10, and the drift is preferred by Δχ² 4.8.
  So β > 1 is a finite-d effect fading like d^{−1/6}.
  Any second-order term behind this must nearly vanish for primes, because
  §149's prime bins do not drift (note under §189).

How this relates to the literature: the abstract of
[Breuer–Punch](https://arxiv.org/abs/2507.06579) calls the Eisenstein
secondary term "similar to (but subtly different from)" the secondary term
for real cubic fields. §175–§182 give one measured form of that difference.
The per-prime Taniguchi–Thorne ratios enter in their published proportions,
but raised to β ≈ 1.25, not 1. A search (2027-01-02) found no published
local-factor treatment of the Eisenstein secondary term. A candidate source
for ring-versus-field local factors, not yet read, is
[The Geometry of Secondary Terms in Arithmetic Statistics](https://dash.harvard.edu/server/api/core/bitstreams/81b3084d-cfeb-47b1-8440-e84771fda6b3/content).

Cross-check (2027-01-02): the ratio was rederived from
[Bhargava–Shankar–Tsimerman](https://arxiv.org/abs/1005.0672). Lemma 18
(read verbatim) gives the main density of a partially ramified maximal
prime as (p−1)²(p+1)/p⁴. Section 7 gives the second-order density (only a
helper's summary was read, not the page itself). Normalised by the
unconditioned totals, the ratio is (1+x)²(1−x)(1−p^{−3})/((1−p^{−5/3})(1−p^{−2})).
This equals the Taniguchi–Thorne r(p) identically, agreeing to 10⁻¹⁵ for
3 ≤ p < 2000. So BST offers no other field ratio at odd p that could give
β ≠ 1. The Eisenstein condition involves the order ℤ[√d] of conductor 2,
so any ring-versus-field correction sits at p = 2. That would change A, not
the per-prime exponent. The Harvard thesis was not readable (bot
protection).

Checks passed so far:

* β is the same across d-ranges (six ranges, χ² 6.9 on 5 df), across small
  and large p, across p mod 3 and d mod 3, and with or without
  3-torsion (§178–§187).
* A depends on the 3-part and on d mod 3. It is 0.09 when 3 ∤ h(−3d) and
  0.22 when 3 | h(−3d), and it shifts by 18% between d ≡ 1 and d ≡ 2 mod 3.
* On synthetic data the pipeline shows no upward bias in β (§185).

A and the exponent are fitted, not derived. What has not been derived:

* the step from cubic-field counts to the Eisenstein share;
* why the exponent is about 1.2 and not 1. A smooth nonlinear map can't do
  it (correction note under §178).

## How the question arose

* §139: the unit of ℤ[√d] was a cube at every prime for d = 5, 13, 21, 29.
  The cause is unit index 3 (ε = ±η³, with η a half-integer unit).
* §140: the rule held on all 13 index-3 d in [51, 200]; 78 others gave 1/3.
* §141: in ℤ[√5] the depth constant drops to 0.719 as predicted (generic
  value off by 283 SE).
* §190 (Lean): `half_cube_integral` and `half_sq_not_integral`. A
  half-integer class has order exactly 3 in (O_K/2)*, so the index is 1 or 3.
* §145 (Lean): `cube_index_inert`, `cube_index_split` prove the rule from an
  explicit witness x^{3k} = 8^k·u, x·x̄ = 4σ.

## The proportion

| phase | data | finding |
|---|---|---|
| §146 | 302,943 d ≤ 3·10⁶ | matches Breuer–Punch 1/3 − 0.201/d^{1/6} per bin; flat 1/3 off by 25 SE |
| §147 | 1.7·10⁶ d ≤ 2·10⁷ | coefficient 0.211 ± 0.005; inconclusive between 0.201 and 0.220 |
| §148 | 1.8·10⁷ d ≤ 2·10⁸ | 0.2077 ± 0.0023; the small-d value 0.220 retired (+5.3 SE) |
| §149 | 2.75·10⁶ primes ≤ 2·10⁸ | prime formula 1/3 − 0.148/p^{1/6} within 0.3 SE |

[Breuer–Punch](https://arxiv.org/abs/2507.06579) fit to 10¹¹. Their 0.201
and 0.148 are empirical, and their numbers are source-reported here.

## What the share depends on (new measurements, no mechanism)

* **Number of prime factors.** The coefficient rises with ω(d): 0.145, 0.171,
  0.224, 0.276, 0.367 for ω = 1..5 at d ~ 10⁸ (§150–§151). The registered
  2 SE bar was missed once, at ω = 1 → 2. It does not depend on the size of
  the factors (§151) or on the sign of N(ε_d) (§152). Breuer–Punch do not
  discuss ω(d).
* **3-torsion.** The proxy is v₃ of h(−3d); by Scholz reflection its 3-rank is
  within 1 of that of Q(√d). d with 3 | h(−3d) are less often Eisenstein
  (0.294 against 0.319, §153), with a dose-response (0.321, 0.310, 0.298,
  0.296 for v₃ = 0, 1, 2, ≥ 3, §154).
* **The two are independent.** At d ~ 10⁸ the ω slope is 0.037 ± 0.010 with
  or without v₃ in the model (§156). The joint model fits there (χ² 11.1 on
  12 df). At d ~ 4·10⁶, v₃ alone nearly sufficed (§155, one registered
  comparison failed).
* **Primes against composites.** Among primes, 3-torsion acts as a step
  (c = 0.110, 0.216, 0.219, §157; the registered slope match failed). For
  all d it is a slope (§158: the second factor of 3 adds 0.086 ± 0.042).
* **The rank jump, not real 3-torsion.** With h(d) of Q(√d) itself (§159),
  the share is 0.3225 with no 3-torsion, 0.3040 when only Q(√−3d) has it, and
  0.3129 when Q(√d) has it too. The registered 'proxy suffices' prediction
  failed at −3.1 SE. It replicated on fresh 5·10⁶ < d ≤ 9·10⁶ (γ_R =
  −0.100 ± 0.037, §160). Among primes too: 0.3262 / 0.3118 / 0.3211 (§161).
  For primes, inside the jump cell, v₃ = 1 and v₃ ≥ 2 agree (§162). So the
  prime step is one rank jump. For all d the extra dose appears mainly where
  Q(√d) also has 3-torsion (exploratory, −3.0 SE). On fresh d that gave −1.99
  SE against a registered bar of 2 (§163), and the jump cell again showed a
  same-sign dose. So a small dose for composite d in both cells fits as well.

## Tools

* [eisenstein_disc.py](eisenstein_disc.py): exact ε_d by continued fraction,
  norm checked.
* [eisenstein_fast.c](eisenstein_fast.c): parity-only kernel, validated per d.
  Options `--primes`, `--omega` (with smallest-factor class and norm sign).
* [eisenstein_h3.c](eisenstein_h3.c), [eisenstein_h3b.c](eisenstein_h3b.c):
  with h(−3d), the second by divisor enumeration (reaches 10⁸).
* [real_classno.c](real_classno.c): h⁺(d) of Q(√d) by cycles of reduced forms.
* [eisenstein_joint.py](eisenstein_joint.py), [eisenstein_beta.py](eisenstein_beta.py),
  [eisenstein_v3.py](eisenstein_v3.py), [eisenstein_v3p.py](eisenstein_v3p.py): fits.

* **Not special to 3.** The rank jump (3 ∤ h(d)) is exactly "ε⁸ ≡ 1 mod 9"
  (verified on d ≤ 10⁵). Being a cube at split primes 7 and 13 lowers the
  share as much as being a cube at 3 (§165, 7.6·10⁶ fresh d; the registered
  tame control failed). The Eisenstein condition is itself "ε is a cube mod 2".

* **Every informative cube condition.** On 10⁷ fresh d (§166), ε being a
  cube at each of 3, 5, 7, 11, 13, 17, 19, 31, 37, 43 (where nontrivial)
  lowers the share: −0.0106 at ℓ = 5, falling to −0.0063 at 43, all beyond
  −14 SE. The dose over {7, 13, 19, 31} is 0.3290, 0.3244, 0.3167, 0.2967.
  Forced cubes (ramified, or inert ℓ ≡ 1 mod 3) carry nothing, so this is
  not the ω mechanism. The group fact behind "forced" is in Lean
  (`cube_of_coprime`, `zmod_unit_cube`, §176).

* **It fades.** The slope per cube is −0.0148 at d ~ 5·10⁶ and −0.0065 at
  d ~ 3.5·10⁸ (§167). That rules out a constant effect (16.5 SE). The implied
  exponent 0.195 ± 0.008 is faster than d^{−1/6}; the registered 1/6 failed
  at 3.3 SE. At d ~ 10⁹ it is −0.0060 ± 0.0002, slower than either two-point
  model (§168, both predictions failed). On the adjacent fresh window
  1.03–1.09·10⁹ it is −0.00523 ± 0.00017, matching d^{−1/6}. The §168 window
  is 2.7 SE off, and a large-ℓ stall seen there did not replicate (§169).

* **ω is not the cube effect.** With K in the model the ω coefficient grows
  from −0.00166 to −0.00253 per prime factor (§170, 5·10⁶ fresh d). Larger ω
  removes cube conditions, so K masks part of the ω effect. Nor is it the
  genus split of ε for d = pq (§171–§172, no effect). The narrow 2-rank is
  ω − 1, but extra 2-power (4-rank > 0) at fixed ω has no effect (§173).
* **A cubic-field candidate.** c ∝ ∏_{p|d} r(p), with r the Taniguchi–Thorne
  ramified local ratio, fits across ω (β = 1.14, model 1). The within-ω test
  of factor size was underpowered (§174). With power and d-bins (§175), the
  within-ω slope is 0.274 ± 0.090, matching the model's 0.216 and excluding
  0 at 3 SE. Across ω, β = 1.26: about 25% stronger than the plain product.
  Fitted on composites alone, the law predicts the prime coefficient (0.1516
  against a measured 0.1528 ± 0.0106, §177). So c ≈ 0.15·∏_{p|d} r(p)^{1.2}
  links Breuer–Punch's 0.148 (primes) and 0.201 (all d). The exponent is the
  same for prime factors below and above 30 (1.23 against 1.18, §178).

## Literature (§164)

Breuer–Punch: #Cl(ℤ[√d]) = 3·h(d) exactly for Eisenstein d, and cubic
fields of discriminant 4d force d ∈ E. Their heuristics use h*(d) =
#Cl(Q(√d))[3], so real 3-torsion belongs to their picture. They do not
discuss Q(√−3d), Scholz reflection, the escalatory split, ω(d), or the
conditional rate P(E | 3-torsion). They say no mechanism for the x^{5/6} term
is known. Dalla Torre's thesis on the unit residue group (Leiden, 2019)
relates unit residues to Scholz's theorem. It has not been read.

## Open

* Why local cube conditions at 2 and at ℓ are anti-correlated across d, and
  what its decay is. It is faster than d^{−1/6} between 5·10⁶ and 3.5·10⁸, and
  about d^{−1/6} from there to 10⁹ on fresh data (§167–§169). Whether the
  limit is zero is open.
* Why the per-factor effect is about 25% above the Taniguchi–Thorne product
  (β ≈ 1.26, §175; no drift with d, exploratory), and how to derive the map
  from cubic-field counts.
* Why ω(d) matters (now fitted by the cubic-field product, §175), and whether its slope shrinks with d (0.057 at ~2·10⁶,
  0.037 at ~10⁸).
* Why 3-torsion acts as a step for primes but a slope for composite d.
* Why the Scholz rank jump, rather than 3-torsion in Q(√d), carries the effect
  (§159), and whether the step/slope difference of §157–§158 is the same
  phenomenon.

Pre-registrations: [PREREG-139](PREREG-139.md) … [PREREG-190](PREREG-190.md).
