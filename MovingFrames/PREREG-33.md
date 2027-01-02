# Pre-registration · phase 33: Laplace and the star in every size

Written 2027-01-01 at 0a0c3446f, before any proof. Under the open goal
("continue at your leisure"). It continues the Phase 31 brick toward a
general-n Phase 26.

## Predictions

**P36 · Laplace (Lean).** On R^(n+k) let H be the wedge pairing matrix
between n-subsets and k-subsets: H(s,t) is the sign of the shuffle s ⊔ t
if s and t are disjoint, else 0. Then for every X,
(C_n X)ᵀ H C_k X = det X · H.
Route: ιMulti_family_mul_of_disjoint gives the signs. The top power
⋀^(n+k) has the single basis vector of the full subset, and ⋀^(n+k) X
acts on it by det X.

**P37 · the star in every size (Lean).** For G with Gᵀ = G and G G = 1,
let S = C_n(G) H on ⋀ⁿ R^(2n). Then every X with Xᵀ G X = G satisfies
C_n(X) S = det X · S C_n(X). The split form qualifies. This would promote
the sampled identity of P30 (200 samples at 2n = 8) to a theorem for
all n. The Phase 30 rank invariant would then be an SO(2n)-invariant in
every dimension, though its separating values remain measured only at 2n = 8.

**P38 · stretch.** S² = 1 in every size, by H² = (−1)^n and
det G = (−1)^n for the split form. If this resists it is left open,
and it is not needed for P37.

Control: a script computes (C_n X)ᵀ H C_k X − det X · H = 0 over ℤ for
random X and (n,k) ∈ {(1,2),(2,2),(2,3),(3,3)}, with H built from
inversion counts. It is independent of the exterior algebra.

## Kill and fallback

If the top-degree coefficient extraction fails, stop at P36 with the
failure recorded. P37 is then not claimed.

## Outcome (recorded after the run)

* **P36 held.** `laplace` over any commutative ring, for every n and k.
  Standard axioms only.
* **P37 held, more generally than predicted.** `star_commute` needs only
  G G = 1 and Xᵀ G X = G. It does not need Gᵀ = G. `star_split`
  instantiates it at the split form of dimension 2n.
* **Beyond the prediction.** `rank_invariant` proves that the Phase 30
  rank r₊ is invariant under the special orthogonal group of any form with
  G G = 1. `laplace_control.py` checks that the 18 block forms of the
  census, at 2n = 4, 6, 8, satisfy B B = 1, so the measured SO(8)
  separation 25/29 and 14/20 now rests on a proved invariance.
  **The separating values themselves remain measured.**
* **P38 was not attempted** (S² = 1 in every size). It is measured at
  2n = 8 and proved at 2n = 4. It is not needed for the above.
* Control: Laplace held on 12 random integer matrices with inversion-count
  signs. The negative control, unsigned H, fails on 5 of 5. Lean's
  `permOfDisjoint` sign convention is not compared numerically with the
  script's. Both are internally consistent, and agreement is not claimed.
* Failed compiles along the way: notation precedence, missing implicit R,
  argument order. No mathematical obstruction.

## Outcome of P38 (recorded after a later run, in Phase 34)

* Held. `star_sq` proves S² = 1 for the split form in every size, over
  any commutative ring. It rests on three lemmas:
  * `H_mul_transpose`: H Hᵀ = 1, since each subset pairs only with its
    complement;
  * `H_transpose`: Hᵀ = (−1)^(n·n) H, by anticommutation;
  * `det_split`: det G = (−1)^(n·n), by swapping the blocks of the top
    wedge. No sign lemma for the block swap was available in Mathlib.
* This file said P38 was "not attempted". It was then attempted and held.
  The statement is kept as written at the time, and this section
  supersedes it.
* Control: `laplace_control.py` checks det and S² for 2n = 2, 4, 6, 8.
