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
