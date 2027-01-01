# Pre-registration · phase 31

Written 2027-01-01 at 5c478582e, before any proof. Chosen under the
user's open-ended goal ("continue at your leisure"). It is the first
piece of exterior-power theory that a general-n version of Phase 26 needs.

## Prediction

**P32 · Cauchy–Binet in every size (Lean).** For a commutative ring R,
matrices over Fin m and every n, define the compound C_n(X) as the matrix
of ⋀ⁿ(X) in the basis of ⋀ⁿ R^m indexed by n-element subsets. Then

* C_n(AB) = C_n(A) C_n(B), by functoriality of `exteriorPower.map`;
* the (s, t) entry of C_n(X) is the minor det X[s, t];
* hence for all n-subsets s, t:
  det (AB)[s, t] = Σ_u det A[s, u] · det B[u, t].

Mathlib at d13f23b7 states none of these three. Control: a script compares
the formula with brute force on random integer matrices for
(m, n) ∈ {(3,2), (4,2), (5,3), (6,3)}.

## Kill and fallback conditions

* If the entry formula cannot be extracted from `ιMultiDual_apply_ιMulti`,
  the cycle stops at multiplicativity and says so.
* Out of scope for this cycle: the Laplace identity (the wedge pairing
  into the top degree), the Hodge star, and the general-n Phase 26.

## Outcome (recorded after the run)

* Held, all three parts, over any commutative ring, for every m and n.
  `compound_mul` follows from `exteriorPower.map_comp`. `compound_apply`
  extracts the minor from `ιMultiDual_apply_ιMulti`. The transpose
  introduced there is removed with `det_transpose`. `cauchy_binet`
  follows from both. Only [propext, Classical.choice, Quot.sound].
* Control: 2725 minor identities matched brute force on random integer
  matrices. The minors were computed by permutation expansion, which is
  independent of the exterior algebra.
* The kill condition did not trigger. No amendments.
* Still open for a general-n Phase 26: Laplace (the wedge pairing
  ⋀ⁿ × ⋀ⁿ → ⋀²ⁿ ≅ R scales by det), then the Hodge star identity.
