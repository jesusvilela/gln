# Pre-registration · phases 25–27

Written 2027-01-01 at 8aef9054b, before any computation or proof of this
cycle. The user chose this cycle.

## Question

For GLₙ the kernel profile of N recovers its conjugacy class (Phases 07–08).
For a reductive dual group Ĝ, probes through the standard representation
see N only up to GL-conjugacy. Where does that first fail? Prediction:
at SO(4), partition [2,2], and a second probe through Λ² repairs it.

## Setting

V = ℚ⁴ with the split form G = [[0, I₂], [I₂, 0]]. O(G) is the set of X
with XᵀGX = G, and SO(G) adds det X = 1. C(X) is the 6×6 matrix of 2×2
minors of X, the action on Λ²V. H is the wedge pairing Λ² × Λ² → Λ⁴ and
S = C(G)⁻¹H is the Hodge star of G. N₁ is nilpotent with N₁² = 0 and
image span(e₁, e₂). N₂ = P N₁ P with P the swap of e₂ and e₄.

## Predictions

**P25 · equal standard profiles.** N₁ and N₂ lie in so(G), have rank 2 and
square zero. P is in O(G) with det P = −1 and P N₁ = N₂ P. So the two
have the same layers K_j at every depth by Phase 02.

**P26 · separation on Λ²₊.** S² = 1. For every X in O(G),
C(X) S = det X · S C(X). The proof is exact: compound multiplicativity
and the Laplace identity are polynomial, plus the orthogonality relation.
Put U = I + N. The property "C(U) fixes every ξ with Sξ = ξ" is
invariant under SO(G)-conjugation. It holds for exactly one of N₁, N₂.
Hence no X in SO(G) has X N₁ = N₂ X.

**P27 · finite-field census.** Over 𝔽₃ and 𝔽₅, enumerate the nilpotents
of so(G) of Jordan type [2,2] and their orbits under SO(G) and O(G).
Predictions: the Λ²₊ invariant is constant on SO-orbits and takes both
values; O(G) joins the two values into one orbit. The exact number of
SO-orbits is predicted to be 2. A different count would be a rational
splitting effect of 𝔽_q. It is reported, not counted against P26, which
is proved over ℚ.

## Kill and fallback conditions

* If the identity C(X) S = det X · S C(X) cannot be proved for general X,
  P26 is reduced to explicit generators of SO(G). It is then marked as not
  covering all of SO(G).
* If S² ≠ 1 with this normalization, S is rescaled and the change recorded.
* Out of scope: the general very even classification, exceptional groups,
  Bala–Carter theory, global functoriality.

## Outcome (recorded after the runs)

* P25 held. `lie₁`, `lie₂`, `sq₁`, `sq₂`, `orth_P`, `det_P`, `swap` and
  `same_layers` in Phase25.lean.
* P26 held for all X in O(G), without the generator fallback.
  `star_commute`, `S_sq`, `fixes_transport` and `not_SO_conjugate` in
  Phase26.lean. **Amendment:** the setting was ℚ; the proofs run over any
  commutative ring, and the final step needs 2 ≠ 0, since the separating
  entries are ±2. Over a ring with 2 = 0 the claim is not made.
* P27 held. Over 𝔽₃ and 𝔽₅: 2 SO-orbits each, test constant on each and
  taking both values, 1 O-orbit. The count 2 was predicted and observed.
* A first run of the census hung. A leftover loop over all 4×4 matrices
  did nothing. It was removed and the run repeated. No result was changed.
* Exploratory, not predicted: no square-zero element of rank 1 exists.
