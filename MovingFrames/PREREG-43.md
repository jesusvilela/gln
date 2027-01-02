# Pre-registration · phase 43: the Lagrangian obstruction, general form

Written 2027-01-01 at 49021d29a, before the proof, under the open goal.
It avoids the family criterion.

Let M = N₁(1), whose range is the coordinate Lagrangian "low", and let
Π = M Mᵀ be the projector onto low.

* **P60, over any commutative ring with 2 ≠ 0:** if X is orthogonal for
  split, det X = 1, and Π (P X M) = P X M (that is, X·low ⊆ P·low), then
  False. Route: C(XM) = C(X)C(M) = C(P)C(M)C(Mᵀ P X M). Applying the star
  gives ε C(XM) = −ε C(XM), by Phase 35's star_commute with det X = 1 and
  det P = −1. Multiplying by C(X⁻¹) gives 2ε C(M) = 0. The (low, high)
  entry is 2ε = 0, and ε is a unit.
* **P61, bridge over a field:** if L(N) = range M and X N = (P N P) X with
  X orthogonal and det X = 1, then the hypothesis of P60 holds, by
  `canon_conj` (Phase 39). So any N with L(N) = low is not SO-conjugate to
  PNP.

Fallback: if the P61 bridge (Module.End against matrices) is too costly,
ship P60 alone and record the gap.

## Outcome (recorded after the run)

* **P60 held:** `no_SO_low`, over any commutative ring with 2 ≠ 0. It
  reduces to the single compound entry (low, high), as planned.
* **P61 held:** `not_SO_of_canon`, over a field with 2 ≠ 0. For any N in
  split coordinates with L(N) = range N₁(1), N and PNP are not
  SO-conjugate. The fallback was not needed.
* So the family criterion is no longer needed on this route. What
  remains for a given very even class is to exhibit a representative N
  with L(N) = low. For uniform witnesses that follows from §41 (the
  s-piece is im Nˢ = low, with equality by dimension). For mixed
  witnesses it needs the §42 product placed in split coordinates, which
  is not done here.
* Failed compiles: a deprecated `ofLinear`, a coercion mismatch (fixed
  with `coe_ofInv`), `ext1` on `Fin`, and a `map_comp` direction.
