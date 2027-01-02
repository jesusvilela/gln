# Pre-registration · phase 138: why the 2-density is 1/4 (proof)

Written 2027-01-02 at 6b845e492, before any Lean is written or identity
check run.

**Argument.** If u·ū = 1, then ū = (1+ū)/(1+u) (Hilbert 90 with β = 1+u).
The square law (§130–§131) with g = 1+u and ℓ = N(1+u) = 2 + tr u then gives
ū^{(p−ε)/2} = ((2+t)/p). So u ∈ G² iff ((2+t)/p) = 1. And 4 | p − (d/p) iff
(−d/p) = 1. So the §137 event is "(−d/p) = ((2+t)/p) = 1". If 2+t = s² with
u the generator, then η = (1+u)/s is a norm-one integral unit with η² = u.
For d ≢ 1 mod 4, η ∈ ℤ[√d], contradicting minimality. For d ≡ 1 mod 4 with
η ∉ ℤ[√d], η has odd half-integer coordinates and η² ∉ ℤ[√d]. So 2+t is
never a square, and −d(2+t) < 0 is not one either. The two characters are
independent, and Dirichlet gives density exactly 1/4 for every non-square d.
This argument is on paper only.

* **P227:** `Phase138.lean` proves `unit_sq_class_split` and
  `unit_sq_class_inert`: for u·ū = 1 and φ(2 + 2·re u) a unit,
  φ(ū)^{(p∓1)/2} = φ(2 + 2·re u)^{(p−1)/2}. Budget: at most 5 failed compiles.
* **P228 (exact):** u^{n/2} = ((2+t)/p) at every prime p < 10⁶, p ∤ 2d(2+t),
  for all squarefree 2 ≤ d ≤ 50: 0 exceptions.

Kill: P227 over budget or any P228 exception.

## Outcome (recorded after the proof and the check)

* **P227 held:** both theorems (with `one_add_norm`, `star_one_add`,
  `ratio_eq_star`), standard axioms, 0 failed compiles.
* **P228 held:** 2,354,860 cases, 0 exceptions.
