# Pre-registration · phase 81: the exceptional-prime criterion for every ℓ

Written 2027-01-01 at 0eebdad08, before the proof. §80's search used a
criterion proved only for ℓ = 5.

Let C(K, j) mean: some unit u has K | g^j·u − ḡ^j.

* **P141:** for a split prime ℓ = gḡ and an odd prime p ≠ ℓ, with
  B = (p ∓ 1)/4: C(p², B) iff C(p, j) ↔ C(p², j) for every j. The right
  side is the order-free form of r_ℓ(p²) = r_ℓ(p).
  Route: S_K = {j : C(K, j)} contains 0, is closed under + and under
  differences (g cancels mod K prime to ℓ), hence under gcd. The lift
  C(p, j) ⇒ C(p², p·j) (Phase 71's `lift_step`) and p ∤ B then put
  gcd(B, j) in S_{p²}, so j ∈ S_{p²}.

Kill: extra hypotheses needed.

## Outcome (recorded after the run)

* **P141 held, with fewer hypotheses:** `gen_exceptional_iff` holds for
  any depth 0 < B < p at which p collides; p = 2 is not excluded (the
  `p ≠ 2` hypothesis was unused and removed). Standard axioms only.
* Failed compiles: two. A sign in a `linear_combination`, a cast in
  `canc_pow`, and an over-complicated coprimality term; then an unused
  hypothesis flagged by the linter.
