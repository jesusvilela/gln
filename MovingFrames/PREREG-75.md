# Pre-registration · phase 75: the density constant (measured, conjectural)

Written 2027-01-01 at 82844bb3d, before computing C. Not blind: the
observed proportion 198953/348511 = 0.5709 below 5·10⁶ is known from §73.
C is derived, not fitted.

Model: the square law (§74, proved) decides q = 2. Every odd prime q with
q | B acts independently with a 1/q chance that z is a q-th power. The
divisibility q | B is fixed by p mod q, so by Dirichlet it has density
1/(q−1). q = 5 and the square law both depend on p mod 5, so the 2- and
5-parts are averaged jointly over the 16 classes mod 40:

  C = F₄₀ · Π_{q prime, q ≠ 2, 5} (1 − 1/(q(q−1))).

Here F₄₀ is the mean over units mod 40 of [the 2-part allows order B] ×
(4/5 if 5 | B, else 1).

* **P130:** the proportion of primes below 5·10⁶ (p ≠ 2, 5) with
  r(p) = B is within 0.5% (relative) of C.
* **P131 (no odd entanglement):** for q ∈ {3, 7, 11}, among primes below
  5·10⁶ with q | B, split by p mod 20q, the fraction with z a q-th power
  is consistent with 1/q in every class (chi-square, p-value > 0.001).

Kill: either fails. Control: `density_constant.py`. No Lean: the
existence of such a density is a GRH-type statement, not provable here.

## Outcome (recorded after the run)

* C = 0.725 · 0.787275 = 0.570775, equal to (29/19)·A (the closed form
  was noticed after the run).
* **P130 held:** observed 0.570866, +0.016%.
* **P131 held:** p-values 0.985, 0.475 and 0.065 for q = 3, 7 and 11.
  Each has 8 classes mod 20q, because q | B already fixes p mod q up to
  the class mod 4.
* check.sh runs the control at 10⁶ (+0.072%, all p-values > 0.5).
