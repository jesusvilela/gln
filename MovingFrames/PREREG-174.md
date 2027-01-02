# Pre-registration · phase 174: the Taniguchi–Thorne ramified factor (prediction)

Written 2027-01-02 at e672bd288. Taniguchi–Thorne (arXiv:1102.2914,
Thm 6.2, as read by a helper; the ratio is derived here from their table)
give the secondary-to-main local density at a partially ramified p:
r(p) = (1+x)²(1−x)(1+1/p+1/p²)/((1−p^{−5/3})(1+1/p)), x = p^{−1/3}. It is
1.157 at p = 5 and tends to 1. Every odd p | d is partially ramified in a
cubic field of discriminant 4d (Breuer–Punch, Lemma 2.4).

**Hypothesis:** the Eisenstein coefficient inherits the cubic-field secondary
term, so c(d) ∝ ∏_{p|d} r(p) = exp(L). This would explain the ω trend (§150),
and it predicts that small prime factors raise c at fixed ω. §151 found no
smallest-factor effect with a coarser split.
[eisenstein_ram.c](eisenstein_ram.c) agrees with earlier kernels on
d ≤ 10⁵. Quintile cut points come from L alone. Fresh range: 6·10⁸ < d ≤
6.4·10⁸ ([eisenstein_ram.py](eisenstein_ram.py)). The smoke run on d ≤ 10⁵
printed the two fit lines (seen, tiny data).

* **P296:** the within-ω slope γ of c on L is positive by more than 3 SE.
* **P297:** in c = A·exp(βL) over all cells, β = 1 lies inside the Δχ² = 1
  range widened to 2 SE, i.e. |β − 1| < 2 × (half-width).
* **Kill for the model:** γ within 1 SE of 0.

## Outcome (recorded after the run)

* **P297 held:** β = 1.135 (0.970–1.295).
* **P296 failed; kill fired:** γ = −0.022 ± 0.181. The model value was about
  0.20, so the test was underpowered. No power calculation was done in
  advance.
