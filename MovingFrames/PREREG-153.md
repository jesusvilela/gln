# Pre-registration · phase 153: the Eisenstein bit against 3-torsion (prediction)

Written 2027-01-02 at da59a00f0. The Breuer–Punch heuristics involve the
3-torsion of Cl(O_K). As a computable proxy, [eisenstein_h3.c](eisenstein_h3.c)
uses 3 | h(−3d) for the imaginary field Q(√−3d), taking 3 ∤ d so that −3d
is fundamental. By Scholz reflection the 3-ranks of Q(√d) and Q(√−3d) differ
by at most 1. Class numbers were checked on d = 5, 13, 29, 37, 53 against a
brute-force count.

Held-out range: squarefree d ≡ 5 mod 8, 3 ∤ d, 2·10⁴ < d ≤ 10⁶. The
coefficient is c = (n/3 − E)/Σ d^{−1/6}.

* **P256 (two-sided):** the Eisenstein coefficient differs between 3 | h(−3d)
  and 3 ∤ h(−3d) by more than 3 SE (pooled over ω).
* **P257 (mediation):** within the stratum 3 ∤ h(−3d), c(ω = 3) − c(ω = 1)
  is still above 2 SE. If it is not, the ω trend may be carried by 3-torsion.
  Power is limited at this range, and that is noted in advance.

## Outcome (recorded after the run)

* **P256 held:** c = 0.126 ± 0.018 (3 ∤ h) against 0.334 ± 0.022 (3 | h),
  +7.16 SE.
* **P257 held (barely):** c₃ − c₁ = 0.112 (+2.13 SE) within 3 ∤ h, and 0.153
  (+2.41 SE) within 3 | h.
