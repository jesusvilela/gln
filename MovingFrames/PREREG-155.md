# Pre-registration · phase 155: a joint model for the Eisenstein share (prediction)

Written 2027-01-02 at bd5771771, before any d > 3·10⁶ with class numbers.
On the §154 data, [eisenstein_joint.py](eisenstein_joint.py) fits
share = 1/3 − c·d^{−1/6}, with c = α + β(ω − 1) + γ·min(v₃(h(−3d)), 2):

* joint: α = 0.0698, β = 0.0571, γ = 0.1298 (χ² 9.2 on 10 df);
* ω only: α = 0.1452, β = 0.0548 (χ² 62.0 on 11 df);
* v₃ only: α = 0.1371, γ = 0.1284 (χ² 23.0 on 11 df).

Fresh range: squarefree d ≡ 5 mod 8, 3 ∤ d, 3·10⁶ < d ≤ 4.5·10⁶. Cells
are (ω, min(v₃, 2)) with n ≥ 300.

* **P260:** with the joint coefficients fixed, the χ² over cells has p > 0.01.
* **P261:** the ω-only and v₃-only models, with their coefficients fixed, each
  have χ² higher than the joint model's by more than 10.

## Outcome (recorded after the run)

* **P260 held:** χ² 14.37 on 13 cells (p 0.35).
* **P261 failed in part:** ω-only 36.48 (Δ = 22.1, held); v₃-only 17.07
  (Δ = 2.7 < 10, failed).
