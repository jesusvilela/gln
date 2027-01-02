# Pre-registration · phase 156: is the ω trend a proxy for 3-torsion at d ~ 10⁸? (prediction)

Written 2027-01-02 at 1945fd65e. At d ≈ 4·10⁶, v₃(h(−3d)) absorbed most of
the ω signal (§155). [eisenstein_h3b.c](eisenstein_h3b.c) computes h(−3d)
by enumerating divisors from a smallest-prime-factor table. It agrees line
for line with eisenstein_h3.c on all 15,190 d ≤ 2·10⁵. A timing run on
10⁸ < d ≤ 10⁸ + 5·10⁴ looked only at the line count (3,802), not at the data.

Range: squarefree d ≡ 5 mod 8, 3 ∤ d, 10⁸ < d ≤ 1.16·10⁸ (about 1.2·10⁶ d).
[eisenstein_beta.py](eisenstein_beta.py) fits, on this range, the ω slope β
in the ω-only model (β_ω) and in the joint model with v₃ (β_J), with WLS
standard errors.

* **P262 (proxy):** β_J < β_ω/2, with β_ω − β_J > 2·SE(β_J). Then the ω trend
  is mostly a 3-torsion proxy at this size.
* **P263 (independent):** |β_ω − β_J| < 2·SE(β_J). Then ω acts on its own.
* Neither: inconclusive. Also reported: whether β_ω is within 2 SE of the
  §150–§152 slope of about 0.055.

## Outcome (recorded after the run)

* **P263 held:** β_J = 0.0370 ± 0.0096, β_ω = 0.0365 ± 0.0096. P262 failed.
* β_ω is 1.93 SE below 0.055. γ = 0.1196 ± 0.0122. The joint χ² is 11.1 on 12 df.
