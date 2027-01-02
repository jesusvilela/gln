# Pre-registration · phase 168: does the decay continue to d ~ 10⁹? (prediction)

Written 2027-01-02 at f285c66b5. [eisenstein_cube2.c](eisenstein_cube2.c)
gains `--seg`, a squarefree sieve on [DLO, DHI] only, with ω and p₁ reported
as −1. It agrees with the full mode on all 10,134 d ≤ 10⁵. Range: fresh
10⁹ < d ≤ 1.03·10⁹, 3,039,625 d, mean d^{−1/6} = 0.031545 (computed without
Eisenstein data).

Fitted through the two §167 points, the power law (θ = 0.1945) predicts a
slope per cube of −0.00526. The model a·d^{−1/6} + b·d^{−1/3} predicts
−0.00532. These differ by 5·10⁻⁵, far below the expected SE (about 2.4·10⁻⁴),
so **this phase cannot tell the two models apart**. It tests only whether
the decay continues.

* **P286:** the slope is within 2.5 SE of −0.0053.
* **P287:** it is above (smaller in size than) the §166 value −0.00648 by
  more than 2 SE.

## Outcome (recorded after the run)

* **P286 failed:** −0.00599 ± 0.00023, −3.0 SE from −0.0053.
* **P287 failed:** +1.86 SE from −0.00648 (the bar was 2).
