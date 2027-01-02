# Pre-registration · phase 148: the Eisenstein coefficient at d ≤ 2·10⁸ (prediction)

Written 2027-01-02 at 724aadfba, before any d > 2·10⁷. [eisenstein_fast.c](eisenstein_fast.c)
uses (2h − k)² − dk² = ±2·Q_{n+1}: the fundamental unit is reached when
Q = 2 again, and d is Eisenstein iff k is even, so only k mod 2 is tracked.
It agrees per d with the exact [eisenstein_disc.py](eisenstein_disc.py) on
all 20,263 d ≤ 2·10⁵. It reproduces every §146–§147 count exactly (30776,
31681, 31916, 136565, 137304, 137265, 138272).

Held-out range: 2·10⁷ < d ≤ 2·10⁸ (about 1.8·10⁷ d). The coefficients
0.201 and 0.220 differ there by about 9 SE.

* **P247:** the pooled count is within 3 SE of 1/3 − 0.201/d^{1/6}.
* **P248 (discriminator):** if it is within 3 SE of 0.201 and more than 3 SE
  from 0.220, the §146 drift is retired as a small-d effect. The reverse would
  mean the Breuer–Punch constant fails here. Otherwise it is inconclusive. The
  fitted coefficient is reported either way.

## Outcome (recorded after the run)

* **P247 held (narrowly):** −2.89 SE from 0.201.
* **P248:** +5.27 SE from 0.220, so the §146 value is retired.
* Fitted coefficient 0.2077 ± 0.0023; sub-bins 0.2073, 0.2050, 0.2048, 0.2145
  (± about 0.005).
