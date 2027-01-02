# Pre-registration · phase 147: which coefficient, 0.201 or 0.220? (prediction)

Written 2027-01-02 at a7a92d377, before any d > 3·10⁶. §146 fitted the
d^{−1/6} coefficient on 10⁴ < d ≤ 3·10⁶ as 0.220 ± 0.009. Breuer–Punch
(fit to 10¹¹) give 0.201. On the held-out range 3·10⁶ < d ≤ 2·10⁷
(about 1.7·10⁶ squarefree d ≡ 5 mod 8), the two predictions differ by
about 3.5 SE in the pooled share.

* **P245:** the pooled Eisenstein count is within 3 SE of 1/3 − 0.201/d^{1/6}.
* **P246 (discriminator):** if the count is within 3 SE of 0.201 and more than
  3 SE from 0.220, the §146 drift is a small-d effect and retired. The
  reverse would mean Breuer–Punch's constant does not describe this range.
  Otherwise it is inconclusive.

Run with [eisenstein_disc.py](eisenstein_disc.py) (optional third argument
C1), once with C1 = 0.201 and once with 0.220.

## Outcome (recorded after the run)

* **P245 held:** −1.94 SE from the 0.201 formula.
* **P246 inconclusive:** +1.70 SE from 0.220, so neither coefficient is excluded.
  Fitted coefficient on this range: 0.2111 ± 0.0052.
