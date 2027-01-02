# Pre-registration · phase 178: one exponent for all primes? (prediction)

Written 2027-01-02 at ce796cf4e. §175–§177 fit c = A·exp(βL), L = Σ_{p|d}
log r(p), with β ≈ 1.2 not 1. Either every prime factor's ratio is stretched
by the same power, or the excess sits in small primes. A missing lower-order
local term would grow like p^{−2/3} and matter most at small p. Here L is
split into Ls (p < 30) and Ll (the rest), and
[eisenstein_ram2.py](eisenstein_ram2.py) fits c = A·exp(βs·Ls + βl·Ll) on
composite d. [eisenstein_ram.c](eisenstein_ram.c) gains an optional T
argument; without it the output is byte-identical to before (checked on d ≤
10⁵). Fresh range for L: 2·10⁸ < d ≤ 2.8·10⁸. Eisenstein bits there were
seen in aggregate in §165. The smoke run on d ≤ 4·10⁵ printed the fit lines
(βs − βl = +0.29 ± 0.89). The expected SE of the difference is about 0.1–0.2.

* **P301 (one exponent):** |βs − βl| < 2 SE.
* **P302:** βl > 1 by more than 1 SE. This tests whether large primes share
  the excess.
* If P301 fails with βs > βl, that points to a missing small-p term.

## Outcome (recorded after the run)

* **P301 held:** +0.26 SE.
* **P302 held:** βl = 1.175 ± 0.156, 1.12 SE above 1.
