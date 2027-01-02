# Pre-registration · phase 186: β and A by d mod 3 (prediction)

Written 2027-01-02 at d35700585. The prime 3 is split in Q(√d) when
d ≡ 1 mod 3, inert when d ≡ 2 mod 3, and ramified when 3 | d. So the
local factor at 3 should change A, not the per-prime exponent over the
other primes. Fresh range 8·10⁸ < d ≤ 8.8·10⁸ (about 8·10⁶ d,
[eisenstein_ram.c](eisenstein_ram.c) in 4-column mode). Each class
d ≡ 0, 1, 2 mod 3 goes to [eisenstein_ram.py](eisenstein_ram.py)
separately.

* **P316:** the three β agree: every pairwise difference is < 2 SE
  (combined half-widths).
* **P317:** A differs between d ≡ 1 and d ≡ 2 mod 3 by more than 10%. This
  is exploratory in direction; its size is pre-registered.

## Outcome (recorded after the run)

* **P316 held:** largest gap 1.45 SE.
* **P317 held:** A is 0.146 against 0.173, an 18% difference.
* Exploratory: the pooled β on this range is 0.940 (0.820–1.055).
