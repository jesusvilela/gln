# Pre-registration · phase 179: does the exponent depend on p mod 3? (prediction)

Written 2027-01-02 at e3450d3c2. The Taniguchi–Thorne partially-ramified
ratio r(p) does not depend on p mod 3. The Scholz link to Q(√−3d) (§150s)
could make it depend. [eisenstein_ram.c](eisenstein_ram.c) with T = −3
splits L into L₁ (primes p ≡ 1 mod 3) and L₂ (all other primes, 3
included). [eisenstein_ram2.py](eisenstein_ram2.py) then reports
"beta_small" as β₁ and "beta_large" as β₂. The old outputs are unchanged,
and the split was checked by hand on 3,000 d. The smoke run on d ≤ 4·10⁵
printed β₁ − β₂ = +0.88 ± 0.90 (seen, tiny). Fresh range:
2.8·10⁸ < d ≤ 3.6·10⁸, with L never computed there. The Eisenstein bits
were seen in aggregate in §165–§166.

* **P303 (no mod-3 dependence, as Taniguchi–Thorne predicts):**
  |β₁ − β₂| < 2 SE.
* Kill for P303: |β₁ − β₂| > 3 SE.

## Outcome (recorded after the run)

* **P303 held:** +0.91 SE. The kill did not fire.
