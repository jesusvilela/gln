# Pre-registration · phase 183: the exponent with and without 3-torsion (prediction)

Written 2027-01-02 at 3aa9601c8. Could β ≈ 1.25 come from mixing with
3-torsion? d is split by whether 3 | h(−3d). By Scholz, 3 ∤ h(−3d) forces
3 ∤ h(d). [eisenstein_ram3.py](eisenstein_ram3.py) joins the
[eisenstein_h3b.c](eisenstein_h3b.c) output (which skips 3 | d) with the
L values from [eisenstein_ram.c](eisenstein_ram.c), checks that the two
kernels agree on the Eisenstein bit, and hands each group to
[eisenstein_ram.py](eisenstein_ram.py). Range: 1.2·10⁸ < d ≤ 1.6·10⁸. The
Eisenstein bits and L there were seen in §177. h(−3d) was never computed
there, so the split is unseen. The smoke run on (1.2·10⁸, 1.205·10⁸]
checked only the join.

* **P309 (common exponent):** |β₀ − β₁| < 2 SE, where β₀ is for 3 ∤ h(−3d),
  β₁ for 3 | h(−3d), and the SE is the combined Δχ² = 1 half-widths.
* **P310 (the excess does not come from 3-torsion):** β₀ exceeds 1 by more
  than one half-width.

## Outcome (recorded after the run)

* **P309 held:** +0.32 SE.
* **P310 failed:** β₀ = 1.230 (0.895–1.555). The test was underpowered.
