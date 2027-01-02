# Pre-registration · phase 166: is every local cube condition informative? (prediction)

Written 2027-01-02 at 958699a11. §165: ε a cube at 3, or at split 7 or 13,
lowers the Eisenstein share. Where the cube condition is forced (inert
ℓ ≡ 1 mod 3), the share equals the overall mean. That argues against §165's
ramified-prime explanation of ω, since the condition is forced at ℓ | d too.
[eisenstein_cube2.c](eisenstein_cube2.c) agrees with eisenstein_cube.c on
all 10,134 d ≤ 10⁵. [eisenstein_cube2.py](eisenstein_cube2.py) analyses it.
Fresh range: squarefree d ≡ 5 mod 8, 3·10⁸ < d ≤ 4·10⁸.

* **P280:** for each split ℓ ∈ {7, 13, 19, 31, 37, 43}, a cube lowers the
  share by more than 3 SE.
* **P281:** for each inert ℓ ∈ {5, 11, 17} (ℓ ≡ 2 mod 3, nontrivial), a cube
  lowers the share by more than 3 SE.
* **P282 (dose):** with k = the number of ℓ ∈ {7, 13, 19, 31} at which ε is a
  cube, the share falls strictly for k = 0, 1, 2, ≥ 3, and k = 2 is more than
  3 SE below k = 0.
* **P283 (forced cubes carry no information):** at fixed ω, having a prime
  factor ≡ 1 mod 3 changes the share by less than 2 SE (pooled).

## Outcome (recorded after the run)

* **P280 held** (−20.0 … −14.0 SE). **P281 held** (−21.9, −19.7, −17.7 SE).
* **P282 held:** 0.3290 > 0.3244 > 0.3167 > 0.2967; k = 2 at −24.3 SE.
* **P283 held:** −0.27 SE pooled.
* Deviation: eisenstein_cube2.c always prints per-d lines; the `--list`
  wording in its comment is vestigial.
