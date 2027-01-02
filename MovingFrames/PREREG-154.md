# Pre-registration · phase 154: more 3-torsion, fewer Eisenstein d? (prediction)

Written 2027-01-02 at ff2e553a6, before any d > 10⁶. §153: d with
3 | h(−3d) are less often Eisenstein (+7.2 SE in c). Held-out range:
squarefree d ≡ 5 mod 8, 3 ∤ d, 10⁶ < d ≤ 3·10⁶
([eisenstein_h3.c](eisenstein_h3.c) `--list`, aggregated by
[eisenstein_v3.py](eisenstein_v3.py)).

* **P258 (replication):** c(3 | h) − c(3 ∤ h) > 3 SE.
* **P259 (dose):** among d with 3 | h(−3d), the Eisenstein share for
  9 | h(−3d) is lower than for v₃(h) = 1, by more than 2 SE.

## Outcome (recorded after the run)

* **P258 held:** c = 0.138 (3 ∤ h) against 0.312 (3 | h), +6.54 SE.
* **P259 held:** share 0.2971 (9 | h, 22,185 d) against 0.3097 (v₃ = 1), +3.31 SE.
