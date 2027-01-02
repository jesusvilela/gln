# Pre-registration · phase 152: the Eisenstein coefficient and the unit's norm (prediction)

Written 2027-01-02 at 9c3bab08e, before any d > 10⁸. §151 found that the
coefficient tracks ω(d), not the size of the factors. Genus theory fixes the
narrow 2-rank at ω − 1. The ordinary class group equals the narrow one iff
N(ε_d) = −1. So within fixed ω, the sign of N(ε_d) separates two 2-ranks of
the ordinary class group. [eisenstein_fast.c](eisenstein_fast.c) reads the
sign from the parity of the continued-fraction step count. It agrees per d
with the exact script on all 20,263 d ≤ 2·10⁵, for both the sign and the
Eisenstein bit.

Held-out range: 10⁸ < d ≤ 1.5·10⁸.

* **P255:** within ω = 2 and within ω = 3, the coefficient differs between
  N(ε) = +1 and N(ε) = −1 by more than 3 SE (either direction). That would
  support an ordinary-class-group link. If both differences are within 2 SE,
  the link is not supported at this power. In between is inconclusive.
* No direction is predicted.

## Outcome (recorded after the run)

* **P255: link not supported.** The differences (+1 minus −1) are −0.62 SE
  (ω = 2) and −1.52 SE (ω = 3), both within 2 SE. ω = 4 gives −0.08 SE.
