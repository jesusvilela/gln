# Pre-registration · phase 68: the depth across coprime moduli

Written 2027-01-01 at 754ef4e26, before the proof.

For M, N coprime to each other and to 5, with L = lcm(r(M), r(N)):

* **P115:** L | r(MN) | 4L. Lower: a collision mod MN is one mod M and
  mod N. Upper: collisions at depth L mod M and mod N may use different
  units, but fourth powers of units are 1, so (2+i)^(4L) ≡ (2−i)^(4L)
  mod M and mod N, hence mod MN.
* **P116 (measured):** all three ratios r(MN)/L ∈ {1, 2, 4} occur.

Exploratory check already run (not blind): for the 323 coprime pairs
with MN < 400, the ratio was 1 (118), 2 (97), 4 (108), never anything else.

Control: `lcm_control.py` recomputes r by direct iteration (not the §64
criterion) for coprime pairs with MN < 3000 and checks L | r(MN) | 4L.
Kill: a pair where it fails.

Scope: this reduces r to prime powers up to a factor of 4; it does not
compute r at prime powers.
