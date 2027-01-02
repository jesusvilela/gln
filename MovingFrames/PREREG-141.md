# Pre-registration · phase 141: the depth constant in a ring of unit index 3 (prediction)

Written 2027-01-02 at 122a839ba, before any ℤ[√5] depth data. By §139–§140,
in ℤ[√5] the unit u = ε² = 9+4√5 (ε = 2+√5 = φ³) is a cube whenever 3 | n.
So 3 | m = [G : ⟨−1, u⟩] exactly when 3 | n, and the Artin–Kummer factor at
3 becomes 1 − [3|n]/3 instead of 1 − [3|n]/9. The 2-obstruction is the §138
rule (−5/p) = (20/p) = 1, with the square law obstructing iff (N/p) = 1. The
ramified prime 5 is correlated with that rule, so the 2-, 3-, 5- and ℓ-parts
are averaged exactly over p mod 120ℓ ([real_constant5.py](real_constant5.py)).

* **P233:** for g = 4+√5, 6+√5, 2+3√5, 1+2√5, 7+2√5, 8+√5 (N = 11, 31, −41,
  −19, 29, 59), the maximal share over 10⁷ ≤ p < 4·10⁷ is within 3 SE of
  C = 0.719136, 0.719056, 0.719054, 0.719068, 0.719057, 0.719053. The
  generic-3-factor constants (0.815021, …, 0.814926) are rejected by more
  than 100 SE.
* **P234 (exact):** at every prime, 2 | m iff (−5/p) = (20/p) = 1 (the §138
  rule, now checked inside [real_depth_d.py](real_depth_d.py) for any D;
  this reproduces the D = 2 and D = 3 rules with 0 exceptions on p < 3·10⁵),
  and 3 | n ⇒ 3 | m. 0 exceptions for each g.

Kill: P233 or P234 failing.

## Outcome (recorded after the run)

* **P233 held:** +0.78, +0.73, −0.22, +0.73, +1.10, −0.06 SE against the
  index-3 constants; the generic constants are off by −283 to −284 SE.
* **P234 held:** 0 exceptions to both rules for each g.
