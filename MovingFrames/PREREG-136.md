# Pre-registration · phase 136: ℤ[√3], a unit of norm +1 (prediction)

Written 2027-01-02 at eeb52ee64, before any ℤ[√3] data. The archive has no
ℤ[√3] work.

**Derivation.** ε = 2+√3 = (1+√3)²/2, with N(1+√3) = −2. So ε is a square
in G iff (2/p) = −1 at inert p and (2/p) = +1 at split p. Together with
4 | n, the 2-part of G/H_p (H_p = ⟨−1, ε⟩) is nontrivial iff p ≡ 1 or 19
mod 24, where the square law obstructs iff (N(g)/p) = 1. The 2-, 3- and
ℓ-parts are averaged exactly over p mod 96ℓ; q ≥ 5 give Artin–Kummer
factors ([real_constant3.py](real_constant3.py)). The 3-part turns out not
to shift the constant: away from ℓ, C = 0.813752, the same as ℤ[√2].
[real_depth_d.py](real_depth_d.py) generalises
[real_depth.py](real_depth.py) and reproduces it exactly for D = 2.

* **P224:** for g = 4+√3, 7+2√3, 1+2√3, 2+3√3, 8+√3, 10+3√3
  (N = 13, 37, −11, −23, 61, 73), the maximal share over 10⁷ ≤ p < 4·10⁷
  is within 3 SE of C = 0.813809, 0.813754, 0.813746, 0.813751, 0.813752,
  0.813752.
* **P225 (exact):** 2 | [G : H_p] iff p ≡ 1 or 19 mod 24, with 0 exceptions.
  The ℤ[√2] rule (p ≡ 1 mod 8) has the same density, so only this exact
  check separates the two derivations.
* **At stake:** if ε were biased as a cube (ζ₃ lies in Q(√3, i)), the 3-factor
  would move C by several percent, hundreds of SE.

Kill: P224 or P225 failing.

## Outcome (recorded after the run)

* **P224 held:** +0.42, +0.31, +0.20, +0.63, +0.60, −0.14 SE (SE 0.000293).
* **P225 held:** 0 exceptions for each of the six g.
