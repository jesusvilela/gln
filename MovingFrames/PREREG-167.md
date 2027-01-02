# Pre-registration · phase 167: does the cube effect fade like d^{−1/6}? (prediction)

Written 2027-01-02 at 465da58c0. §166 guessed a secondary-term effect that
fades like d^{−1/6}. Summary statistic: the least-squares slope of the
Eisenstein bit on K, the number of ℓ ∈ {3, 5, 7, 11, 13, 17, 19, 31, 37, 43}
at which ε is a cube, counting nontrivial conditions only
([eisenstein_scale.py](eisenstein_scale.py)). Low range: fresh
10⁶ < d ≤ 1.1·10⁷; no cube flags have been computed there. High range: the
§166 data, 3·10⁸ < d ≤ 4·10⁸.

Predicted ratio (low slope / high slope) = mean d^{−1/6} (low) / mean
d^{−1/6} (high), about 2.2.

* **P284:** the ratio is within 2 SE of that prediction.
* **P285 (kill for "constant effect"):** the ratio exceeds 1 by more than 3 SE.

## Outcome (recorded after the run)

* **P285 held:** ratio 2.285 ± 0.078 (+16.5 SE from 1).
* **P284 failed:** the prediction 2.030 is 3.3 SE low; θ = 0.1945 ± 0.0080.
* The "about 2.2" in the text above was an estimate made before computing.
  The criterion used is the computed 2.030. The exponent print line of the
  script was fixed after the run; its numbers are unchanged.
