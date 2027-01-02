# Pre-registration · phase 150: the Eisenstein share by number of prime factors (prediction)

Written 2027-01-02 at 7679a4669. §149 found primes closer to 1/3 than
squarefree d overall (coefficients 0.150 vs 0.208). I offered a heuristic
(more prime factors, more class-group structure, further from 1/3). It has
not been derived, and genus theory controls the 2-part, not the 3-part. This
phase measures the dependence on ω(d) directly. Development data is d ≤ 2·10⁴
only ([eisenstein_fast.c](eisenstein_fast.c) `--omega`, checked against a
Python ω count there).

Held-out range: squarefree d ≡ 5 mod 8, 10⁷ < d ≤ 5·10⁷. For each ω, the
coefficient is c_ω = (n/3 − E)/Σ d^{−1/6}.

* **P251:** c_1 matches the prime value: within 3 SE of 0.148.
* **P252 (directional):** c_1 < c_2 < c_3, each step by more than 2 SE of the
  difference. If this fails, the heuristic is retired.
* The values of c_4 and above are reported. No prediction is made for them.
