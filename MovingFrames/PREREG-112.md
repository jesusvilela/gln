# Pre-registration · phase 112: the average depth with the quartic entanglement (held out)

Written 2027-01-02 after the §111 kill and its post hoc diagnosis, before
the runs below. Diagnosis: ℓ | B means εp ≡ 1 mod ℓ, a fourth power, so by
§101 z is a fourth power whenever ℓ | B and 8 | p − ε. So ℓ-divisibility
and the 2-adic bits are entangled. In the B-even, (ℓ/p) = +1 branch:
* with probability 2/(ℓ−1), ℓ | B, s ≥ 2, and the ℓ-part has its
  conditional Artin mean;
* otherwise ℓ ∤ B, and z is a fourth power with probability
  π₄ = ((ℓ−1)/4 − 1)/((ℓ−1)/2 − 1). For ℓ = 5 this is 0.

The script is `mean_depth.py`, which evaluates the model exactly. Its
predictions: **0.697202 (ℓ = 5)**, **0.691652 (ℓ = 17)**,
**0.691323 (ℓ = 29)**. The post hoc fits (ℓ = 5: +1.17 SE; ℓ = 13:
+0.06 SE) do not count.

* **P185:** on data where no mean depth has been computed, the sample
  mean is within 3 SE of the revised prediction:
  (a) ℓ = 5 on [2·10⁷, 5·10⁷);
  (b) ℓ = 17 and (c) ℓ = 29, each on p < 10⁷.
* **P186 (discriminating):** on (a), the §111 prediction 0.695992 is more
  than 3 SE away.

Kill: any of (a)–(c) outside 3 SE, or P186 failing.

## Outcome (recorded after the run)

* **P185 held:** (a) ℓ = 5: 0.697272 vs 0.697202, +0.25 SE (1,730,527
  primes); (b) ℓ = 17: −0.12 SE; (c) ℓ = 29: +0.97 SE.
* **P186 held:** the §111 model is +4.59 SE off on (a).
