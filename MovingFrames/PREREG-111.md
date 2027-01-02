# Pre-registration · phase 111: the average depth E[r(p)/B] (prediction)

Written 2027-01-02 at 4b899ad24, before any mean depth has been computed.
This is a Stephens-type constant (average multiplicative order, classical),
so no novelty is claimed for the method.

Model (every ingredient from earlier phases):
* odd q ≠ ℓ: the Artin local factor 1 − q/(q³ − 1);
* q = ℓ: ℓ | B only when (ℓ/p) = 1 (§108), so the factor is
  1 − 2ℓ/(ℓ³ − 1) on that half and 1 on the other;
* 2-part of r/B: 2^{−min(s, v−2)} (§106). For B odd this is 1. For B even
  with (ℓ/p) = −1 it is 1. For B even with (ℓ/p) = +1, s follows the
  random higher bits of §105, with mean 3/7 over v.

  E[r/B] = C'_ℓ · [½(1 − f) + ¼ + ¼(1 − 2f)·3/7],
  f = ℓ/(ℓ³ − 1),  C'_ℓ = ∏_{q odd, q ≠ ℓ}(1 − q/(q³ − 1)).

Evaluated numerically (primes q < 10⁷): **0.695992 for ℓ = 5** and
**0.691838 for ℓ = 13**.

* **P184:** the sample mean of r(p)/B over primes p < 2·10⁷ (ℓ = 5) and
  p < 10⁷ (ℓ = 13) is within 3 SE of the prediction, with SE taken from
  the sample standard deviation.

Kill: either outside 3 SE.

## Outcome (recorded immediately after the runs, before diagnosis)

* **P184 killed for ℓ = 5:** the mean r/B was 0.697581 over 1,270,605
  primes below 2·10⁷, against 0.695992 predicted, **+4.89 SE**
  (SE 0.000325).
* ℓ = 13 held: 0.692038 vs 0.691838, +0.45 SE (664,577 primes).
