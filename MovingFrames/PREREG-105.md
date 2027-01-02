# Pre-registration · phase 105: the undetermined unit orders (prediction)

Written 2027-01-02 at 8072a3a5f, before the run. In §103, ρ/r was
undetermined exactly when z is a fourth power and v = v₂(4B) ≥ 3. If each
further square root of z exists with probability ½ independently (the
random model, which survived §96–§98 and §104), then s − 2 is truncated
geometric on {0, …, v − 2}, and ρ/r = min(4, 2^{v−s}) gives:

* v = 3: ρ/r = 1 or 2, with probability ½ each.
* v ≥ 4: P(1) = P(2) = 2^{−(v−2)}, P(4) = 1 − 2^{−(v−3)}.

* **P175:** for the twelve g of §103 and p < 10⁶, pooled by v (v ≥ 7
  merged), a χ² goodness-of-fit test against these probabilities gives
  p > 0.001 for each v bucket and for the pooled sum.

Kill: any bucket, or the pooled statistic, with p < 0.001.

## Outcome (recorded after the run)

* **P175 held:** the p-values were 0.974 (v = 3), 0.514, 0.972, 0.511 and
  0.718 (v ≥ 7), and 0.947 pooled (χ² = 3.39, 9 dof), over 117,253 cases.
