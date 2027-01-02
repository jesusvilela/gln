# Pre-registration · phase 171: does the genus split of ε matter? (prediction)

Written 2027-01-02 at e6d7ae4b2. For N(ε) = +1, (A − 2)(A + 2) = dB² splits
d = d₁d₂ with d₁ = gcd(A − 2, d). [eisenstein_split.c](eisenstein_split.c)
(d = pq only) matches every Eisenstein bit on d ≤ 10⁵ and the exact split
on all 713 d < 20,000. Only the class counts on d ≤ 10⁵ were looked at, not
the shares. Fresh range: 4.5·10⁸ < d ≤ 5·10⁸
([eisenstein_split.py](eisenstein_split.py)).

The test is orientation at fixed prime types: (5, 1) against (1, 5), and
(7, 3) against (3, 7) (d₁ mod 8, d₂ mod 8), pooled. The direction is not
predicted.

* **P292 (orientation matters):** |pooled z| > 3.
* **P293 (it does not):** |pooled z| < 2.
* Between 2 and 3: inconclusive.

## Outcome (recorded after the run)

* **P293 held:** pooled −0.0007 (−0.77 SE).
* Exploratory: (5,1) − (1,5) −2.94 SE; (7,3) − (3,7) +0.62 SE.
