# Pre-registration · phase 169: do large ℓ stop decaying? (prediction)

Written 2027-01-02 at a6df37a3d. Exploratory, on §166 and §168 data (seen):
from 3.5·10⁸ to 10⁹ the cube effect at ℓ ≤ 19 fell roughly like d^{−1/6},
but at ℓ = 31, 37 and 43 it did not fall. Group test in
[eisenstein_lgroups.py](eisenstein_lgroups.py): reference = §166 data, and
the prediction is the reference scaled by the ratio of mean d^{−1/6}. On the
seen §168 data: small group −0.32 SE and large group −2.94 SE.

Fresh range: 1.03·10⁹ < d ≤ 1.09·10⁹ (`--seg`).

* **P288:** the small group {3, 5, 7, 11, 13, 17, 19} is within 2 SE of its
  d^{−1/6}-scaled prediction.
* **P289:** the large group {31, 37, 43} is more negative than its
  d^{−1/6}-scaled prediction by more than 2 SE.

## Outcome (recorded after the run)

* **P288 held:** +0.45 SE. **P289 failed:** −0.50 SE.
* Pooled slope −0.00523 ± 0.00017; the §168 window differs by 2.7 SE.
* Disclosure: the "seen" numbers in the text above were first typed from
  memory, then corrected to the computed values before the commit.
