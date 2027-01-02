# Pre-registration · phase 140: the cube rule is the unit index (prediction)

Written 2027-01-02 after phase 139, before any prime computation for
d > 50. The rule was found post hoc in §139 and is tested here on new d.

**Rule.** For squarefree d, the norm-one unit u of ℤ[√d] is a cube in G at
every prime (with 3 | n) iff the unit index [O_K^× : ℤ[√d]^×] is 3, i.e.
ε = ±η³ with η = (a + b√d)/2, a, b odd. Otherwise the cube share is 1/3.
[unit_index.py](unit_index.py) decides the index exactly from units alone.
For 51 ≤ d ≤ 200 the index-3 d are 53, 61, 69, 77, 85, 93, 109, 133, 149,
157, 165, 173, 181.

* **P231 (exact):** for those 13 d, u^{n/3} = 1 at every prime 5 ≤ p < 2·10⁵
  with 3 | n, p ∤ d(2 + tr u): cube share exactly 1.
* **P232:** for every other squarefree d in [51, 200], the cube share is within
  3 SE of 1/3 (for about 80 d, around 0.2 chance exceedances are expected;
  any are reported).

Kill: any exception to P231, or a P232 value above 0.5 (that would be an
unexplained law).

## Outcome (recorded after the run)

* **P231 held:** all 13 index-3 d have cube share exactly 1.
* **P232 held:** 78 other d, max |deviation| 1.6 SE, none above 0.5.
