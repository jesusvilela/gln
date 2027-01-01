# Pre-registration · phase 70: the exact test behind the 463 search

Written 2027-01-01 at b58877c1d, before the proof.

§69's search decided r(p²) = r(p) by one collision test mod p² at depth
B = (p ∓ 1)/4, arguing from proved divisibilities in prose.

* **P120:** for a prime p ≠ 5 and 0 < B < p with r(p) | B:
  r(p²) = r(p) iff (2+i)^B and (2−i)^B collide mod p².
* **P121:** instantiated: for p ≡ 3 mod 4 with B = (p+1)/4, and for
  p ≡ 1 mod 4, p ≠ 5 with B = (p−1)/4, r(p²) = r(p) iff p² divides
  2a, 2b, a+b or a−b, where (2+i)^B = a + bi.

Kill: an extra hypothesis is needed. No new control: this formalizes
the argument the search already used; its numerical content is §69's.

## Outcome (recorded after the run)

* **P120 held:** `exceptional_iff`, through the arithmetic lemma
  `key_arith`. **P121 held:** `exceptional_iff_three`,
  `exceptional_iff_one`. No extra hypotheses. Standard axioms only.
* Failed compiles: two. `set` abbreviations did not match the proof terms
  syntactically, fixed by an abstract arithmetic lemma; then an
  unnecessary case split tripped the linter.
