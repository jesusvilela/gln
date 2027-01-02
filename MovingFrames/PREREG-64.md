# Pre-registration · phase 64: which moduli attain the ray depth bound

Written 2027-01-01 at c17828b44, before the proof.

§63 found a family attaining the §21 bound, and its control listed 25
tight moduli up to 2000, only 8 of them in that family (3, 7, 13, 31, … left
unexplained). Write (2+i)^j = a_j + b_j i.

* **P108 (criterion):** for M prime to 5 and any j, the ray labels of
  (2+i)^j and (2−i)^j mod M are equal iff M divides one of
  2a_j, 2b_j, a_j + b_j, a_j − b_j.
  (The four numbers are the contents of z̄ − u z for the four units u.)
* **P109 (classification):** for M prime to 5 with 4·5^B < M², some ideal
  of norm 5^(B+1) other than (2+i)^(B+1) shares its label iff M divides
  one of 2a, 2b, a+b, a−b at j = B+1. With §24 this says exactly which M
  attain the bound.

Exploratory check already run (so this is not blind): the criterion
agreed with brute-force collision for every M ≤ 3000 prime to 5 and
j < 40, and its tight list up to 2000 equals §63's list plus M = 2, which
§63's script skipped because 2 has no admissible B.

Control (to add): `tight_control.py` recomputes, independently of the
criterion, the tight set up to 5000 by brute force on ideals of norm
5^(B+1), all monomials, not only (2−i)^j, and compares with the criterion.
Kill: any mismatch.

Scope: classification of when one bound is attained. It gives no formula
for the typical depth.

## Outcome (recorded after the run)

* **P108 held:** `collide_iff`. **P109 held:** `tight_iff`. Standard
  axioms only.
* Control `tight_control.py`: brute force on all ideals of norm 5^(B+1)
  agrees with the criterion for all 3998 moduli 3–5000 prime to 5; 29 are
  tight. Kill not triggered.
* §63's README paragraph, which left 17 tight moduli unexplained, now
  points here.
* Failed compiles: two. The first had unit bounds nlinarith could not
  find, a looping simp_all, wrong lemma names (`re_star`, not `star_re`)
  and a dvd rewrite. The second lacked a cancellation instance on the ray
  group, as in Phase 53.
