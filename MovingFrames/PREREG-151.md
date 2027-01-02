# Pre-registration · phase 151: is the ω effect carried by small prime factors? (prediction)

Written 2027-01-02 at 7c0a4711d, before any d > 5·10⁷. Candidate picture,
not derived: the x^{5/6} term in the cubic-field counts carries local factors
at the ramified primes, so each prime q | d shifts the coefficient by an
amount that fades as q grows. If so, the ω trend of §150 comes from small
prime factors. A d whose prime factors are all large should behave like a
prime.

[eisenstein_fast.c](eisenstein_fast.c) `--omega` now also splits by the
class of the smallest prime factor: 3 (class 1), 5–100 (class 2), 100–1000
(class 3), > 1000 (class 4). It was smoke-tested on d ≤ 2·10⁴ only.

Held-out range: 5·10⁷ < d ≤ 10⁸, squarefree, d ≡ 5 mod 8, with
c = (n/3 − E)/Σ d^{−1/6}.

* **P253:** c for ω = 2 with both factors above 1000 (class 4) is within
  3 SE of c₁ (the primes, same run).
* **P254:** c for ω = 2 with 3 | d (class 1) exceeds the class-4 value by
  more than 3 SE.

Kill: P253 failing (then large factors matter too, and the picture is wrong).
