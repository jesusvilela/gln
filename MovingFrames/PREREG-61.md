# Pre-registration · phase 61: orbit splitting for every form

Written 2027-01-01 at 19114fa0b, before the proof.

* **P103:** K a field with 2 ≠ 0, G invertible symmetric of size n ≥ 1, N
  nilpotent and G-skew of type p. Some O(G)-conjugate of N is not
  SO(G)-conjugate to N iff all parts of p are even.

This removes "split form" from `splits_iff` and completes §60. n ≥ 1 is
needed: for n = 0 the right side holds and O(G) is trivial.

Control, over F₃ for I₃, I₄ and diag(1,1,1,−1): compute O- and SO-orbits
of every nilpotent. Predicted: an O-orbit splits, into two equal halves,
exactly for type [2,2] with G = I₄.
Kill: any other splitting.
