# Pre-registration · phase 97: is the Wieferich quotient uniform? (measured)

Written 2027-01-02 at 9c7df2206, before computing any quotient.
The 1/p heuristic (§80–§88) assumes the following. At a split prime
p = ππ̄ with B = (p−1)/4 and a unit u with p | g^B·u − ḡ^B, put
D = (g^B·u − ḡ^B)/p. Then v = D mod π is uniform on F_p. (D is
determined by v, because D = −u·D̄, as in `conj_rel`.) p is exceptional
iff v = 0.

* **P163:** for ℓ = 5 and the split primes p < 2·10⁶, v/p is uniform on
  [0, 1). In 20 equal bins, χ² on 19 df has p-value > 0.001.
* **P164:** the same for ℓ = 13.

Kill: either χ² p < 0.001. That would be a bias the heuristic ignores.
The unit u is fixed by the collision; the choice of π (via a square root of
−1) is made once per p, and it does not change whether v is uniform.

## Outcome (recorded after the run)

* **P163 held:** χ² = 16.6, p ≈ 0.61.
* **P164 held:** χ² = 22.4, p ≈ 0.27. The single v = 0 is p = 73,
  agreeing with §80.
