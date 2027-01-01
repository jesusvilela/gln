# Pre-registration · phase 50: kernel profiles classify nilpotents (P79)

Written 2027-01-01 at 6a0bc47b5, before the proof.

* **P79a:** if N has a Jordan basis of shape len, then
  dim range Nᵐ = Σᵢ (len i − m), truncated subtraction.
* **P79b:** if Σᵢ (len i − m) = Σᵢ (len′ i − m) for all m, and all lengths
  are positive, there is a bijection σ with len′(σ i) = len i.
* **P79c (classification):** for nilpotent N, N′ on the same
  finite-dimensional V over any field, N′ = e N e⁻¹ for some e ∈ GL(V)
  if and only if dim ker Nᵐ = dim ker N′ᵐ for every m.

Control, independent of the proof: enumerate every nilpotent matrix for
(n, q) = (3, 2), (3, 3), (4, 2), compute GL-orbits by closure under
elementary generators, and compare them with the profile classes. Predicted
number of orbits: 3, 3, 5 (partitions of n). Predicted number of
nilpotents: q^(n² − n).

Scope: this is GL conjugacy. It does not give O- or SO-conjugacy, so the
very even class statement stays open after it.
Kill: an orbit count that differs from the number of partitions.
