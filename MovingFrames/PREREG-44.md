# Pre-registration · phase 44: a mixed very even obstruction, [4^(2k), 2^(2j)]

Written 2027-01-01 at 8eae5c169, before any Lean proof, under the open
goal. **Disclosure:** a throwaway probe over 𝔽₁₀₁ showed that the
construction below is in so(G), with Jordan types [4,4,2,2],
[4,4,2,2,2,2] and [4,4,4,4,2,2] for (k, j) = (1,1), (1,2), (2,1).

Construction on low ⊕ high, with low = (Fin(2k) ⊕ Fin(2k)) ⊕ Fin(2j):
A = diag(Aq k, 0), B = diag(Bq k, J j), N = Nb A B.

## Predictions (Lean, over a field with 2 ≠ 0)

* **P62:** N ∈ so(split), via `lie_Nb`, since B is skew.
* **P63:** range N₁(1) ≤ L(N). The first block of low lies in
  im N² ∩ ker N², using N² = N₁(diag(a, 0)) with a² = 1. The J-block
  lies in im N ∩ ker N, using J² = −1. Both are checked by explicit
  factorizations N²·T₁ = N₁(Π₁) and N·T₂ = N₁(Π₂), and by N² N₁(Π₁) = 0
  and N N₁(Π₂) = 0.
* **P64:** L(N) = range N₁(1), by P63 and `canon_half`, taking
  B = toBilin' (split).
* **P65:** N and PNP are not SO-conjugate, by `not_SO_of_canon`.

Control after the proof: `mixed_control.py` over 𝔽₁₂₇ with a fresh seed
checks Jordan types and dim L = n on these instances, and the family
parity on random conjugates. The Jordan type is measured, not proved, in
this cycle.

Kill: if bridging the Matrix nondegeneracy and skewness to the BilinForm
API costs more than the rest, record it and ship P62–P63.
