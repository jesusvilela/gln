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

## Outcome (recorded after the run)

* **P62 held:** `lie_Nm`.
* **P63 held:** `low_le_canon`, via `range_le_piece` with the pre-registered
  factorizations (T₁ = dg 0 (dg a 0) and T₂ = dg 0 (dg 0 (−J))), plus
  `a36_sq` and `J_sq`.
* **P64 held:** `canon_Nm`, via `canon_half` with toBilin'(split)
  (`skew_of_lie`, and nondegeneracy from det split = ε).
* **P65 held:** `mixed_obstruction`. Standard axioms only.
* The kill was not triggered; the BilinForm bridge was cheap.
* Control: `mixed_control.py` over 𝔽₁₂₇, seed 127127. Types [4,4,2,2],
  [4,4,2,2,2,2] and [4,4,4,4,2,2]; L(N) = low in each; family parity
  = det Y on 40/40 at (1,1).
* Failed compiles: a missing BilinearForm import, lemma namespaces
  (`dotProduct_neg`, `LinearMap.BilinForm.nondegenerate_…`), unused simp
  arguments, and `set` hiding `Nb` from rewriting.
* Still open: the Jordan type of this witness is measured only. Very even
  classes with three or more distinct part sizes, such as [6,6,4,4,2,2],
  need a further block. The general class needs Jordan theory.
