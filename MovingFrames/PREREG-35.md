# Pre-registration · phase 35: the [2,…,2] obstruction in every SO(2n)

Written 2027-01-01 at 6798342ba, before any Lean proof, under the open
goal. **Disclosure:** a throwaway probe was run first, at 2n = 4 and 8,
on the construction below. It showed S·C(N₁) = C(N₁) and
S·C(N₂) = −C(N₂), with rank C = 1. The probe motivated this file and is
not counted as evidence. A fresh control runs after the proof.

## Construction

On Fin (n+n), take the split form G (Phase 33, pairing i ↔ i+n) and any
a : n×n with aᵀ = −a and det a a unit. Let N₁ send e_(n+j) to
Σ_i a(i, j) e_i and kill e_0, …, e_(n−1). Let N₂ = P N₁ P, where P swaps
e_0 and e_n.

## Predictions (Lean)

* **P39:** N₁ ∈ so(G), N₁² = 0, and P ∈ O(G) with det P = −1.
* **P40 · the invariant is general:** if S·C_n(N) = c·C_n(N), then
  S·C_n(XNX⁻¹) = c·C_n(XNX⁻¹) for X in SO(G), and
  S·C_n(PNP) = −c·C_n(PNP). This uses only Phases 33–34.
* **P41 · computation:** S·C_n(N₁) = C_n(N₁), and the (low, high) entry
  of C_n(N₁) is det a.
* **P42 · theorem:** if 2 ≠ 0 in a domain, or more generally if 2·det a ≠ 0,
  then no X with Xᵀ G X = G and det X = 1 satisfies X N₁ = N₂ X.

Instances: a = [[0,1],[−1,0]] recovers SO(4), and its block sum gives
SO(8). A skew a with unit determinant requires n even when 2 ≠ 0, so this
is the [2,…,2] class of SO(4k).

## Kill and fallback

If P41 resists for general n, fall back to explicit n = 2 and n = 4 with
the general P40, and record the failure. Out of scope: the other very even
classes, such as [4,4], in Lean. Their separation stays measured.
