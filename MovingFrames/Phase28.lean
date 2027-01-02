import MovingFrames.Phase02
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Phase 28. The standard representation is blind to orthogonal frame
changes, in every dimension. Any X with Xᵀ G X = G carries so(G) to itself
and preserves every layer. For the split form on R^(n+1 ⊕ n+1) the swap
of one coordinate pair is such an X with determinant −1. -/

namespace MovingFrames.Orth
open Matrix

section General
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Membership in the Lie algebra of the form G. -/
def Lie (G A : Matrix ι ι F) : Prop := Aᵀ * G + G * A = 0

/-- Conjugation by an orthogonal unit preserves the Lie algebra. -/
theorem conj_lie {G N : Matrix ι ι F} (X : (Matrix ι ι F)ˣ)
    (hX : X.valᵀ * G * X.val = G) (hN : Lie G N) :
    Lie G (X.val * N * X.inv) := by
  set Y := X.inv
  have XY : X.val * Y = 1 := X.val_inv
  have YX : Y * X.val = 1 := X.inv_val
  have h1 : X.valᵀ * G = G * Y := by
    calc X.valᵀ * G = X.valᵀ * G * (X.val * Y) := by rw [XY, Matrix.mul_one]
      _ = G * Y := by rw [← Matrix.mul_assoc, hX]
  have h2 : G * X.val = Yᵀ * G := by
    have t : Yᵀ * X.valᵀ = 1 := by rw [← Matrix.transpose_mul, XY, Matrix.transpose_one]
    calc G * X.val = (Yᵀ * X.valᵀ) * (G * X.val) := by rw [t, Matrix.one_mul]
      _ = Yᵀ * G := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.valᵀ, hX]
  unfold Lie at hN ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc Yᵀ * (Nᵀ * X.valᵀ) * G + G * (X.val * N * Y)
      = Yᵀ * Nᵀ * (X.valᵀ * G) + (G * X.val) * N * Y := by
        simp only [Matrix.mul_assoc]
    _ = Yᵀ * (Nᵀ * G + G * N) * Y := by
        rw [h1, h2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]

/-- Conjugation by any unit preserves every layer: the standard
representation sees nothing of the frame change. -/
theorem conj_layers (N : Matrix ι ι F) (X : (Matrix ι ι F)ˣ) (j : ℕ) (x : ι → F) :
    X.val.mulVec x ∈ layer (X.val * N * X.inv).mulVecLin j ↔ x ∈ layer N.mulVecLin j := by
  apply matrix_transport
  rw [Matrix.mul_assoc, Matrix.mul_assoc, X.inv_val, Matrix.mul_one]

end General

section Split
variable (R : Type*) [CommRing R] (n : ℕ)

/-- The coordinate pairing inl k ↔ inr k. -/
def flip : Equiv.Perm (Fin (n+1) ⊕ Fin (n+1)) := Equiv.sumComm _ _

/-- The swap of the first coordinate pair. -/
def sw : Equiv.Perm (Fin (n+1) ⊕ Fin (n+1)) := Equiv.swap (Sum.inl 0) (Sum.inr 0)

/-- The split form of dimension 2(n+1). -/
abbrev Gs : Matrix (Fin (n+1) ⊕ Fin (n+1)) (Fin (n+1) ⊕ Fin (n+1)) R := (flip n).permMatrix R

abbrev Ps : Matrix (Fin (n+1) ⊕ Fin (n+1)) (Fin (n+1) ⊕ Fin (n+1)) R := (sw n).permMatrix R

theorem sw_flip : sw n * flip n * (sw n)⁻¹ = flip n := by
  ext x
  rcases x with i | i <;> by_cases h : i = 0 <;>
    simp [sw, flip, Equiv.swap_apply_def, h, Equiv.Perm.mul_apply]

theorem orth_sw : (Ps R n)ᵀ * Gs R n * Ps R n = Gs R n := by
  rw [transpose_permMatrix, ← permMatrix_mul, ← permMatrix_mul]
  congr 1
  rw [← mul_assoc, sw_flip]

theorem det_sw : (Ps R n).det = -1 := by
  rw [det_permutation, sw, Equiv.Perm.sign_swap (by simp)]
  simp

theorem sw_sq : Ps R n * Ps R n = 1 := by
  rw [← permMatrix_mul, sw, Equiv.swap_mul_self, permMatrix_one]

end Split

/-- For every n and every N in the Lie algebra of the split form of
dimension 2(n+1), the swap gives an element of the Lie algebra with
identical layers, related by an orthogonal map of determinant −1. -/
theorem blind {F : Type*} [Field F] (n : ℕ) {N : Matrix (Fin (n+1) ⊕ Fin (n+1))
    (Fin (n+1) ⊕ Fin (n+1)) F} (hN : Lie (Gs F n) N) :
    ∃ X : (Matrix (Fin (n+1) ⊕ Fin (n+1)) (Fin (n+1) ⊕ Fin (n+1)) F)ˣ,
      X.valᵀ * Gs F n * X.val = Gs F n ∧ X.val.det = -1 ∧
      Lie (Gs F n) (X.val * N * X.inv) ∧
      ∀ j x, X.val.mulVec x ∈ layer (X.val * N * X.inv).mulVecLin j ↔ x ∈ layer N.mulVecLin j := by
  let X : (Matrix _ _ F)ˣ := ⟨Ps F n, Ps F n, sw_sq F n, sw_sq F n⟩
  exact ⟨X, orth_sw F n, det_sw F n, conj_lie X (orth_sw F n) hN, conj_layers N X⟩

end MovingFrames.Orth

/-! Phase 29. Very even partitions, all parts even and each with even
multiplicity, have size divisible by 4. So the obstruction can only
occur in SO(4k). -/

namespace MovingFrames.Orth

theorem very_even_four (s : Multiset ℕ)
    (h : ∀ a ∈ s, Even a ∧ Even (s.count a)) : 4 ∣ s.sum := by
  rw [Finset.sum_multiset_count]
  apply Finset.dvd_sum
  intro a ha
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h a (Multiset.mem_toFinset.mp ha)
  rw [smul_eq_mul, hy, hx]
  exact ⟨x * y, by ring⟩

end MovingFrames.Orth

open MovingFrames.Orth
#print axioms conj_lie
#print axioms conj_layers
#print axioms orth_sw
#print axioms det_sw
#print axioms blind
#print axioms very_even_four
