import MovingFrames.Phase02
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Phase 25. Two nilpotents of the split orthogonal Lie algebra so(4)
with the same history at every depth. An orthogonal reflection of
determinant −1 exchanges them. -/

namespace MovingFrames.Orth
open Matrix

variable {R : Type*} [CommRing R]

/-- The split form on R⁴, pairing e₁ with e₃ and e₂ with e₄. -/
def G : Matrix (Fin 4) (Fin 4) R := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]

/-- Square zero, image span(e₁, e₂). -/
def N₁ : Matrix (Fin 4) (Fin 4) R := !![0,0,0,1; 0,0,-1,0; 0,0,0,0; 0,0,0,0]

/-- Its image under the swap of e₂ and e₄, image span(e₁, e₄). -/
def N₂ : Matrix (Fin 4) (Fin 4) R := !![0,1,0,0; 0,0,0,0; 0,0,0,0; 0,0,-1,0]

/-- The swap of e₂ and e₄. -/
def P : Matrix (Fin 4) (Fin 4) R := !![1,0,0,0; 0,0,0,1; 0,0,1,0; 0,1,0,0]

/-- Membership in the Lie algebra so(G): Aᵀ G + G A = 0. -/
def InLie (A : Matrix (Fin 4) (Fin 4) R) : Prop := Aᵀ * G + G * A = 0

theorem lie₁ : InLie (N₁ : Matrix (Fin 4) (Fin 4) R) := by
  unfold InLie; ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, N₁, Matrix.mul_apply, Fin.sum_univ_four]

theorem lie₂ : InLie (N₂ : Matrix (Fin 4) (Fin 4) R) := by
  unfold InLie; ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, N₂, Matrix.mul_apply, Fin.sum_univ_four]

theorem sq₁ : (N₁ : Matrix (Fin 4) (Fin 4) R) * N₁ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [N₁, Matrix.mul_apply, Fin.sum_univ_four]

theorem sq₂ : (N₂ : Matrix (Fin 4) (Fin 4) R) * N₂ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [N₂, Matrix.mul_apply, Fin.sum_univ_four]

theorem orth_P : (P : Matrix (Fin 4) (Fin 4) R)ᵀ * G * P = G := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G, P, Matrix.mul_apply, Fin.sum_univ_four]

theorem inv_P : (P : Matrix (Fin 4) (Fin 4) R) * P = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four]

theorem det_P : (P : Matrix (Fin 4) (Fin 4) R).det = -1 := by
  simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem swap : (P : Matrix (Fin 4) (Fin 4) R) * N₁ = N₂ * P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, N₁, N₂, Matrix.mul_apply, Fin.sum_univ_four]

/-- The reflection as a unit. -/
def Pu : (Matrix (Fin 4) (Fin 4) R)ˣ := ⟨P, P, inv_P, inv_P⟩

/-- Over a field, the two nilpotents have the same layers at every depth:
P carries each layer of N₁ onto the layer of N₂. -/
theorem same_layers {F : Type*} [Field F] (j : ℕ) (x : Fin 4 → F) :
    (P : Matrix (Fin 4) (Fin 4) F).mulVec x ∈ layer (N₂ : Matrix (Fin 4) (Fin 4) F).mulVecLin j ↔
      x ∈ layer (N₁ : Matrix (Fin 4) (Fin 4) F).mulVecLin j :=
  matrix_transport N₁ N₂ Pu swap j x

end MovingFrames.Orth
