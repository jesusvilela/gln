import MovingFrames.Phase25
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-! Phase 26. The second question: act on Λ²R⁴ and split it by the Hodge
star of the split form. Orthogonal maps of determinant 1 commute with the
star, those of determinant −1 anticommute. The two nilpotents of Phase 25
act differently on the image of 1 + S, so no element of SO(G) conjugates
one into the other. The identities hold over any commutative ring; the
separation needs 2 ≠ 0. -/

namespace MovingFrames.Orth
open Matrix

variable {R : Type*} [CommRing R]

/-- Basis of Λ²: e₀∧e₁, e₀∧e₂, e₀∧e₃, e₁∧e₂, e₁∧e₃, e₂∧e₃. -/
def fst : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def snd : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

/-- The matrix of 2×2 minors: the action of X on Λ². -/
def C (X : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R := fun p q =>
  X (fst p) (fst q) * X (snd p) (snd q) - X (fst p) (snd q) * X (snd p) (fst q)

/-- The wedge pairing Λ² × Λ² → Λ⁴ in this basis. -/
def H : Matrix (Fin 6) (Fin 6) R :=
  !![0,0,0,0,0,1; 0,0,0,0,-1,0; 0,0,0,1,0,0; 0,0,1,0,0,0; 0,-1,0,0,0,0; 1,0,0,0,0,0]

/-- The Hodge star of G. -/
def S : Matrix (Fin 6) (Fin 6) R := C G * H

theorem det_four (X : Matrix (Fin 4) (Fin 4) R) : X.det =
    X 0 0 * (X 1 1 * (X 2 2 * X 3 3 - X 2 3 * X 3 2) - X 1 2 * (X 2 1 * X 3 3 - X 2 3 * X 3 1)
      + X 1 3 * (X 2 1 * X 3 2 - X 2 2 * X 3 1))
    - X 0 1 * (X 1 0 * (X 2 2 * X 3 3 - X 2 3 * X 3 2) - X 1 2 * (X 2 0 * X 3 3 - X 2 3 * X 3 0)
      + X 1 3 * (X 2 0 * X 3 2 - X 2 2 * X 3 0))
    + X 0 2 * (X 1 0 * (X 2 1 * X 3 3 - X 2 3 * X 3 1) - X 1 1 * (X 2 0 * X 3 3 - X 2 3 * X 3 0)
      + X 1 3 * (X 2 0 * X 3 1 - X 2 1 * X 3 0))
    - X 0 3 * (X 1 0 * (X 2 1 * X 3 2 - X 2 2 * X 3 1) - X 1 1 * (X 2 0 * X 3 2 - X 2 2 * X 3 0)
      + X 1 2 * (X 2 0 * X 3 1 - X 2 1 * X 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Cauchy–Binet for 2×2 minors. -/
theorem compound_mul (A B : Matrix (Fin 4) (Fin 4) R) : C (A * B) = C A * C B := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [C, fst, snd, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem compound_transpose (X : Matrix (Fin 4) (Fin 4) R) : C Xᵀ = (C X)ᵀ := by
  ext p q
  simp only [C, Matrix.transpose_apply]
  ring

theorem compound_one : C (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [C, fst, snd, Matrix.one_apply]

/-- Laplace expansion along complementary pairs of rows. -/
theorem laplace (X : Matrix (Fin 4) (Fin 4) R) : (C X)ᵀ * H * C X = X.det • H := by
  rw [det_four]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [C, H, fst, snd, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem CG_sq : C (G : Matrix (Fin 4) (Fin 4) R) * C G = 1 := by
  rw [← compound_mul, ← compound_one]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_four]

theorem det_G : (G : Matrix (Fin 4) (Fin 4) R).det = 1 := by
  rw [det_four]; simp [G]

/-- Orthogonal maps have determinant ±1. -/
theorem det_sq {X : Matrix (Fin 4) (Fin 4) R} (h : Xᵀ * G * X = G) : X.det * X.det = 1 := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_G, mul_one] at this
  exact this

/-- The star commutes with every orthogonal X up to the sign det X. -/
theorem star_commute {X : Matrix (Fin 4) (Fin 4) R} (h : Xᵀ * G * X = G) :
    C X * S = X.det • (S * C X) := by
  set c := C X
  set g := C (G : Matrix (Fin 4) (Fin 4) R)
  set d := X.det
  have hg : g * g = 1 := CG_sq
  have hc : cᵀ * g * c = g := by
    rw [← compound_transpose, ← compound_mul, ← compound_mul, h]
  have hL : cᵀ * H * c = d • H := laplace X
  have hd : d * d = 1 := det_sq h
  have left : (g * cᵀ * g) * c = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, hc, hg]
  have right : c * (g * cᵀ * g) = 1 := mul_eq_one_comm.mp left
  have cgc : c * g * cᵀ = g := by
    calc c * g * cᵀ = c * g * cᵀ * (g * g) := by rw [hg, Matrix.mul_one]
      _ = (c * (g * cᵀ * g)) * g := by simp only [Matrix.mul_assoc]
      _ = g := by rw [right, Matrix.one_mul]
  have key : H * (g * cᵀ * g) = d • (cᵀ * H) := by
    have e : cᵀ * H * c * (g * cᵀ * g) = d • H * (g * cᵀ * g) := by rw [hL]
    rw [Matrix.mul_assoc (cᵀ * H), right, Matrix.mul_one, Matrix.smul_mul] at e
    rw [e, smul_smul, hd, one_smul]
  show c * (g * H) = d • (g * H * c)
  calc c * (g * H) = c * (g * H) * ((g * cᵀ * g) * c) := by rw [left, Matrix.mul_one]
    _ = c * g * (H * (g * cᵀ * g)) * c := by simp only [Matrix.mul_assoc]
    _ = d • (c * g * cᵀ * H * c) := by
        rw [key, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = d • (g * H * c) := by rw [cgc]

theorem S_sq : (S : Matrix (Fin 6) (Fin 6) R) * S = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [S, C, H, G, fst, snd, Matrix.mul_apply, Fin.sum_univ_succ]

/-- C U fixes the image of 1 + S: (C U − 1)(1 + S) = 0. When 2 is a unit this
is "U fixes every self-dual vector" (Phase 32); over ℤ/4 it is weaker. -/
def FixesSelfDual (U : Matrix (Fin 4) (Fin 4) R) : Prop := (C U - 1) * (1 + S) = 0

theorem fixes_two : FixesSelfDual (1 + N₂ : Matrix (Fin 4) (Fin 4) R) := by
  unfold FixesSelfDual
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [S, C, H, G, N₂, fst, snd, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- The entries that survive are ±2, so this needs 2 ≠ 0 in R. -/
theorem not_fixes_one (two : (2 : R) ≠ 0) :
    ¬ FixesSelfDual (1 + N₁ : Matrix (Fin 4) (Fin 4) R) := by
  unfold FixesSelfDual
  intro h
  have := congrFun (congrFun h 1) 5
  simp [S, C, H, G, N₁, fst, snd, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at this
  exact two (by linear_combination -this)

/-- The self-dual test is invariant under conjugation by SO(G). -/
theorem fixes_transport {X U V : Matrix (Fin 4) (Fin 4) R} (h : Xᵀ * G * X = G)
    (hdet : X.det = 1) (hUV : X * U = V * X) (hV : FixesSelfDual V) : FixesSelfDual U := by
  set c := C X
  have comm : c * S = S * c := by rw [star_commute h, hdet, one_smul]
  have inter : c * C U = C V * c := by rw [← compound_mul, hUV, compound_mul]
  -- c is invertible: its inverse is C G cᵀ C G.
  have hc : cᵀ * C G * c = C G := by
    rw [← compound_transpose, ← compound_mul, ← compound_mul, h]
  have left : (C G * cᵀ * C G) * c = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, hc, CG_sq]
  unfold FixesSelfDual at hV ⊢
  have e1 : c * (C U - 1) = (C V - 1) * c := by
    rw [Matrix.mul_sub, Matrix.sub_mul, inter, Matrix.mul_one, Matrix.one_mul]
  have e2 : c * (1 + S) = (1 + S) * c := by
    rw [Matrix.mul_add, Matrix.add_mul, comm, Matrix.mul_one, Matrix.one_mul]
  have e : c * ((C U - 1) * (1 + S)) = ((C V - 1) * (1 + S)) * c := by
    rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, Matrix.mul_assoc]
  rw [hV, Matrix.zero_mul] at e
  calc (C U - 1) * (1 + S) = ((C G * cᵀ * C G) * c) * ((C U - 1) * (1 + S)) := by
        rw [left, Matrix.one_mul]
    _ = (C G * cᵀ * C G) * (c * ((C U - 1) * (1 + S))) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [e, Matrix.mul_zero]

/-- The first obstruction: N₁ and N₂ have equal histories (Phase 25) and
are conjugate under O(G), but not under SO(G). -/
theorem not_SO_conjugate (two : (2 : R) ≠ 0) :
    ¬ ∃ X : Matrix (Fin 4) (Fin 4) R, Xᵀ * G * X = G ∧ X.det = 1 ∧ X * N₁ = N₂ * X := by
  rintro ⟨X, h, hdet, hN⟩
  apply not_fixes_one two
  apply fixes_transport h hdet _ fixes_two
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hN]

/-- Reflections of determinant −1 anticommute with the star. -/
theorem star_anticommute_P : C (P : Matrix (Fin 4) (Fin 4) R) * S = -(S * C P) := by
  rw [star_commute orth_P, det_P, neg_one_smul]

end MovingFrames.Orth

open MovingFrames.Orth
#print axioms same_layers
#print axioms compound_mul
#print axioms laplace
#print axioms star_commute
#print axioms S_sq
#print axioms fixes_transport
#print axioms not_SO_conjugate
#print axioms star_anticommute_P
