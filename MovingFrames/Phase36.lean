import MovingFrames.Phase35

/-! Phase 36. The [4,…,4] very even obstruction in every SO(8k).
Polynomials in N conjugate with N, so the Lagrangian sign of Phase 35
applied to N² separates N from its reflection whenever N² = N₁(a). -/

namespace MovingFrames.Compound
open Module Set

variable {R : Type*} [CommRing R] {n : ℕ}

/-- P44: a square root of N₁(a) inherits the obstruction. -/
theorem not_SO_conjugate_of_sq (a : Matrix (Fin n) (Fin n) R) (i₀ : Fin n)
    {N : Matrix (Fin (n + n)) (Fin (n + n)) R} (hN : N * N = N₁ a) (two : 2 * a.det ≠ 0) :
    ¬ ∃ X : Matrix (Fin (n + n)) (Fin (n + n)) R, X.transpose * split n * X = split n ∧
      X.det = 1 ∧ X * N = (Pm i₀ * N * Pm i₀) * X := by
  rintro ⟨X, hX, hdet, hc⟩
  apply not_SO_conjugate_general a i₀ two
  refine ⟨X, hX, hdet, ?_⟩
  have hP := P_sq (R := R) i₀
  calc X * N₁ a = X * N * N := by rw [← hN, Matrix.mul_assoc]
    _ = Pm i₀ * N * Pm i₀ * X * N := by rw [hc]
    _ = Pm i₀ * N * Pm i₀ * (Pm i₀ * N * Pm i₀) * X := by
        rw [Matrix.mul_assoc _ X N, hc, ← Matrix.mul_assoc]
    _ = Pm i₀ * (N * (Pm i₀ * Pm i₀) * N) * Pm i₀ * X := by simp only [Matrix.mul_assoc]
    _ = Pm i₀ * N₁ a * Pm i₀ * X := by rw [hP, Matrix.mul_one, hN]

section Block
variable (A B : Matrix (Fin n) (Fin n) R)

/-- N = [[A, B], [0, −Aᵀ]]. -/
def Nb : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B 0 (-A.transpose))

/-- P43, part 1. -/
theorem lie_Nb (hB : B.transpose = -B) :
    (Nb A B).transpose * split n + split n * Nb A B = 0 := by
  rw [split_eq, Nb, Matrix.transpose_reindex, ← Matrix.coe_reindexLinearEquiv R R,
    Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul, ← map_add,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp [hB]

/-- P43, part 2. -/
theorem sq_Nb (hA : A * A = 0) : Nb A B * Nb A B = N₁ (A * B - B * A.transpose) := by
  rw [Nb, N₁, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  have hAt : A.transpose * A.transpose = 0 := by
    rw [← Matrix.transpose_mul, hA, Matrix.transpose_zero]
  congr 1
  simp [hA, hAt, sub_eq_add_neg]

end Block

/-! ### Instances (P45) -/

section Instances
variable (k : ℕ)

def Aq : Matrix (Fin ((k + k) + (k + k))) (Fin ((k + k) + (k + k))) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 0 0)

def Bq : Matrix (Fin ((k + k) + (k + k))) (Fin ((k + k) + (k + k))) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 0 0 (J k))

theorem Aq_sq : Aq (R := R) k * Aq k = 0 := by
  rw [Aq, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp

theorem Bq_skew : (Bq (R := R) k).transpose = -Bq k := by
  rw [Bq, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, J_skew]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.neg_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem aq_eq : Aq (R := R) k * Bq k - Bq k * (Aq k).transpose =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (J k) (-J k) 0) := by
  rw [Aq, Bq, Matrix.transpose_reindex, ← Matrix.coe_reindexLinearEquiv R R,
    Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul, ← map_sub,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

theorem aq_det : IsUnit (Aq (R := R) k * Bq k - Bq k * (Aq k).transpose).det := by
  have e : (Matrix.fromBlocks 0 (J k) (-J k) 0 :
      Matrix (Fin (k + k) ⊕ Fin (k + k)) (Fin (k + k) ⊕ Fin (k + k)) R) =
      Matrix.fromBlocks 0 1 1 0 * Matrix.fromBlocks (-J k) 0 0 (J k) := by
    rw [Matrix.fromBlocks_multiply]; simp
  rw [aq_eq, Matrix.det_reindex_self, e, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂]
  have h1 : (Matrix.fromBlocks 0 1 1 0 :
      Matrix (Fin (k + k) ⊕ Fin (k + k)) (Fin (k + k) ⊕ Fin (k + k)) R).det = eps (k + k) := by
    rw [← det_split (R := R) (n := k + k), split_eq, Matrix.det_reindex_self]
  rw [h1, Matrix.det_neg]
  have hJ := J_det (R := R) k
  refine IsUnit.mul ⟨⟨eps (k + k), eps (k + k), eps_sq, eps_sq⟩, rfl⟩
    (IsUnit.mul (IsUnit.mul ?_ hJ) hJ)
  exact (isUnit_neg_one (α := R)).pow _

/-- The [4,…,4] obstruction in SO(8k), for every k, over any commutative
ring with 2 ≠ 0. -/
theorem very_even_four_obstruction (i₀ : Fin ((k + k) + (k + k))) (two : (2 : R) ≠ 0) :
    ¬ ∃ X : Matrix (Fin (((k + k) + (k + k)) + ((k + k) + (k + k))))
        (Fin (((k + k) + (k + k)) + ((k + k) + (k + k)))) R,
      X.transpose * split _ * X = split _ ∧ X.det = 1 ∧
      X * Nb (Aq k) (Bq k) = (Pm i₀ * Nb (Aq k) (Bq k) * Pm i₀) * X := by
  apply not_SO_conjugate_of_sq _ i₀ (sq_Nb _ _ (Aq_sq k))
  obtain ⟨u, hu⟩ := aq_det (R := R) k
  rw [← hu]
  intro h
  apply two
  calc (2 : R) = 2 * (u : R) * (u⁻¹ : Rˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [h, zero_mul]

end Instances

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms not_SO_conjugate_of_sq
#print axioms lie_Nb
#print axioms sq_Nb
#print axioms very_even_four_obstruction
