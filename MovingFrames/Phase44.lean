import MovingFrames.Phase37
import MovingFrames.Phase40
import MovingFrames.Phase43
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Phase 44. A mixed very even obstruction, [4^(2k), 2^(2j)], via the
canonical Lagrangian and Phase 43. -/

namespace MovingFrames.Compound
open LinearMap Module MovingFrames.Canon

section Blocks
variable {R : Type*} [CommRing R] {p q : ℕ}

/-- Block-diagonal matrix on Fin (p + q). -/
def dg (x : Matrix (Fin p) (Fin p) R) (y : Matrix (Fin q) (Fin q) R) :
    Matrix (Fin (p + q)) (Fin (p + q)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y)

variable (x x' : Matrix (Fin p) (Fin p) R) (y y' : Matrix (Fin q) (Fin q) R)

theorem dg_mul : dg x y * dg x' y' = dg (x * x') (y * y') := by
  rw [dg, dg, dg, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp

theorem dg_add : dg x y + dg x' y' = dg (x + x') (y + y') := by
  rw [dg, dg, dg, ← Matrix.coe_reindexLinearEquiv R R, ← map_add, Matrix.fromBlocks_add]
  simp

theorem dg_transpose : (dg x y).transpose = dg x.transpose y.transpose := by
  rw [dg, dg, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]
  simp

theorem dg_neg : -dg x y = dg (-x) (-y) := by
  rw [dg, dg, ← Matrix.coe_reindexLinearEquiv R R, ← map_neg, Matrix.fromBlocks_neg]
  simp

theorem dg_sub : dg x y - dg x' y' = dg (x - x') (y - y') := by
  rw [sub_eq_add_neg, dg_neg, dg_add, sub_eq_add_neg, sub_eq_add_neg]

theorem dg_zero : dg (0 : Matrix (Fin p) (Fin p) R) (0 : Matrix (Fin q) (Fin q) R) = 0 := by
  rw [dg, Matrix.fromBlocks_zero]; simp

theorem dg_one : dg (1 : Matrix (Fin p) (Fin p) R) (1 : Matrix (Fin q) (Fin q) R) = 1 := by
  rw [dg, Matrix.fromBlocks_one]; simp

end Blocks

section Shapes
variable {R : Type*} [CommRing R] {n : ℕ} (x y : Matrix (Fin n) (Fin n) R)

theorem N₁_mul_N₁ : N₁ x * N₁ y = 0 := by
  rw [N₁, N₁, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp

theorem N₁_mul_dg : N₁ x * dg 0 y = N₁ (x * y) := by
  rw [N₁, N₁, dg, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp

theorem N₁_add : N₁ x + N₁ y = N₁ (x + y) := by
  rw [N₁, N₁, N₁, ← Matrix.coe_reindexLinearEquiv R R, ← map_add, Matrix.fromBlocks_add]
  simp

theorem N₁_zero : N₁ (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  rw [N₁, Matrix.fromBlocks_zero]; simp

theorem Nb_mul_dg (A B : Matrix (Fin n) (Fin n) R) (hA : A.transpose * y = 0) :
    Nb A B * dg 0 y = N₁ (B * y) := by
  rw [Nb, N₁, dg, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp [hA]

theorem J_sq (m : ℕ) : J (R := R) m * J m = -1 := by
  rw [J, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, neg_zero]
  rw [show (Matrix.fromBlocks (-1) 0 0 (-1) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
      -Matrix.fromBlocks 1 0 0 1 by rw [Matrix.fromBlocks_neg, neg_zero], map_neg,
    Matrix.fromBlocks_one]
  simp

end Shapes

/-! ### Subspace facts over a field -/

section Field
variable {K : Type*} [Field K] {m : ℕ}

theorem toLin'_pow (N : Matrix (Fin m) (Fin m) K) (i : ℕ) :
    Matrix.toLin' N ^ i = Matrix.toLin' (N ^ i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
  | succ i ih => rw [pow_succ, ih, pow_succ, Matrix.toLin'_mul]; rfl

theorem range_le_piece (Z T Y : Matrix (Fin m) (Fin m) K) (hY : Z * T = Y) (hZ : Z * Y = 0) :
    range (Matrix.toLin' Y) ≤ range (Matrix.toLin' Z) ⊓ ker (Matrix.toLin' Z) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨⟨Matrix.toLin' T w, ?_⟩, ?_⟩
  · rw [← hY, Matrix.toLin'_mul_apply]
  · show Matrix.toLin' Z (Matrix.toLin' Y w) = 0
    rw [← Matrix.toLin'_mul_apply, hZ, map_zero, LinearMap.zero_apply]

theorem skew_of_lie (G N : Matrix (Fin m) (Fin m) K)
    (h : N.transpose * G + G * N = 0) (x y : Fin m → K) :
    Matrix.toBilin' G (Matrix.toLin' N x) y = -Matrix.toBilin' G x (Matrix.toLin' N y) := by
  have h' : N.transpose * G = -(G * N) := eq_neg_of_add_eq_zero_left h
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.toLin'_apply,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h',
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg]

end Field

/-! ### The witness -/

section Witness
variable {K : Type*} [Field K] (k j : ℕ)

abbrev nL := ((k + k) + (k + k)) + (j + j)

def A₄ : Matrix (Fin (nL k j)) (Fin (nL k j)) K := dg (Aq k) 0
def B₄ : Matrix (Fin (nL k j)) (Fin (nL k j)) K := dg (Bq k) (J j)
def Nm : Matrix (Fin (nL k j + nL k j)) (Fin (nL k j + nL k j)) K := Nb (A₄ k j) (B₄ k j)

theorem B₄_skew : (B₄ (K := K) k j).transpose = -B₄ k j := by
  rw [B₄, dg_transpose, Bq_skew, J_skew, dg_neg]

theorem A₄_sq : A₄ (K := K) k j * A₄ k j = 0 := by
  rw [A₄, dg_mul, Aq_sq, Matrix.mul_zero, dg_zero]

theorem a36_sq : (Aq (R := K) k * Bq k - Bq k * (Aq k).transpose) *
    (Aq (R := K) k * Bq k - Bq k * (Aq k).transpose) = 1 := by
  rw [aq_eq, ← Matrix.coe_reindexLinearEquiv K K, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, J_sq, neg_neg, neg_zero]
  rw [Matrix.fromBlocks_one]; simp

theorem a_eq : A₄ (K := K) k j * B₄ k j - B₄ k j * (A₄ k j).transpose =
    dg (Aq (R := K) k * Bq k - Bq k * (Aq k).transpose) 0 := by
  rw [A₄, B₄, dg_transpose, dg_mul, dg_mul, dg_sub]; simp

theorem sq_Nm : Nm (K := K) k j * Nm k j =
    N₁ (dg (Aq (R := K) k * Bq k - Bq k * (Aq k).transpose) 0) := by
  rw [Nm, sq_Nb _ _ (A₄_sq k j), a_eq]

/-- P62. -/
theorem lie_Nm : (Nm (K := K) k j).transpose * split _ + split _ * Nm k j = 0 :=
  lie_Nb _ _ (B₄_skew k j)

/-- P63. -/
theorem low_le_canon : range (Matrix.toLin' (M₀ (R := K) (n := nL k j))) ≤
    canon (Matrix.toLin' (Nm (K := K) k j)) := by
  set a36 := Aq (R := K) k * Bq k - Bq k * (Aq k).transpose
  have split1 : M₀ (R := K) (n := nL k j) = N₁ (dg 1 0) + N₁ (dg 0 1) := by
    rw [N₁_add, dg_add]; simp [dg_one]
  -- first block: in im N² ∩ ker N²
  have p₁ : range (Matrix.toLin' (N₁ (dg (1 : Matrix _ _ K) (0 : Matrix (Fin (j + j)) _ K)))) ≤
      range (Matrix.toLin' (Nm (K := K) k j) ^ 2) ⊓ ker (Matrix.toLin' (Nm (K := K) k j) ^ 2) := by
    rw [toLin'_pow, pow_two, sq_Nm]
    refine range_le_piece _ (dg 0 (dg a36 0)) _ ?_ (N₁_mul_N₁ _ _)
    rw [N₁_mul_dg, dg_mul, a36_sq, Matrix.zero_mul]
  -- J-block: in im N ∩ ker N
  have p₂ : range (Matrix.toLin' (N₁ (dg (0 : Matrix (Fin ((k + k) + (k + k))) _ K)
      (1 : Matrix (Fin (j + j)) _ K)))) ≤
      range (Matrix.toLin' (Nm (K := K) k j) ^ 1) ⊓ ker (Matrix.toLin' (Nm (K := K) k j) ^ 1) := by
    rw [pow_one]
    refine range_le_piece _ (dg 0 (dg 0 (-J j))) _ ?_ ?_
    · show Nb (A₄ k j) (B₄ k j) * _ = _
      rw [Nb_mul_dg]
      · rw [B₄, dg_mul, Matrix.mul_neg, J_sq, neg_neg]; simp
      · rw [A₄, dg_transpose, dg_mul]; simp [dg_zero]
    · show Nb (A₄ k j) (B₄ k j) * _ = _
      rw [Nb_mul_N₁, A₄, dg_mul]; simp [dg_zero, N₁_zero]
  rw [split1, map_add]
  refine (LinearMap.range_add_le _ _).trans (sup_le ?_ ?_)
  · exact p₁.trans (le_iSup (fun i => range (Matrix.toLin' (Nm (K := K) k j) ^ i) ⊓
      ker (Matrix.toLin' (Nm (K := K) k j) ^ i)) 2)
  · exact p₂.trans (le_iSup (fun i => range (Matrix.toLin' (Nm (K := K) k j) ^ i) ⊓
      ker (Matrix.toLin' (Nm (K := K) k j) ^ i)) 1)

/-- P64. -/
theorem canon_Nm : canon (Matrix.toLin' (Nm (K := K) k j)) =
    range (Matrix.toLin' (M₀ (R := K) (n := nL k j))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (low_le_canon k j)
  have hdet : (split (R := K) (nL k j)).det ≠ 0 := by
    rw [det_split]
    intro h
    have := eps_sq (R := K) (n := nL k j)
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hh := canon_half (Matrix.toBilin' (split (R := K) (nL k j)))
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ hdet) (Matrix.toLin' (Nm (K := K) k j))
    (skew_of_lie _ _ (lie_Nm k j))
  have hr : finrank K (range (Matrix.toLin' (M₀ (R := K) (n := nL k j)))) = nL k j := by
    have := rank_N₁ (F := K) (n := nL k j) 1
    rw [Matrix.rank_one, Fintype.card_fin] at this
    rw [Matrix.toLin'_apply']; exact this
  rw [Module.finrank_fin_fun] at hh
  omega

/-- P65: the mixed class [4^(2k), 2^(2j)] splits under SO. -/
theorem mixed_obstruction (i₀ : Fin (nL k j)) (two : (2 : K) ≠ 0) :
    ¬ ∃ X : Matrix (Fin (nL k j + nL k j)) (Fin (nL k j + nL k j)) K,
      X.transpose * split _ * X = split _ ∧ X.det = 1 ∧
      X * Nm k j = (Pm i₀ * Nm k j * Pm i₀) * X :=
  not_SO_of_canon i₀ two _ (canon_Nm k j)

end Witness

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms lie_Nm
#print axioms canon_Nm
#print axioms mixed_obstruction
