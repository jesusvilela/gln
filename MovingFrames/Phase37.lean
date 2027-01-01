import MovingFrames.Phase36
import MovingFrames.Phase08
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Phase 37. The Jordan types of the very even witnesses, as kernel
profiles in the sense of Phase 08. -/

namespace MovingFrames.Compound
open Module LinearMap

variable {F : Type*} [Field F] {n : ℕ}

/-- P46, with the (1,1) block as a variant. -/
theorem rank_corner (b : Matrix (Fin n) (Fin n) F) :
    (Matrix.fromBlocks 0 b 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).rank = b.rank ∧
    (Matrix.fromBlocks b 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).rank = b.rank := by
  set E : Matrix (Fin n ⊕ Fin n) (Fin n) F := Matrix.fromRows 1 0
  have hE : E.transpose * E = 1 := by
    simp [E, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  have key : ∀ (C : Matrix (Fin n) (Fin n ⊕ Fin n) F), C * C.transpose = 1 →
      (E * b * C).rank = b.rank := by
    intro C hC
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have : b = E.transpose * (E * b * C) * C.transpose := by
        simp only [← Matrix.mul_assoc, hE, Matrix.one_mul]
        rw [Matrix.mul_assoc, hC, Matrix.mul_one]
      conv_lhs => rw [this]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  constructor
  · have h : (Matrix.fromBlocks 0 b 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
        E * b * Matrix.fromCols 0 1 := by
      simp only [E]
      rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
      simp
    rw [h]
    exact key _ (by simp [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows])
  · have h : (Matrix.fromBlocks b 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
        E * b * Matrix.fromCols 1 0 := by
      simp only [E]
      rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
      simp
    rw [h]
    exact key _ (by simp [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows])

theorem rank_N₁ (b : Matrix (Fin n) (Fin n) F) : (N₁ b).rank = b.rank := by
  rw [N₁, Matrix.rank_reindex]; exact (rank_corner b).1

theorem mulVecLin_pow {k : ℕ} (M : Matrix (Fin k) (Fin k) F) (m : ℕ) :
    (M ^ m).mulVecLin = M.mulVecLin ^ m := by
  induction m with
  | zero => ext; simp
  | succ m ih => rw [pow_succ, Matrix.mulVecLin_mul, ih, pow_succ]; rfl

/-- dim ker M = k − rank M. -/
theorem kernel_dim {k : ℕ} (M : Matrix (Fin k) (Fin k) F) :
    finrank F (ker M.mulVecLin) = k - M.rank := by
  have := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  unfold Matrix.rank
  omega

theorem profile_replicate (c s m : ℕ) :
    profile (List.replicate c s) m = c * min m s := by
  simp [profile, List.map_replicate, List.sum_replicate]

/-- P47: N₁(a) has Jordan type [2,…,2]. -/
theorem profile_N₁ (a : Matrix (Fin n) (Fin n) F) (ha : a.det ≠ 0) (m : ℕ) :
    finrank F (ker ((N₁ a).mulVecLin ^ m)) = profile (List.replicate n 2) m := by
  rw [profile_replicate, ← mulVecLin_pow, kernel_dim]
  have hr : a.rank = n := by rw [Matrix.rank_of_det_ne_zero ha, Fintype.card_fin]
  rcases m with _ | _ | m
  · simp
  · rw [zero_add, pow_one, rank_N₁, hr, show min 1 2 = 1 by omega]; omega
  · have : N₁ a ^ (m + 1 + 1) = 0 := by
      rw [add_assoc, pow_add, one_add_one_eq_two, pow_two, sq_N₁, Matrix.mul_zero]
    rw [this, Matrix.rank_zero, show min (m + 1 + 1) 2 = 2 by omega]; omega

theorem layer_succ_le {V : Type*} [AddCommGroup V] [Module F V] (N : Module.End F V) (j : ℕ) :
    layer N (j + 1) ≤ layer N j := by
  unfold layer
  refine inf_le_inf_left _ ?_
  rw [pow_succ, Module.End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

theorem Nb_mul_N₁ (A B a : Matrix (Fin n) (Fin n) F) : Nb A B * N₁ a = N₁ (A * a) := by
  rw [Nb, N₁, N₁, ← Matrix.coe_reindexLinearEquiv F F, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp

/-- P48: the Phase 36 witness has Jordan type [4,…,4]. -/
theorem profile_four (k m : ℕ) :
    finrank F (ker ((Nb (Aq (R := F) k) (Bq k)).mulVecLin ^ m)) =
      profile (List.replicate (k + k) 4) m := by
  set N := Nb (Aq (R := F) k) (Bq k)
  set a := Aq (R := F) k * Bq k - Bq k * (Aq k).transpose
  have hsq : N * N = N₁ a := sq_Nb _ _ (Aq_sq k)
  have ha : a.det ≠ 0 := (aq_det (R := F) k).ne_zero
  have hra : a.rank = (k + k) + (k + k) := by
    rw [Matrix.rank_of_det_ne_zero ha, Fintype.card_fin]
  have hrA : (Aq (R := F) k).rank = k + k := by
    rw [Aq, Matrix.rank_reindex, (rank_corner _).1, Matrix.rank_one, Fintype.card_fin]
  have h2 : N ^ 2 = N₁ a := by rw [pow_two, hsq]
  have h3 : N ^ 3 = N₁ (Aq k * a) := by
    rw [pow_succ', h2, Nb_mul_N₁]
  have h4 : ∀ j, N ^ (j + 4) = 0 := by
    intro j
    rw [pow_add, show 4 = 2 + 2 from rfl, pow_add, h2, sq_N₁, Matrix.mul_zero]
  have D : ∀ j, finrank F (ker (N.mulVecLin ^ j)) =
      ((k + k) + (k + k)) + ((k + k) + (k + k)) - (N ^ j).rank := by
    intro j; rw [← mulVecLin_pow, kernel_dim]
  have r2 : (N ^ 2).rank = (k + k) + (k + k) := by rw [h2, rank_N₁, hra]
  have r3 : (N ^ 3).rank = k + k := by
    rw [h3, rank_N₁, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (aq_det k), hrA]
  have inc : ∀ j, finrank F (ker (N.mulVecLin ^ (j + 1))) =
      finrank F (ker (N.mulVecLin ^ j)) + finrank F (layer N.mulVecLin j) := by
    intro j
    have := increment N.mulVecLin j
    rwa [probe_dimension, probe_dimension] at this
  have mono : ∀ j, finrank F (layer N.mulVecLin (j + 1)) ≤ finrank F (layer N.mulVecLin j) :=
    fun j => Submodule.finrank_mono (layer_succ_le _ j)
  have e0 := inc 0; have e1 := inc 1; have e2 := inc 2
  have m0 := mono 0; have m1 := mono 1
  simp only [Nat.reduceAdd] at e0 e1 e2 m0 m1
  have d0 : finrank F (ker (N.mulVecLin ^ 0)) = 0 := by
    rw [D 0, pow_zero, Matrix.rank_one, Fintype.card_fin]; omega
  have d2 := D 2; have d3 := D 3
  rw [r2] at d2; rw [r3] at d3
  rw [profile_replicate]
  rcases m with _ | _ | _ | _ | j
  · simpa using d0
  · simp only [zero_add, Nat.reduceAdd]; rw [show min 1 4 = 1 from rfl]; omega
  · simp only [zero_add, Nat.reduceAdd]; rw [show min 2 4 = 2 from rfl]; omega
  · simp only [zero_add, Nat.reduceAdd]; rw [show min 3 4 = 3 from rfl]; omega
  · rw [D, show j + 1 + 1 + 1 + 1 = j + 4 by omega, h4, Matrix.rank_zero,
      show min (j + 4) 4 = 4 by omega]
    omega

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms rank_N₁
#print axioms profile_N₁
#print axioms profile_four
