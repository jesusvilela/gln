import MovingFrames.Phase45

/-! Phase 46. Uniform witnesses [2s, 2s] for every s, with L(N) = low. -/

namespace MovingFrames.Compound
open LinearMap Module MovingFrames.Canon

variable {K : Type*} [Field K] (t : ℕ)

/-! ### The shift (P69) -/

def S : Matrix (Fin (t + 1)) (Fin (t + 1)) K := Matrix.of fun r c => if r.val = c.val + 1 then 1 else 0

theorem S_apply (r c : Fin (t + 1)) : S (K := K) t r c = if r.val = c.val + 1 then 1 else 0 := rfl

theorem S_pow_apply (k : ℕ) (r c : Fin (t + 1)) :
    (S (K := K) t ^ k) r c = if r.val = c.val + k then 1 else 0 := by
  induction k generalizing r with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, S_apply, ite_mul, one_mul, zero_mul]
    by_cases h : c.val + k < t + 1
    · rw [Finset.sum_eq_single ⟨c.val + k, h⟩]
      · simp only [↓reduceIte]
        by_cases hr : r.val = c.val + k + 1
        · simp [hr]; omega
        · simp [hr, show r.val ≠ c.val + (k + 1) by omega]
      · intro m _ hm
        have : m.val ≠ c.val + k := fun e => hm (Fin.ext e)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · have : r.val ≠ c.val + (k + 1) := by omega
        simp [this]
      · intro m _
        have : m.val ≠ c.val + k := by omega
        simp [this]

theorem S_pow_nil : S (K := K) t ^ (t + 1) = 0 := by
  ext r c; rw [S_pow_apply]; simp only [Matrix.zero_apply]
  have : r.val ≠ c.val + (t + 1) := by omega
  simp [this]

/-! ### Off-diagonal blocks -/

variable {t}

section Off
variable {m : ℕ}

def offm (p q : Matrix (Fin m) (Fin m) K) : Matrix (Fin (m + m)) (Fin (m + m)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 p q 0)

variable (x y p q p' q' : Matrix (Fin m) (Fin m) K)

theorem dg_mul_offm : dg x y * offm p q = offm (x * p) (y * q) := by
  rw [dg, offm, offm, ← Matrix.coe_reindexLinearEquiv K K, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]; simp

theorem offm_mul_dg : offm p q * dg x y = offm (p * y) (q * x) := by
  rw [dg, offm, offm, ← Matrix.coe_reindexLinearEquiv K K, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]; simp

theorem offm_mul_offm : offm p q * offm p' q' = dg (p * q') (q * p') := by
  rw [dg, offm, offm, ← Matrix.coe_reindexLinearEquiv K K, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]; simp

theorem offm_add : offm p q + offm p' q' = offm (p + p') (q + q') := by
  rw [offm, offm, offm, ← Matrix.coe_reindexLinearEquiv K K, ← map_add, Matrix.fromBlocks_add]
  simp

theorem offm_transpose : (offm p q).transpose = offm q.transpose p.transpose := by
  rw [offm, offm, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]; simp

theorem offm_zero : offm (0 : Matrix (Fin m) (Fin m) K) 0 = 0 := by
  rw [offm, Matrix.fromBlocks_zero]; simp

theorem offm_smul (c : K) : c • offm p q = offm (c • p) (c • q) := by
  rw [offm, offm, ← Matrix.coe_reindexLinearEquiv K K, ← map_smul, Matrix.fromBlocks_smul]
  simp

theorem offm_inj {p q p' q' : Matrix (Fin m) (Fin m) K} (h : offm p q = offm p' q') :
    p = p' ∧ q = q' := by
  rw [offm, offm] at h
  have h' := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  rw [Matrix.fromBlocks_inj] at h'
  exact ⟨h'.2.1, h'.2.2.1⟩

theorem dg_pow (k : ℕ) : dg x y ^ k = dg (x ^ k) (y ^ k) := by
  induction k with
  | zero => simp [dg_one]
  | succ k ih => rw [pow_succ, ih, dg_mul, pow_succ, pow_succ]

end Off

/-! ### The witness -/

variable (t)

def Xe : Matrix (Fin (t + 1)) (Fin (t + 1)) K := Matrix.of fun r c => if r.val = 0 ∧ c = Fin.last t then 1 else 0

def Au : Matrix (Fin ((t + 1) + (t + 1))) (Fin ((t + 1) + (t + 1))) K := dg (S t) (-(S t).transpose)
def Bu : Matrix (Fin ((t + 1) + (t + 1))) (Fin ((t + 1) + (t + 1))) K := offm (Xe t) (-(Xe t).transpose)
def Nu : Matrix (Fin (((t + 1) + (t + 1)) + ((t + 1) + (t + 1))))
    (Fin (((t + 1) + (t + 1)) + ((t + 1) + (t + 1)))) K := Nb (Au t) (Bu t)

/-- The top-right and bottom-left parts of the high-to-low block of Nᵏ. -/
def TU : ℕ → Matrix (Fin (t + 1)) (Fin (t + 1)) K × Matrix (Fin (t + 1)) (Fin (t + 1)) K
  | 0 => (0, 0)
  | k + 1 => (S t * (TU k).1 + Xe t * S t ^ k,
      -(S t).transpose * (TU k).2 + -(Xe t).transpose * (-(S t).transpose) ^ k)

theorem negAu : -(Au (K := K) t).transpose = dg (-(S t).transpose) (S t) := by
  rw [Au, dg_transpose, dg_neg]; simp

/-- P70: the powers of N. -/
theorem pow_Nu (k : ℕ) : Nu (K := K) t ^ k = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Au t ^ k) (offm (TU t k).1 (TU t k).2) 0
      ((-(Au (K := K) t).transpose) ^ k)) := by
  induction k with
  | zero =>
    simp only [pow_zero, TU, offm_zero, Matrix.fromBlocks_one]
    simp
  | succ k ih =>
    rw [pow_succ', ih, Nu, Nb, ← Matrix.coe_reindexLinearEquiv K K, Matrix.reindexLinearEquiv_mul,
      Matrix.fromBlocks_multiply]
    congr 2
    · simp [pow_succ']
    · rw [negAu, dg_pow, Au, dg_mul_offm, Bu, offm_mul_dg, offm_add]
      rfl
    · simp
    · simp [pow_succ']

theorem Xe_apply (r c : Fin (t + 1)) :
    Xe (K := K) t r c = if r.val = 0 ∧ c = Fin.last t then 1 else 0 := rfl

theorem T_apply (k : ℕ) (r c : Fin (t + 1)) :
    (TU (K := K) t k).1 r c = if r.val + t + 1 = c.val + k ∧ r.val < k then 1 else 0 := by
  induction k generalizing r with
  | zero => simp [TU]
  | succ k ih =>
    simp only [TU]
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [S_apply, Xe_apply, ih, S_pow_apply, ite_mul, one_mul, zero_mul]
    rcases r with ⟨_ | r', hr⟩
    · rw [Finset.sum_eq_zero (fun m _ => by simp), zero_add,
        Finset.sum_eq_single (Fin.last t)]
      · simp only [Fin.val_last, and_true, ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; omega)
      · intro m _ hm; simp [hm]
      · simp
    · rw [Finset.sum_eq_single ⟨r', by omega⟩, Finset.sum_eq_zero (fun m _ => by simp), add_zero]
      · simp only [↓reduceIte]
        by_cases hq : r' + t + 1 = c.val + k ∧ r' < k
        · have : r' + 1 + t + 1 = c.val + (k + 1) ∧ r' + 1 < k + 1 := by omega
          simp [hq, this]
        · have : ¬ (r' + 1 + t + 1 = c.val + (k + 1) ∧ r' + 1 < k + 1) := by omega
          simp only [hq, this, ↓reduceIte]
      · intro m _ hm
        have : r' ≠ m.val := fun e => hm (Fin.ext (by simp; omega))
        simp [this]
      · simp

theorem T_top : (TU (K := K) t (t + 1)).1 = 1 := by
  ext r c
  rw [T_apply, Matrix.one_apply]
  by_cases h : r = c
  · subst h
    have : r.val + t + 1 = r.val + (t + 1) ∧ r.val < t + 1 := ⟨by omega, r.isLt⟩
    simp only [this, and_self, ↓reduceIte]
  · have : ¬ (r.val + t + 1 = c.val + (t + 1) ∧ r.val < t + 1) := fun e =>
      h (Fin.ext (by omega))
    simp only [this, h, ↓reduceIte]

theorem Au_nil : Au (K := K) t ^ (t + 1) = 0 := by
  rw [Au, dg_pow, S_pow_nil, ← Matrix.transpose_neg, ← Matrix.transpose_pow, neg_pow, S_pow_nil,
    mul_zero, Matrix.transpose_zero, dg_zero]

theorem negAu_nil : (-(Au (K := K) t).transpose) ^ (t + 1) = 0 := by
  rw [← Matrix.transpose_neg, ← Matrix.transpose_pow, neg_pow, Au_nil, mul_zero,
    Matrix.transpose_zero]

/-- The high-to-low block Q of Nˢ. -/
abbrev Qu : Matrix (Fin ((t + 1) + (t + 1))) (Fin ((t + 1) + (t + 1))) K :=
  offm (TU t (t + 1)).1 (TU t (t + 1)).2

theorem Nu_top : Nu (K := K) t ^ (t + 1) = N₁ (Qu t) := by
  rw [pow_Nu, Au_nil, negAu_nil, N₁]

theorem lie_pow {m : ℕ} {G N : Matrix (Fin m) (Fin m) K} (h : N.transpose * G + G * N = 0)
    (k : ℕ) : (N ^ k).transpose * G = ((-1 : K) ^ k) • (G * N ^ k) := by
  have h' : N.transpose * G = -(G * N) := eq_neg_of_add_eq_zero_left h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
      h', Matrix.neg_mul, Matrix.mul_assoc, ← pow_succ', smul_neg, pow_succ (-1 : K) k,
      mul_neg_one, neg_smul, ← pow_succ]

theorem Bu_skew : (Bu (K := K) t).transpose = -Bu t := by
  rw [Bu, offm_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
    ← neg_one_smul K (offm (Xe t) _), offm_smul]
  simp

theorem lie_Nu : (Nu (K := K) t).transpose * split _ + split _ * Nu t = 0 :=
  lie_Nb _ _ (Bu_skew t)

theorem Qu_transpose : (Qu (K := K) t).transpose = ((-1 : K) ^ (t + 1)) • Qu t := by
  have h := lie_pow (lie_Nu (K := K) t) (t + 1)
  rw [Nu_top, split_eq, N₁, Matrix.transpose_reindex, ← Matrix.coe_reindexLinearEquiv K K,
    Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul, ← map_smul,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  have h' := (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).injective h
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.mul_one, Matrix.one_mul, Matrix.fromBlocks_smul, smul_zero] at h'
  rw [Matrix.fromBlocks_inj] at h'
  exact h'.2.2.2

theorem U_top : (TU (K := K) t (t + 1)).2 = ((-1 : K) ^ (t + 1)) • (1 : Matrix _ _ K) := by
  have h := Qu_transpose (K := K) t
  rw [offm_transpose, offm_smul, T_top] at h
  have e := (offm_inj h).1
  rw [← Matrix.transpose_transpose (TU t (t + 1)).2, e, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- The inverse of Q. -/
theorem Qu_mul : Qu (K := K) t * offm (((-1 : K) ^ (t + 1)) • 1) 1 = 1 := by
  rw [Qu, T_top, U_top, offm_mul_offm, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, dg_one]

/-- P72, first half. -/
theorem canon_Nu : canon (Matrix.toLin' (Nu (K := K) t)) =
    range (Matrix.toLin' (M₀ (R := K) (n := (t + 1) + (t + 1)))) := by
  symm
  have hle : range (Matrix.toLin' (M₀ (R := K) (n := (t + 1) + (t + 1)))) ≤
      canon (Matrix.toLin' (Nu (K := K) t)) := by
    refine le_trans ?_ (le_iSup (fun i => range (Matrix.toLin' (Nu (K := K) t) ^ i) ⊓
      ker (Matrix.toLin' (Nu (K := K) t) ^ i)) (t + 1))
    rw [toLin'_pow, Nu_top]
    refine range_le_piece _ (dg 0 (offm (((-1 : K) ^ (t + 1)) • 1) 1)) _ ?_ (N₁_mul_N₁ _ _)
    rw [N₁_mul_dg, Qu_mul]
  apply Submodule.eq_of_le_of_finrank_le hle
  have hdet : (split (R := K) ((t + 1) + (t + 1))).det ≠ 0 := by
    rw [det_split]
    intro h
    have := eps_sq (R := K) (n := (t + 1) + (t + 1))
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hh := canon_half (Matrix.toBilin' (split (R := K) ((t + 1) + (t + 1))))
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ hdet)
    (Matrix.toLin' (Nu (K := K) t)) (skew_of_lie _ _ (lie_Nu t))
  have hr : finrank K (range (Matrix.toLin' (M₀ (R := K) (n := (t + 1) + (t + 1))))) =
      (t + 1) + (t + 1) := by
    have := rank_N₁ (F := K) (n := (t + 1) + (t + 1)) 1
    rw [Matrix.rank_one, Fintype.card_fin] at this
    rw [Matrix.toLin'_apply']; exact this
  rw [Module.finrank_fin_fun] at hh
  omega

/-- P72: the uniform class [2s, 2s] splits under SO, for every s = t + 1. -/
theorem uniform_obstruction (i₀ : Fin ((t + 1) + (t + 1))) (two : (2 : K) ≠ 0) :
    ¬ ∃ X : Matrix (Fin (((t + 1) + (t + 1)) + ((t + 1) + (t + 1))))
        (Fin (((t + 1) + (t + 1)) + ((t + 1) + (t + 1)))) K,
      X.transpose * split _ * X = split _ ∧ X.det = 1 ∧
      X * Nu t = (Pm i₀ * Nu t * Pm i₀) * X :=
  not_SO_of_canon i₀ two _ (canon_Nu t)

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms S_pow_nil
#print axioms pow_Nu
#print axioms lie_Nu
#print axioms canon_Nu
#print axioms uniform_obstruction
