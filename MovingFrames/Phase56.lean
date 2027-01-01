import MovingFrames.Phase53
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.Normed.Ring.Finite

/-! Phase 56. The hypotheses of `rayChar_count` are satisfiable, and its twists are necessary. -/

namespace MovingFrames.Gauss
open MovingFrames.Split MovingFrames.Split.Fibre Polynomial
variable {M : ℤ}

/-- The coefficients of 1/(1 − X)ᵈ. -/
noncomputable def co (d k : ℕ) : ℂ := PowerSeries.coeff k (PowerSeries.invOneSubPow ℂ d).val

theorem co_zero (d : ℕ) : co d 0 = 1 := by
  cases d with
  | zero => simp [co, PowerSeries.invOneSubPow_zero]
  | succ d => simp [co, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

theorem norm_co_le (d k : ℕ) : ‖co d k‖ ≤ 2 ^ d * 2 ^ k := by
  cases d with
  | zero =>
    rw [co, PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one, pow_zero, one_mul]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    split_ifs
    · simpa using this
    · rw [norm_zero]; positivity
  | succ d =>
    rw [co, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Complex.norm_natCast, ← pow_add]
    calc ((d + k).choose d : ℝ) ≤ ((2 ^ (d + k) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ (d + 1 + k) := by
          push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)

open Classical in
/-- Data d on the powers of 2+i, data e on the powers of 2−i, and zero elsewhere. -/
noncomputable def swapWeight (d e : ℕ) (I : Ideal GaussianInt) : ℂ :=
  if I = fibre.P 0 ^ Nat.log 5 I.absNorm then co d (Nat.log 5 I.absNorm)
  else if I = fibre.P 1 ^ Nat.log 5 I.absNorm then co e (Nat.log 5 I.absNorm) else 0

theorem log_norm (i : Fin 2) (k : ℕ) : Nat.log 5 (fibre.P i ^ k).absNorm = k := by
  rw [map_pow, split i, Nat.log_pow (by norm_num)]

theorem swapWeight_zero (d e k : ℕ) : swapWeight d e (fibre.P 0 ^ k) = co d k := by
  unfold swapWeight
  rw [log_norm]; simp

/-- Local data at 2+i with any chain list s, and the data of t placed at 2−i. -/
noncomputable def swapData (s t : List ℕ) : fibre.LocalData 0 (profile s) where
  weight m := swapWeight (profile s m) (profile t m)
  poly m := (1 - X) ^ profile s m
  reciprocal m := by
    refine ⟨(PowerSeries.invOneSubPow ℂ (profile s m)).val, fun k => ?_, ?_⟩
    · rw [swapWeight_zero]; rfl
    · have := (PowerSeries.invOneSubPow ℂ (profile s m)).inv_val
      rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
      simpa using this
  degree m := by
    have : (1 - X : ℂ[X]).natDegree = 1 := by
      rw [← natDegree_neg, neg_sub]; exact natDegree_X_sub_C (1 : ℂ) ▸ by simp
    rw [natDegree_pow, this, mul_one]

theorem powers_ne {k : ℕ} (hk : k ≠ 0) : fibre.P 0 ^ k ≠ fibre.P 1 ^ k := by
  intro e
  have h1 := (fibre.maxi 1).isPrime
  have hle : fibre.P 0 ≤ fibre.P 1 := by
    apply h1.le_of_pow_le (n := k)
    rw [e]; exact Ideal.pow_le_self hk
  exact absurd (fibre.inj ((fibre.maxi 0).eq_of_le h1.ne_top hle)) (by decide)

/-- Exchanging the two places does not change the untwisted coefficients. -/
theorem twist_swap (d e : ℕ) : twist (swapWeight d e) 1 = twist (swapWeight e d) 1 := by
  classical
  funext n
  unfold twist
  have hS : ∀ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) n).toFinset,
      I.absNorm = n := fun I hI => by simpa using hI
  have hmem : ∀ i, fibre.P i ^ Nat.log 5 n ∈
      (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) n).toFinset ↔
        5 ^ Nat.log 5 n = n := fun i => by
    simp [split i]
  have form : ∀ d e, ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) n).toFinset,
      swapWeight d e I * (1 : Ideal GaussianInt → ℂ) I =
      ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) n).toFinset,
        (if I = fibre.P 0 ^ Nat.log 5 n then co d (Nat.log 5 n)
          else if I = fibre.P 1 ^ Nat.log 5 n then co e (Nat.log 5 n) else 0) := fun d e =>
    Finset.sum_congr rfl fun I hI => by
      rw [Pi.one_apply, mul_one, swapWeight, hS I hI]
  rw [form, form]
  by_cases hk : Nat.log 5 n = 0
  · simp only [hk, pow_zero, co_zero]
  · have ne := powers_ne hk
    have sum : ∀ x y : ℂ, ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) n).toFinset,
        (if I = fibre.P 0 ^ Nat.log 5 n then x
          else if I = fibre.P 1 ^ Nat.log 5 n then y else 0) =
        if 5 ^ Nat.log 5 n = n then x + y else 0 := by
      intro x y
      have pt : ∀ I : Ideal GaussianInt, (if I = fibre.P 0 ^ Nat.log 5 n then x
          else if I = fibre.P 1 ^ Nat.log 5 n then y else 0) =
          (if I = fibre.P 0 ^ Nat.log 5 n then x else 0) +
            (if I = fibre.P 1 ^ Nat.log 5 n then y else 0) := by
        intro I
        by_cases h0 : I = fibre.P 0 ^ Nat.log 5 n
        · have h1 : I ≠ fibre.P 1 ^ Nat.log 5 n := fun h => ne (h0.symm.trans h)
          simp only [h0, ne, ↓reduceIte, add_zero]
        · simp only [h0, ↓reduceIte, zero_add]
      simp only [pt, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem]
      split_ifs <;> simp
    rw [sum, sum, add_comm]

/-- Twists of these weights by functions bounded by 1 converge somewhere. -/
theorem abscissa_lt (d e : ℕ) (f : Ideal GaussianInt → ℂ) (hf : ∀ I, ‖f I‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (twist (swapWeight d e) f) < ⊤ := by
  classical
  refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := 1)
    ⟨2 ^ d + 2 ^ e, fun n hn => ?_⟩) (by exact_mod_cast EReal.coe_lt_top (1 + 1))
  rw [Real.rpow_one]
  have hlog : (2 : ℝ) ^ Nat.log 5 n ≤ n := by
    calc (2 : ℝ) ^ Nat.log 5 n ≤ 5 ^ Nat.log 5 n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ n := by exact_mod_cast Nat.pow_log_le_self 5 hn
  unfold twist
  have pt : ∀ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) n).toFinset,
      ‖swapWeight d e I * f I‖ ≤ (if I = fibre.P 0 ^ Nat.log 5 n then 2 ^ d * (n : ℝ) else 0) +
        (if I = fibre.P 1 ^ Nat.log 5 n then 2 ^ e * (n : ℝ) else 0) := by
    intro I hI
    have hI : I.absNorm = n := by simpa using hI
    have h1 : ‖swapWeight d e I * f I‖ ≤ ‖swapWeight d e I‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf I)
    refine h1.trans ?_
    have bd : ∀ d, ‖co d (Nat.log 5 n)‖ ≤ 2 ^ d * (n : ℝ) := fun d =>
      (norm_co_le d _).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have nn : ∀ d : ℕ, (0 : ℝ) ≤ 2 ^ d * (n : ℝ) := fun d => by positivity
    rw [swapWeight, hI]
    split_ifs
    · linarith [bd d, nn e]
    · linarith [bd d]
    · linarith [bd e]
    · simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum pt).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', add_mul]
  have nn : ∀ d : ℕ, (0 : ℝ) ≤ 2 ^ d * (n : ℝ) := fun d => by positivity
  refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | exact nn _

theorem norm_rayChar_le (hM : M ≠ 0) (χ : Ray M →* ℂˣ) (I : Ideal GaussianInt) :
    ‖rayChar χ I‖ ≤ 1 := by
  by_cases h : IsCoprime I (Ideal.span {(M : GaussianInt)})
  · rw [rayChar_of_coprime χ h]
    have := finite_ray M hM
    have fin : IsOfFinOrder ((χ (idealLabel M I) : ℂˣ) : ℂ) :=
      (Units.coeHom ℂ).isOfFinOrder (χ.isOfFinOrder (isOfFinOrder_of_finite (idealLabel M I)))
    exact fin.norm_eq_one.le
  · rw [rayChar_of_not_coprime χ h, norm_zero]; exact zero_le_one

/-- P93: for every chain list the hypotheses of `rayChar_count` are satisfiable. -/
theorem hypotheses_satisfiable (hM : M ≠ 0) (s : List ℕ) :
    ∃ L : fibre.LocalData 0 (profile s), ∀ (m : ℕ) (χ : Ray M →* ℂˣ),
      SameTail (twist (L.weight m) (rayChar χ)) (twist (L.weight m) (rayChar χ)) :=
  ⟨swapData s s, fun _ χ => ⟨abscissa_lt _ _ _ (norm_rayChar_le hM χ),
    abscissa_lt _ _ _ (norm_rayChar_le hM χ), Filter.EventuallyEq.rfl⟩⟩

/-- P94: for any two chain lists there are local data at 2+i whose untwisted series agree at
every depth. So the untwisted comparison alone never determines the chain counts. -/
theorem untwisted_insufficient (s t : List ℕ) :
    ∃ (L₁ : fibre.LocalData 0 (profile s)) (L₂ : fibre.LocalData 0 (profile t)),
      ∀ m, SameTail (twist (L₁.weight m) 1) (twist (L₂.weight m) 1) := by
  refine ⟨swapData s t, swapData t s, fun m => ?_⟩
  have e : twist ((swapData s t).weight m) 1 = twist ((swapData t s).weight m) 1 :=
    twist_swap _ _
  have h1 : ∀ I, ‖(1 : Ideal GaussianInt → ℂ) I‖ ≤ 1 := fun I => by simp
  rw [e]
  exact ⟨abscissa_lt _ _ _ h1, abscissa_lt _ _ _ h1, Filter.EventuallyEq.rfl⟩

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms hypotheses_satisfiable
#print axioms untwisted_insufficient
