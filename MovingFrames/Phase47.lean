import MovingFrames.Phase46

/-! Phase 47. Jordan types of the glued witnesses, as kernel profiles. -/

namespace MovingFrames.Compound
open LinearMap Module MovingFrames.Canon Finset

/-- P73. -/
theorem all_two (d : ℕ → ℕ) (hd : ∀ i, d (i + 1) ≤ d i) (s : ℕ)
    (h₁ : ∑ i ∈ range s, d i = 2 * s) (h₂ : ∑ i ∈ range s, d (s + i) = 2 * s) :
    ∀ i < 2 * s, d i = 2 := by
  have anti : Antitone d := antitone_nat_of_succ_le hd
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · intro i hi; omega
  have ha : d (s - 1) ≤ 2 := by
    have : ∑ i ∈ range s, d (s - 1) ≤ ∑ i ∈ range s, d i :=
      sum_le_sum fun i hi => anti (by simp at hi; omega)
    simp only [sum_const, card_range, smul_eq_mul] at this
    nlinarith
  have hb : 2 ≤ d s := by
    have : ∑ i ∈ range s, d (s + i) ≤ ∑ i ∈ range s, d s :=
      sum_le_sum fun i _ => anti (by omega)
    simp only [sum_const, card_range, smul_eq_mul] at this
    nlinarith
  have hab : d s ≤ d (s - 1) := anti (by omega)
  have first : ∀ i ∈ range s, d i = 2 := by
    have hle : ∀ i ∈ range s, (fun _ => 2) i ≤ d i := fun i hi => by
      simp at hi; have := anti (show i ≤ s - 1 by omega); simp; omega
    have := (sum_eq_sum_iff_of_le hle).1 (by simp [h₁, mul_comm])
    exact fun i hi => (this i hi).symm
  have last : ∀ i ∈ range s, d (s + i) = 2 := by
    have hle : ∀ i ∈ range s, d (s + i) ≤ (fun _ => 2) i := fun i _ => by
      have := anti (show s ≤ s + i by omega); simp; omega
    exact (sum_eq_sum_iff_of_le hle).1 (by simp [h₂, mul_comm])
  intro i hi
  by_cases h : i < s
  · exact first i (mem_range.2 h)
  · have := last (i - s) (mem_range.2 (by omega))
    rwa [show s + (i - s) = i by omega] at this

section Uniform
variable {K : Type*} [Field K] (t : ℕ)

theorem telescope {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (m : ℕ) :
    finrank K (ker (f ^ m)) = ∑ i ∈ range m, finrank K (layer f i) := by
  induction m with
  | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]; simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have := increment f m
    rwa [probe_dimension, probe_dimension] at this

/-- P74: Nu has Jordan type [2s, 2s]. -/
theorem profile_Nu (m : ℕ) :
    finrank K (ker ((Nu (K := K) t).mulVecLin ^ m)) =
      profile (List.replicate 2 (2 * (t + 1))) m := by
  have D : ∀ j, finrank K (ker ((Nu (K := K) t).mulVecLin ^ j)) =
      ((t + 1) + (t + 1)) + ((t + 1) + (t + 1)) - (Nu (K := K) t ^ j).rank := by
    intro j; rw [← mulVecLin_pow, kernel_dim]
  have hQ : (Qu (K := K) t).rank = (t + 1) + (t + 1) := by
    have hu : IsUnit (Qu (K := K) t) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (Qu_mul t))
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
  have rs : (Nu (K := K) t ^ (t + 1)).rank = (t + 1) + (t + 1) := by rw [Nu_top, rank_N₁, hQ]
  have z : ∀ j, Nu (K := K) t ^ ((t + 1) + (t + 1) + j) = 0 := by
    intro j; rw [pow_add, pow_add, Nu_top, N₁_mul_N₁, Matrix.zero_mul]
  have z0 : Nu (K := K) t ^ ((t + 1) + (t + 1)) = 0 := by simpa using z 0
  let d := fun i => finrank K (layer (Nu (K := K) t).mulVecLin i)
  have hd : ∀ i, d (i + 1) ≤ d i := fun i => Submodule.finrank_mono (layer_succ_le _ i)
  have T := telescope (Nu (K := K) t).mulVecLin
  have h₁ : ∑ i ∈ range (t + 1), d i = 2 * (t + 1) := by
    have e := T (t + 1)
    rw [D, rs] at e
    simp only [d]; omega
  have h₂ : ∑ i ∈ range (t + 1), d ((t + 1) + i) = 2 * (t + 1) := by
    have e := T ((t + 1) + (t + 1))
    rw [sum_range_add, D, z0, Matrix.rank_zero] at e
    simp only [d] at h₁ ⊢; omega
  have two := all_two d hd (t + 1) h₁ h₂
  rw [profile_replicate]
  by_cases hm : m ≤ 2 * (t + 1)
  · rw [T, sum_congr rfl (fun i hi => two i (by simp at hi; omega)), sum_const, card_range,
      smul_eq_mul, show min m (2 * (t + 1)) = m by omega]
    ring
  · rw [D, show m = (t + 1) + (t + 1) + (m - ((t + 1) + (t + 1))) by omega, z, Matrix.rank_zero,
      show min ((t + 1) + (t + 1) + (m - ((t + 1) + (t + 1)))) (2 * (t + 1)) = 2 * (t + 1) by omega]
    omega

end Uniform

/-! ### Profiles add under glue (P75) -/

section Glue
variable {K : Type*} [Field K] {a b : ℕ}

theorem ker_glue_pow (N₁ : Matrix (Fin (a + a)) (Fin (a + a)) K)
    (N₂ : Matrix (Fin (b + b)) (Fin (b + b)) K) (m : ℕ) :
    finrank K (ker ((glue N₁ N₂).mulVecLin ^ m)) =
      finrank K (ker (N₁.mulVecLin ^ m)) + finrank K (ker (N₂.mulVecLin ^ m)) := by
  rw [← Matrix.toLin'_apply', ← conj_glue, Canon.conj_pow, ker_conj, LinearEquiv.finrank_map_eq,
    prodMap_pow, ker_prodMap, (prodEquiv' _ _).finrank_eq, Module.finrank_prod,
    Matrix.toLin'_apply', Matrix.toLin'_apply']

theorem profile_append (l₁ l₂ : List ℕ) (m : ℕ) :
    profile (l₁ ++ l₂) m = profile l₁ m + profile l₂ m := by
  simp [profile, List.map_append, List.sum_append]

/-- Gluing witnesses concatenates their Jordan types. -/
theorem profile_glue (N₁ : Matrix (Fin (a + a)) (Fin (a + a)) K)
    (N₂ : Matrix (Fin (b + b)) (Fin (b + b)) K) (l₁ l₂ : List ℕ)
    (h₁ : ∀ m, finrank K (ker (N₁.mulVecLin ^ m)) = profile l₁ m)
    (h₂ : ∀ m, finrank K (ker (N₂.mulVecLin ^ m)) = profile l₂ m) (m : ℕ) :
    finrank K (ker ((glue N₁ N₂).mulVecLin ^ m)) = profile (l₁ ++ l₂) m := by
  rw [ker_glue_pow, h₁, h₂, profile_append]

end Glue

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms all_two
#print axioms profile_Nu
#print axioms profile_glue
