import MovingFrames.Phase60

/-! Phase 61. When an O(G)-orbit of nilpotents splits under SO(G), for every symmetric form. -/

namespace MovingFrames.Parity
open Module

variable {K : Type*} [Field K] {n : ℕ}

theorem det_isometry {G X : Matrix (Fin n) (Fin n) K} (uG : IsUnit G)
    (h : X.transpose * G * X = G) : X.det = 1 ∨ X.det = -1 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
  have hg := ((Matrix.isUnit_iff_isUnit_det _).1 uG).ne_zero
  apply mul_self_eq_one_iff.1
  apply mul_left_cancel₀ hg
  linear_combination e

/-- Every nonzero nondegenerate symmetric form has an isometry of determinant −1. -/
theorem exists_det_neg_one (two : (2 : K) ≠ 0) {G : Matrix (Fin n) (Fin n) K} (hn : n ≠ 0)
    (hG : G.transpose = G) (uG : IsUnit G) :
    ∃ Y : Matrix (Fin n) (Fin n) K, Y.transpose * G * Y = G ∧ Y.det = -1 := by
  by_contra h
  push Not at h
  have := (centralizer_det_one_iff two (N := 0) hG uG (by simp) IsNilpotent.zero).1
    (fun X hX _ => (det_isometry uG hX).resolve_right (h X hX)) 0
  have z : ∀ A : Matrix (Fin n) (Fin n) K, A = 0 → finrank K (LinearMap.ker A.mulVecLin) = n := by
    rintro _ rfl
    rw [Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, finrank_fin_fun]
  have o : ∀ A : Matrix (Fin n) (Fin n) K, A = 1 → finrank K (LinearMap.ker A.mulVecLin) = 0 := by
    rintro _ rfl
    rw [Matrix.mulVecLin_one, LinearMap.ker_id, finrank_bot]
  have h1 := z (0 ^ (2 * 0 + 1)) (zero_pow (by omega))
  have h2 := z (0 ^ (2 * 0 + 2)) (zero_pow (by omega))
  have h0 := o (0 ^ (2 * 0)) (pow_zero _)
  omega

/-- P103: for every nondegenerate symmetric form, the O(G)-orbit of N is larger than its
SO(G)-orbit iff all parts of the type of N are even. -/
theorem orbit_splits_iff (two : (2 : K) ≠ 0) {G N : Matrix (Fin n) (Fin n) K} (hn : n ≠ 0)
    (hG : G.transpose = G) (uG : IsUnit G) (hN : N.transpose * G + G * N = 0) {p : n.Partition}
    (h : ∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) :
    (∃ N' : Matrix (Fin n) (Fin n) K,
      (∃ Y : Matrix (Fin n) (Fin n) K, Y.transpose * G * Y = G ∧ Y * N = N' * Y) ∧
      ¬ ∃ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G ∧ X.det = 1 ∧ X * N = N' * X) ↔
      ∀ q ∈ p.parts, Even q := by
  rw [← det_one_iff_even_parts two hG uG hN h]
  constructor
  · rintro ⟨N', ⟨Y, hY, hc⟩, no⟩ Z hZ hZN
    refine (det_isometry uG hZ).resolve_right fun hd => no ?_
    rcases det_isometry uG hY with h1 | h1
    · exact ⟨Y, hY, h1, hc⟩
    · refine ⟨Y * Z, ?_, by rw [Matrix.det_mul, h1, hd]; ring, ?_⟩
      · calc (Y * Z).transpose * G * (Y * Z) = Z.transpose * (Y.transpose * G * Y) * Z := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = G := by rw [hY, hZ]
      · rw [Matrix.mul_assoc, hZN, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  · intro all
    obtain ⟨Y, hY, hd⟩ := exists_det_neg_one two hn hG uG
    have dY : IsUnit Y.det := by rw [hd]; exact isUnit_one.neg
    have i1 := Matrix.mul_nonsing_inv Y dY
    have i2 := Matrix.nonsing_inv_mul Y dY
    refine ⟨Y * N * Y⁻¹, ⟨Y, hY, by rw [Matrix.mul_assoc, i2, Matrix.mul_one]⟩, ?_⟩
    rintro ⟨X, hX, hX1, hXN⟩
    have hG' : Y⁻¹.transpose * G * Y⁻¹ = G := by
      calc Y⁻¹.transpose * G * Y⁻¹ = Y⁻¹.transpose * (Y.transpose * G * Y) * Y⁻¹ := by rw [hY]
        _ = (Y * Y⁻¹).transpose * G * (Y * Y⁻¹) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = G := by rw [i1]; simp
    have e := all (Y⁻¹ * X) (by
      calc (Y⁻¹ * X).transpose * G * (Y⁻¹ * X) = X.transpose * (Y⁻¹.transpose * G * Y⁻¹) * X := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = G := by rw [hG', hX]) (by
      rw [Matrix.mul_assoc, hXN]
      calc Y⁻¹ * (Y * N * Y⁻¹ * X) = (Y⁻¹ * Y) * N * (Y⁻¹ * X) := by simp only [Matrix.mul_assoc]
        _ = N * (Y⁻¹ * X) := by rw [i2, Matrix.one_mul])
    have f := congrArg Matrix.det i1
    rw [Matrix.det_mul, hd, Matrix.det_one] at f
    rw [Matrix.det_mul, hX1, mul_one] at e
    rw [e] at f
    exact two (by linear_combination -f)

end MovingFrames.Parity

open MovingFrames.Parity
#print axioms exists_det_neg_one
#print axioms orbit_splits_iff
