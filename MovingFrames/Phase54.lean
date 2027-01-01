import MovingFrames.Phase51

/-! Phase 54. The square-root argument of Phase 51 for symmetric and alternating forms at once,
and the classification of symplectic nilpotents. -/

namespace MovingFrames.Isometry
open Polynomial Module

variable {K : Type*} [Field K] {n : ℕ}

/-- P90: for Gᵀ = εG with ε² = 1, GL-conjugacy of G-skew matrices implies conjugacy by an
isometry of G. The case ε = 1 is Phase 51. -/
theorem isometry_of_conj_eps [IsAlgClosed K] (two : (2 : K) ≠ 0)
    {G N N' g : Matrix (Fin n) (Fin n) K} {ε : K} (hε : ε * ε = 1)
    (hG : G.transpose = ε • G) (uG : IsUnit G)
    (hN : N.transpose * G + G * N = 0) (hN' : N'.transpose * G + G * N' = 0)
    (ug : IsUnit g) (hg : g * N = N' * g) :
    ∃ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G ∧ X * N = N' * X := by
  have dG := (Matrix.isUnit_iff_isUnit_det _).1 uG
  have dg := (Matrix.isUnit_iff_isUnit_det _).1 ug
  have sN : N.transpose * G = -(G * N) := eq_neg_of_add_eq_zero_left hN
  have sN' : N'.transpose * G = -(G * N') := eq_neg_of_add_eq_zero_left hN'
  have tg : N.transpose * g.transpose = g.transpose * N'.transpose := by
    rw [← Matrix.transpose_mul, hg, Matrix.transpose_mul]
  obtain ⟨a, adef⟩ : ∃ a, a = G⁻¹ * (g.transpose * G * g) := ⟨_, rfl⟩
  have Ga : G * a = g.transpose * G * g := by
    rw [adef]; exact Matrix.mul_nonsing_inv_cancel_left _ _ dG
  have aG : G * a = a.transpose * G := by
    have e := congrArg Matrix.transpose Ga
    rw [Matrix.transpose_mul, hG, Matrix.mul_smul] at e
    have e' : (g.transpose * G * g).transpose = ε • (g.transpose * G * g) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc,
        Matrix.smul_mul, Matrix.mul_smul]
    rw [e'] at e
    have := congrArg (ε • ·) e
    simp only [smul_smul, hε, one_smul] at this
    rw [this, Ga]
  have ua : IsUnit a := adef ▸ (Matrix.isUnit_nonsing_inv_iff.2 uG).mul
    ((((Matrix.isUnit_transpose g).2 ug).mul uG).mul ug)
  have Na : N * a = a * N := by
    apply uG.mul_left_cancel
    calc G * (N * a) = -(N.transpose * (G * a)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sN, Matrix.neg_mul, neg_neg]
      _ = -(g.transpose * (N'.transpose * G) * g) := by
          rw [Ga]; simp only [← Matrix.mul_assoc]; rw [tg]
      _ = g.transpose * G * (N' * g) := by
          rw [sN']; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = G * (a * N) := by
          rw [← hg, ← Matrix.mul_assoc G a, Ga]; simp only [Matrix.mul_assoc]
  obtain ⟨p, hp⟩ := sqrt_matrix two a ua
  set h := aeval a p with hdef
  have uh : IsUnit h := (isUnit_pow_iff two_ne_zero).1 (by rw [sq, hp]; exact ua)
  have dh := (Matrix.isUnit_iff_isUnit_det _).1 uh
  have Gh : G * h = h.transpose * G := by rw [hdef, intertwine aG p, aeval_transpose]
  have Nh : N * h = h * N := intertwine Na p
  refine ⟨g * h⁻¹, ?_, ?_⟩
  · have e : h.transpose * G * h = g.transpose * G * g := by
      rw [← Gh, Matrix.mul_assoc, hp, Ga]
    rw [Matrix.transpose_mul]
    calc h⁻¹.transpose * g.transpose * G * (g * h⁻¹)
        = h⁻¹.transpose * (g.transpose * G * g) * h⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (h * h⁻¹).transpose * G * (h * h⁻¹) := by
          rw [← e, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = G := by rw [Matrix.mul_nonsing_inv _ dh]; simp
  · have : h⁻¹ * N = N * h⁻¹ := by
      apply uh.mul_left_cancel
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ dh, ← Matrix.mul_assoc, ← Nh, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ dh, Matrix.mul_one]
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]

/-- Over an algebraically closed field with 2 ≠ 0, nilpotents of 𝔰𝔭(G) are conjugate by an
element of Sp(G) iff their kernel profiles agree. -/
theorem symplectic_classification [IsAlgClosed K] (two : (2 : K) ≠ 0)
    {G N N' : Matrix (Fin n) (Fin n) K} (hG : G.transpose = -G) (uG : IsUnit G)
    (hN : N.transpose * G + G * N = 0) (hN' : N'.transpose * G + G * N' = 0) {k k' : ℕ}
    (nN : N ^ k = 0) (nN' : N' ^ k' = 0) :
    (∃ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G ∧ X * N = N' * X) ↔
      ∀ m, finrank K (LinearMap.ker (N.mulVecLin ^ m)) =
        finrank K (LinearMap.ker (N'.mulVecLin ^ m)) := by
  constructor
  · rintro ⟨X, hX, hc⟩ m
    have uX : IsUnit X.det := by
      have h := congrArg Matrix.det hX
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
      refine isUnit_iff_ne_zero.2 fun h0 => ((Matrix.isUnit_iff_isUnit_det _).1 uG).ne_zero ?_
      rw [← h, h0, mul_zero]
    have hm : X * N ^ m = N' ^ m * X := (show SemiconjBy X N N' from hc).pow_right m
    rw [← Compound.mulVecLin_pow, ← Compound.mulVecLin_pow, Compound.kernel_dim,
      Compound.kernel_dim, ← Matrix.rank_mul_eq_right_of_isUnit_det X (N ^ m) uX, hm,
      Matrix.rank_mul_eq_left_of_isUnit_det X (N' ^ m) uX]
  · intro h
    obtain ⟨g, ug, hg⟩ := conj_of_profile nN nN' h
    exact isometry_of_conj_eps two (ε := -1) (by ring) (by rw [hG, neg_one_smul]) uG hN hN' ug hg

end MovingFrames.Isometry

open MovingFrames.Isometry
#print axioms isometry_of_conj_eps
#print axioms symplectic_classification
