import MovingFrames.Phase36
import MovingFrames.Phase39

/-! Phase 43. The Lagrangian obstruction in general form: an orthogonal X of
determinant 1 cannot carry the coordinate Lagrangian to its reflection. -/

namespace MovingFrames.Compound
open Module

variable {R : Type*} [CommRing R] {n : ℕ}

theorem star_left {Y : Matrix (Fin (n + n)) (Fin (n + n)) R}
    (hY : Y.transpose * split n * Y = split n) :
    star (R := R) n * compound n Y = Y.det • (compound n Y * star n) := by
  have hd : Y.det * Y.det = 1 := det_sq (split_sq n) hY
  have hs := star_commute n (split_sq n) hY
  rw [hs, smul_smul, hd, one_smul]

/-- The coordinate Lagrangian and its projector. -/
abbrev M₀ : Matrix (Fin (n + n)) (Fin (n + n)) R := N₁ 1

/-- P60. -/
theorem no_SO_low (i₀ : Fin n) (two : (2 : R) ≠ 0)
    {X : Matrix (Fin (n + n)) (Fin (n + n)) R}
    (hX : X.transpose * split n * X = split n) (hdet : X.det = 1)
    (hlow : M₀ * (M₀ (R := R)).transpose * (Pm i₀ * X * M₀) = Pm i₀ * X * M₀) : False := by
  set M := M₀ (R := R) (n := n)
  set P := Pm (R := R) i₀
  set T := M.transpose * (P * X * M)
  have hε := star_N₁ (R := R) (n := n) 1
  -- two factorizations of C(XM)
  have f₁ : X * M = P * M * T := by
    have : X * M = P * (P * X * M) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P_sq, Matrix.one_mul]
    rw [this, ← hlow]; simp only [T, Matrix.mul_assoc]
  have sX : star (R := R) n * compound n (X * M) = eps (R := R) n • compound n (X * M) := by
    rw [compound_mul, ← Matrix.mul_assoc, star_left hX, hdet, one_smul, Matrix.mul_assoc, hε,
      Matrix.mul_smul]
  have sP : star (R := R) n * compound n (X * M) = (-eps (R := R) n) • compound n (X * M) := by
    rw [f₁, compound_mul, compound_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      star_left (orth_P i₀), det_P, Matrix.smul_mul, Matrix.mul_assoc _ (star n), hε,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, neg_one_mul]
  have z : ((2 : R) * eps n) • compound n (X * M) = 0 := by
    rw [two_mul, add_smul]
    nth_rewrite 1 [← sX]; rw [sP, neg_smul, neg_add_cancel]
  -- cancel C(X) on the left
  have hXu : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X (by rw [hdet]; exact isUnit_one)
  have z' : ((2 : R) * eps n) • compound n M = 0 := by
    have := congrArg (compound n X⁻¹ * ·) z
    simp only [Matrix.mul_smul, Matrix.mul_zero] at this
    rwa [← compound_mul, ← Matrix.mul_assoc, hXu, Matrix.one_mul] at this
  have e := congrFun (congrFun z' (low n)) (high n)
  simp only [M, Matrix.smul_apply, compound_N₁, and_self, ↓reduceIte, Matrix.det_one,
    smul_eq_mul, mul_one, Matrix.zero_apply] at e
  apply two
  calc (2 : R) = 2 * eps n * eps n := by rw [mul_assoc, eps_sq, mul_one]
    _ = 0 := by rw [e, zero_mul]

/-! ### The bridge from L(N) (P61) -/

section Bridge
open LinearMap MovingFrames.Canon
variable {K : Type*} [Field K] {n : ℕ}

/-- Conjugation by an invertible matrix as a linear equivalence. -/
def ofInv (X Y : Matrix (Fin (n + n)) (Fin (n + n)) K) (h₁ : X * Y = 1) (h₂ : Y * X = 1) :
    (Fin (n + n) → K) ≃ₗ[K] (Fin (n + n) → K) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' X) (Matrix.toLin' Y)
    (by rw [← Matrix.toLin'_mul, h₁, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, h₂, Matrix.toLin'_one])

theorem coe_ofInv (X Y : Matrix (Fin (n + n)) (Fin (n + n)) K) (h₁ : X * Y = 1) (h₂ : Y * X = 1) :
    ((ofInv X Y h₁ h₂ : (Fin (n + n) → K) ≃ₗ[K] (Fin (n + n) → K)) :
      (Fin (n + n) → K) →ₗ[K] (Fin (n + n) → K)) = Matrix.toLin' X := rfl

theorem conj_ofInv (X Y N : Matrix (Fin (n + n)) (Fin (n + n)) K) (h₁ : X * Y = 1)
    (h₂ : Y * X = 1) : (ofInv X Y h₁ h₂).conj (Matrix.toLin' N) = Matrix.toLin' (X * N * Y) := by
  ext v; simp [LinearEquiv.conj_apply, ofInv, Matrix.toLin'_mul]

theorem range_mul (A B : Matrix (Fin (n + n)) (Fin (n + n)) K) :
    range (Matrix.toLin' (A * B)) = (range (Matrix.toLin' B)).map (Matrix.toLin' A) := by
  rw [Matrix.toLin'_mul, LinearMap.range_comp]

theorem proj_M₀ : M₀ (R := K) (n := n) * (M₀ (R := K)).transpose * M₀ = M₀ := by
  rw [M₀, N₁, Matrix.transpose_reindex, ← Matrix.coe_reindexLinearEquiv K K,
    Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- P61: if L(N) is the coordinate Lagrangian, N is not SO-conjugate to its
reflection. -/
theorem not_SO_of_canon (i₀ : Fin n) (two : (2 : K) ≠ 0) (N : Matrix (Fin (n + n)) (Fin (n + n)) K)
    (hL : canon (Matrix.toLin' N) = range (Matrix.toLin' (M₀ (R := K) (n := n)))) :
    ¬ ∃ X : Matrix (Fin (n + n)) (Fin (n + n)) K, X.transpose * split n * X = split n ∧
      X.det = 1 ∧ X * N = (Pm i₀ * N * Pm i₀) * X := by
  rintro ⟨X, hX, hdet, hc⟩
  set P := Pm (R := K) i₀
  set M := M₀ (R := K) (n := n)
  have hu : IsUnit X.det := by rw [hdet]; exact isUnit_one
  have h₁ : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hu
  have h₂ : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hu
  have hP : P * P = 1 := P_sq i₀
  have hconj : X * N * X⁻¹ = P * N * P := by rw [hc, Matrix.mul_assoc, h₁, Matrix.mul_one]
  -- X carries L(N) onto L(PNP) = P L(N)
  have eX := canon_conj (ofInv X X⁻¹ h₁ h₂) (Matrix.toLin' N)
  have eP := canon_conj (ofInv P P hP hP) (Matrix.toLin' N)
  rw [conj_ofInv, hconj, coe_ofInv] at eX
  rw [conj_ofInv, coe_ofInv] at eP
  have key : range (Matrix.toLin' (P * X * M)) = range (Matrix.toLin' M) := by
    rw [Matrix.mul_assoc, range_mul, range_mul, ← hL, ← eX, eP, ← Submodule.map_comp,
      ← Matrix.toLin'_mul, hP, Matrix.toLin'_one, Submodule.map_id]
  apply no_SO_low i₀ two hX hdet
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ : Matrix.toLin' (P * X * M) v ∈ range (Matrix.toLin' M) :=
    key ▸ LinearMap.mem_range_self _ v
  change Matrix.toLin' (M * M.transpose * (P * X * M)) v = Matrix.toLin' (P * X * M) v
  rw [Matrix.toLin'_mul_apply, ← hw, ← Matrix.toLin'_mul_apply, proj_M₀]

end Bridge

end MovingFrames.Compound

#print axioms MovingFrames.Compound.no_SO_low
#print axioms MovingFrames.Compound.not_SO_of_canon
