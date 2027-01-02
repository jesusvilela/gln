import MovingFrames.Phase58

/-! Phase 59. Over an algebraically closed field forms of the same kind are congruent, so the
Jordan types of Phase 58 occur for every form. -/

namespace MovingFrames.Parity
open Module Polynomial MovingFrames.Jordan MovingFrames.Isometry

variable {K : Type*} [Field K] {n : ℕ}

/-- P99: two invertible forms with the same symmetry sign are congruent. -/
theorem forms_congruent [IsAlgClosed K] (two : (2 : K) ≠ 0) {G G' : Matrix (Fin n) (Fin n) K}
    {ε : K} (hε : ε * ε = 1) (hG : G.transpose = ε • G) (hG' : G'.transpose = ε • G')
    (uG : IsUnit G) (uG' : IsUnit G') :
    ∃ X : Matrix (Fin n) (Fin n) K, IsUnit X ∧ X.transpose * G * X = G' := by
  have dG := (Matrix.isUnit_iff_isUnit_det _).1 uG
  obtain ⟨a, adef⟩ : ∃ a, a = G⁻¹ * G' := ⟨_, rfl⟩
  have Ga : G * a = G' := by rw [adef]; exact Matrix.mul_nonsing_inv_cancel_left _ _ dG
  have ua : IsUnit a := adef ▸ (Matrix.isUnit_nonsing_inv_iff.2 uG).mul uG'
  have aG : G * a = a.transpose * G := by
    have e := congrArg Matrix.transpose Ga
    rw [Matrix.transpose_mul, hG, hG', Matrix.mul_smul] at e
    have := congrArg (ε • ·) e
    simp only [smul_smul, hε, one_smul] at this
    rw [this, Ga]
  obtain ⟨p, hp⟩ := sqrt_matrix two a ua
  have Gh : G * aeval a p = (aeval a p).transpose * G := by rw [intertwine aG p, aeval_transpose]
  exact ⟨aeval a p, (isUnit_pow_iff two_ne_zero).1 (by rw [sq, hp]; exact ua),
    by rw [← Gh, Matrix.mul_assoc, hp, Ga]⟩

/-- Jordan types transport along a congruence of forms. -/
theorem transport_form {G G' N X : Matrix (Fin n) (Fin n) K} (uX : IsUnit X)
    (hX : X.transpose * G * X = G') (hN : N.transpose * G + G * N = 0)
    {ι : Type} {len : ι → ℕ} {b : Basis (Σ i, Fin (len i)) K (Fin n → K)}
    (hb : IsJordan len (Matrix.toLin' N) b) :
    ∃ N' : Matrix (Fin n) (Fin n) K, N'.transpose * G' + G' * N' = 0 ∧
      ∃ b' : Basis (Σ i, Fin (len i)) K (Fin n → K), IsJordan len (Matrix.toLin' N') b' := by
  have dX := (Matrix.isUnit_iff_isUnit_det _).1 uX
  have h1 := Matrix.mul_nonsing_inv X dX
  have h2 := Matrix.nonsing_inv_mul X dX
  refine ⟨X⁻¹ * N * X, ?_, b.map (Matrix.toLin'OfInv h1 h2), fun x => ?_⟩
  · have a : G' * (X⁻¹ * N * X) = X.transpose * (G * N) * X := by
      rw [← hX]
      calc X.transpose * G * X * (X⁻¹ * N * X) = X.transpose * G * (X * X⁻¹) * N * X := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    have c : (X⁻¹ * N * X).transpose * G' = X.transpose * (N.transpose * G) * X := by
      rw [← hX, Matrix.transpose_mul, Matrix.transpose_mul]
      calc X.transpose * (N.transpose * X⁻¹.transpose) * (X.transpose * G * X)
          = X.transpose * N.transpose * (X * X⁻¹).transpose * G * X := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.transpose_one]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [a, c, ← Matrix.add_mul, ← Matrix.mul_add, hN, Matrix.mul_zero, Matrix.zero_mul]
  · have e : Matrix.toLin' (X⁻¹ * N * X) (b.map (Matrix.toLin'OfInv h1 h2) x) =
        Matrix.toLin'OfInv h1 h2 (Matrix.toLin' N (b x)) := by
      change (X⁻¹ * N * X).mulVec (X⁻¹.mulVec (b x)) = X⁻¹.mulVec (N.mulVec (b x))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [e, hb x]
    rcases step len x with _ | y
    · exact map_zero _
    · rfl

/-- P100, orthogonal case: the Jordan types of nilpotents for any given symmetric form. -/
theorem orthogonal_types [IsAlgClosed K] (two : (2 : K) ≠ 0) {G : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = G) (uG : IsUnit G) {ι : Type} [Fintype ι] (len : ι → ℕ)
    (hn : ∑ i, len i = n) :
    (∃ N : Matrix (Fin n) (Fin n) K, N.transpose * G + G * N = 0 ∧
      ∃ b : Basis (Σ i, Fin (len i)) K (Fin n → K), IsJordan len (Matrix.toLin' N) b) ↔
      ∀ d, Even d → d ≠ 0 → Even (Fintype.card {i // len i = d}) := by
  constructor
  · rintro ⟨N, hN, b, hb⟩ d hd h0
    exact orthogonal_multiplicity two hG uG hN hb hd h0
  · intro h
    obtain ⟨G₀, N, hG₀, uG₀, hN, b, hb⟩ := (orthogonal_type_iff two len hn).2 h
    obtain ⟨X, uX, hX⟩ := forms_congruent two (one_mul 1) (by rw [one_smul, hG₀])
      (by rw [one_smul, hG]) uG₀ uG
    exact transport_form uX hX hN hb

/-- P100, symplectic case: the Jordan types of nilpotents for any given alternating form. -/
theorem symplectic_types [IsAlgClosed K] (two : (2 : K) ≠ 0) {G : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = -G) (uG : IsUnit G) {ι : Type} [Fintype ι] (len : ι → ℕ)
    (hn : ∑ i, len i = n) :
    (∃ N : Matrix (Fin n) (Fin n) K, N.transpose * G + G * N = 0 ∧
      ∃ b : Basis (Σ i, Fin (len i)) K (Fin n → K), IsJordan len (Matrix.toLin' N) b) ↔
      ∀ d, Odd d → Even (Fintype.card {i // len i = d}) := by
  constructor
  · rintro ⟨N, hN, b, hb⟩ d hd
    exact symplectic_multiplicity two hG uG hN hb hd
  · intro h
    obtain ⟨G₀, N, hG₀, uG₀, hN, b, hb⟩ := (symplectic_type_iff two len hn).2 h
    obtain ⟨X, uX, hX⟩ := forms_congruent (ε := -1) two (by ring) (by rw [neg_one_smul, hG₀])
      (by rw [neg_one_smul, hG]) uG₀ uG
    exact transport_form uX hX hN hb

end MovingFrames.Parity

open MovingFrames.Parity
#print axioms forms_congruent
#print axioms orthogonal_types
#print axioms symplectic_types
