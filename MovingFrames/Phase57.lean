import MovingFrames.Phase52

/-! Phase 57. Skew-symmetric matrices have even rank, and the parity of Jordan block
multiplicities for orthogonal and symplectic nilpotents. -/

namespace MovingFrames.Parity
open Module MovingFrames.Jordan

variable {K : Type*} [Field K] {n : ℕ}

/-- P95: a skew-symmetric matrix has even rank when 2 ≠ 0. -/
theorem even_rank_of_skew (two : (2 : K) ≠ 0) {A : Matrix (Fin n) (Fin n) K}
    (hA : A.transpose = -A) : Even A.rank := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker A.mulVecLin)
  have hr : A.rank = finrank K W := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Matrix.rank]; omega
  rw [hr]
  let b := finBasis K W
  let C : Matrix (Fin n) (Fin (finrank K W)) K := Matrix.of fun i j => (b j : Fin n → K) i
  have hC : ∀ v, C.mulVec v = ((∑ j, v j • b j : W) : Fin n → K) := by
    intro v
    funext i
    simp [C, Matrix.mulVec, dotProduct, mul_comm]
  have hS : (C.transpose * A * C).transpose = -(C.transpose * A * C) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc,
      Matrix.neg_mul, Matrix.mul_neg]
  have hd : (C.transpose * A * C).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hw : ∀ u : Fin n → K, u ⬝ᵥ A.mulVec (C.mulVec v) = 0 := by
      intro u
      obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1
        (show u ∈ LinearMap.ker A.mulVecLin ⊔ W by rw [hW.sup_eq_top]; trivial)
      have hk : A.mulVec k = 0 := hk
      have h1 : k ⬝ᵥ A.mulVec (C.mulVec v) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec, hk,
          neg_zero, zero_dotProduct]
      have h2 : w ⬝ᵥ A.mulVec (C.mulVec v) = 0 := by
        have hw' : w = C.mulVec (b.repr ⟨w, hw⟩) := by rw [hC, b.sum_repr]
        have e' : C.transpose.mulVec (A.mulVec (C.mulVec v)) = 0 := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact e
        rw [hw', dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e',
          zero_dotProduct]
      rw [add_dotProduct, h1, h2, add_zero]
    have hk : C.mulVec v ∈ LinearMap.ker A.mulVecLin := by
      show A.mulVec (C.mulVec v) = 0
      exact dotProduct_eq_zero _ fun u => by rw [dotProduct_comm]; exact hw u
    have hz : C.mulVec v = 0 := by
      have hm : C.mulVec v ∈ W := by rw [hC]; exact Subtype.property _
      exact (Submodule.disjoint_def.1 hW.disjoint) _ hk hm
    rw [hC] at hz
    have hz' : ∑ j, v j • b j = 0 := Subtype.ext hz
    exact hv (funext fun j => Fintype.linearIndependent_iff.1 b.linearIndependent v hz' j)
  by_contra ho
  have ho := Nat.not_even_iff_odd.1 ho
  have e := congrArg Matrix.det hS
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow] at e
  have : (2 : K) * (C.transpose * A * C).det = 0 := by linear_combination e
  exact (mul_ne_zero two hd) this

/-- Ranks of powers: if Gᵀ = εG and ε(−1)ᵐ = −1 then rank Nᵐ is even. -/
theorem even_rank_pow (two : (2 : K) ≠ 0) {G N : Matrix (Fin n) (Fin n) K} {ε : K}
    (hG : G.transpose = ε • G) (uG : IsUnit G) (hN : N.transpose * G + G * N = 0) {m : ℕ}
    (hm : ε * (-1) ^ m = -1) : Even (N ^ m).rank := by
  have h : (G * N ^ m).transpose = -(G * N ^ m) := by
    rw [Matrix.transpose_mul, hG, Matrix.mul_smul, Compound.lie_pow hN, smul_smul, hm, neg_one_smul]
  have := even_rank_of_skew two h
  rwa [Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 uG)] at this

theorem even_count (two : (2 : K) ≠ 0) {G N : Matrix (Fin n) (Fin n) K} {ε : K}
    (hG : G.transpose = ε • G) (uG : IsUnit G) (hN : N.transpose * G + G * N = 0)
    {ι : Type} [Fintype ι] {len : ι → ℕ} {b : Basis (Σ i, Fin (len i)) K (Fin n → K)}
    (hb : IsJordan len (Matrix.toLin' N) b) {c : ℕ} (hc : ε * (-1) ^ c = -1) :
    Even (Fintype.card {i // len i = c + 1}) := by
  have r : ∀ m, ∑ i, (len i - m) = (N ^ m).rank := fun m => by
    rw [← rank_pow_jordan hb, Compound.toLin'_pow, Matrix.toLin'_apply']; rfl
  have e := count_eq len c
  rw [r, r, r] at e
  obtain ⟨x, hx⟩ := even_rank_pow two hG uG hN hc
  obtain ⟨y, hy⟩ := even_rank_pow two hG uG hN (m := c + 2) (by rw [pow_add, ← mul_assoc, hc]; ring)
  exact ⟨x + y - (N ^ (c + 1)).rank, by omega⟩

/-- P96, orthogonal case: blocks of each even size occur an even number of times. -/
theorem orthogonal_multiplicity (two : (2 : K) ≠ 0) {G N : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = G) (uG : IsUnit G) (hN : N.transpose * G + G * N = 0)
    {ι : Type} [Fintype ι] {len : ι → ℕ} {b : Basis (Σ i, Fin (len i)) K (Fin n → K)}
    (hb : IsJordan len (Matrix.toLin' N) b) {d : ℕ} (hd : Even d) (h0 : d ≠ 0) :
    Even (Fintype.card {i // len i = d}) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine even_count two (ε := 1) (by rw [one_smul, hG]) uG hN hb ?_
  rw [one_mul, Odd.neg_one_pow]
  exact Nat.not_even_iff_odd.1 fun h => Nat.not_even_iff_odd.2 h.add_one hd

/-- P96, symplectic case: blocks of each odd size occur an even number of times. -/
theorem symplectic_multiplicity (two : (2 : K) ≠ 0) {G N : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = -G) (uG : IsUnit G) (hN : N.transpose * G + G * N = 0)
    {ι : Type} [Fintype ι] {len : ι → ℕ} {b : Basis (Σ i, Fin (len i)) K (Fin n → K)}
    (hb : IsJordan len (Matrix.toLin' N) b) {d : ℕ} (hd : Odd d) :
    Even (Fintype.card {i // len i = d}) := by
  obtain ⟨c, rfl⟩ := hd
  refine even_count two (ε := -1) (by rw [neg_one_smul, hG]) uG hN hb ?_
  rw [(even_two_mul c).neg_one_pow, mul_one]

end MovingFrames.Parity

open MovingFrames.Parity
#print axioms even_rank_of_skew
#print axioms orthogonal_multiplicity
#print axioms symplectic_multiplicity
