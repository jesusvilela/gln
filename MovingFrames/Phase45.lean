import MovingFrames.Phase42
import MovingFrames.Phase44

/-! Phase 45. Gluing witnesses in split coordinates. -/

namespace MovingFrames.Compound
open LinearMap Module MovingFrames.Canon

variable {K : Type*} [Field K] {a b : ℕ}

/-- Low to low, high to high. -/
def τ (a b : ℕ) : Fin ((a + b) + (a + b)) ≃ Fin (a + a) ⊕ Fin (b + b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)))

theorem τ_castAdd_castAdd (k : Fin a) :
    τ a b (Fin.castAdd (a + b) (Fin.castAdd b k)) = Sum.inl (Fin.castAdd a k) := by simp only [τ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]; rfl
theorem τ_castAdd_natAdd (k : Fin b) :
    τ a b (Fin.castAdd (a + b) (Fin.natAdd a k)) = Sum.inr (Fin.castAdd b k) := by simp only [τ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl]; rfl
theorem τ_natAdd_castAdd (k : Fin a) :
    τ a b (Fin.natAdd (a + b) (Fin.castAdd b k)) = Sum.inl (Fin.natAdd a k) := by simp only [τ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]; rfl
theorem τ_natAdd_natAdd (k : Fin b) :
    τ a b (Fin.natAdd (a + b) (Fin.natAdd a k)) = Sum.inr (Fin.natAdd b k) := by simp only [τ, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]; rfl

def glue (N₁ : Matrix (Fin (a + a)) (Fin (a + a)) K) (N₂ : Matrix (Fin (b + b)) (Fin (b + b)) K) :
    Matrix (Fin ((a + b) + (a + b))) (Fin ((a + b) + (a + b))) K :=
  Matrix.reindex (τ a b).symm (τ a b).symm (Matrix.fromBlocks N₁ 0 0 N₂)

/-- The vector equivalence induced by τ. -/
def eg (a b : ℕ) : ((Fin (a + a) → K) × (Fin (b + b) → K)) ≃ₗ[K] (Fin ((a + b) + (a + b)) → K) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin (a + a)) (Fin (b + b)) K K).symm.trans
    (LinearEquiv.funCongrLeft K K (τ a b))

theorem eg_symm_apply (v : Fin ((a + b) + (a + b)) → K) :
    (eg (K := K) a b).symm v =
      (fun x => v ((τ a b).symm (Sum.inl x)), fun y => v ((τ a b).symm (Sum.inr y))) := rfl

/-- P66. -/
theorem conj_glue (N₁ : Matrix (Fin (a + a)) (Fin (a + a)) K)
    (N₂ : Matrix (Fin (b + b)) (Fin (b + b)) K) :
    (eg (K := K) a b).conj ((Matrix.toLin' N₁).prodMap (Matrix.toLin' N₂)) =
      Matrix.toLin' (glue N₁ N₂) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [Matrix.toLin'_apply, glue, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [LinearEquiv.conj_apply, eg, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearMap.prodMap_apply,
    LinearEquiv.funCongrLeft_apply, Function.comp_apply, Equiv.symm_symm]
  rcases h : τ a b i with r | r <;>
    simp [h, Matrix.fromBlocks_mulVec, Matrix.toLin'_apply, LinearEquiv.funCongrLeft,
      LinearMap.funLeft, LinearEquiv.sumArrowLequivProdArrow, Function.comp_def, Sum.elim] <;> rfl

theorem N₁_castAdd_natAdd {n : ℕ} (x : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    N₁ x (Fin.castAdd n i) (Fin.natAdd n j) = x i j := by
  simp only [N₁, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]

theorem mem_range_M₀ {n : ℕ} (v : Fin (n + n) → K) :
    v ∈ range (Matrix.toLin' (M₀ (R := K) (n := n))) ↔ ∀ k, v (Fin.natAdd n k) = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ k
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    simp only [M₀, N₁_natAdd_row, zero_mul, Finset.sum_const_zero]
  · intro hv
    refine ⟨fun i => Fin.addCases (fun _ => 0) (fun k => v (Fin.castAdd n k)) i, ?_⟩
    funext i
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [M₀, N₁_castAdd_col, zero_mul, Finset.sum_const_zero, zero_add, Fin.addCases_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [N₁_castAdd_natAdd, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [N₁_natAdd_row, zero_mul, Finset.sum_const_zero, hv k]

/-- P67. -/
theorem canon_glue (N₁ : Matrix (Fin (a + a)) (Fin (a + a)) K)
    (N₂ : Matrix (Fin (b + b)) (Fin (b + b)) K)
    (h₁ : canon (Matrix.toLin' N₁) = range (Matrix.toLin' (M₀ (R := K) (n := a))))
    (h₂ : canon (Matrix.toLin' N₂) = range (Matrix.toLin' (M₀ (R := K) (n := b)))) :
    canon (Matrix.toLin' (glue N₁ N₂)) = range (Matrix.toLin' (M₀ (R := K) (n := a + b))) := by
  rw [← conj_glue, canon_conj, canon_prod, h₁, h₂]
  ext v
  rw [Submodule.mem_map_equiv, Submodule.mem_prod, mem_range_M₀, mem_range_M₀, mem_range_M₀,
    eg_symm_apply]
  have e₁ : ∀ k : Fin a, (τ a b).symm (Sum.inl (Fin.natAdd a k)) =
      Fin.natAdd (a + b) (Fin.castAdd b k) := fun k => by
    rw [Equiv.symm_apply_eq, τ_natAdd_castAdd]
  have e₂ : ∀ k : Fin b, (τ a b).symm (Sum.inr (Fin.natAdd b k)) =
      Fin.natAdd (a + b) (Fin.natAdd a k) := fun k => by
    rw [Equiv.symm_apply_eq, τ_natAdd_natAdd]
  simp only [e₁, e₂]
  constructor
  · rintro ⟨hx, hy⟩ k
    exact Fin.addCases (fun k => hx k) (fun k => hy k) k
  · intro hv
    exact ⟨fun k => hv _, fun k => hv _⟩

/-! ### The split form glues (P68) -/

theorem τ_pairing (i : Fin ((a + b) + (a + b))) :
    τ a b (pairing (a + b) i) = Sum.map (pairing a) (pairing b) (τ a b i) := by
  induction i using Fin.addCases with
  | left x =>
    induction x using Fin.addCases with
    | left k => simp only [pairing_castAdd, τ_castAdd_castAdd, τ_natAdd_castAdd, Sum.map_inl]
    | right k => simp only [pairing_castAdd, τ_castAdd_natAdd, τ_natAdd_natAdd, Sum.map_inr]
  | right x =>
    induction x using Fin.addCases with
    | left k => simp only [pairing_natAdd, τ_castAdd_castAdd, τ_natAdd_castAdd, Sum.map_inl]
    | right k => simp only [pairing_natAdd, τ_castAdd_natAdd, τ_natAdd_natAdd, Sum.map_inr]

theorem glue_split : glue (split (R := K) a) (split b) = split (a + b) := by
  have hp : ∀ r, pairing (a + b) ((τ a b).symm r) =
      (τ a b).symm (Sum.map (pairing a) (pairing b) r) := fun r => by
    rw [Equiv.eq_symm_apply, τ_pairing, Equiv.apply_symm_apply]
  ext i j
  obtain ⟨r, rfl⟩ : ∃ r, i = (τ a b).symm r := ⟨τ a b i, by simp⟩
  obtain ⟨t, rfl⟩ : ∃ t, j = (τ a b).symm t := ⟨τ a b j, by simp⟩
  simp only [glue, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, split_apply, hp, Equiv.apply_eq_iff_eq]
  rcases r with r | r <;> rcases t with t | t <;> simp [eq_comm]

section Algebra
variable (N₁ N₁' : Matrix (Fin (a + a)) (Fin (a + a)) K)
  (N₂ N₂' : Matrix (Fin (b + b)) (Fin (b + b)) K)

theorem glue_mul : glue N₁ N₂ * glue N₁' N₂' = glue (N₁ * N₁') (N₂ * N₂') := by
  rw [glue, glue, glue, ← Matrix.coe_reindexLinearEquiv K K, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp

theorem glue_add : glue N₁ N₂ + glue N₁' N₂' = glue (N₁ + N₁') (N₂ + N₂') := by
  rw [glue, glue, glue, ← Matrix.coe_reindexLinearEquiv K K, ← map_add, Matrix.fromBlocks_add]
  simp

theorem glue_transpose : (glue N₁ N₂).transpose = glue N₁.transpose N₂.transpose := by
  rw [glue, glue, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]
  simp

theorem glue_zero : glue (0 : Matrix (Fin (a + a)) (Fin (a + a)) K)
    (0 : Matrix (Fin (b + b)) (Fin (b + b)) K) = 0 := by
  rw [glue, Matrix.fromBlocks_zero]; simp

end Algebra

theorem lie_glue {N₁ : Matrix (Fin (a + a)) (Fin (a + a)) K} {N₂ : Matrix (Fin (b + b)) (Fin (b + b)) K}
    (h₁ : N₁.transpose * split a + split a * N₁ = 0) (h₂ : N₂.transpose * split b + split b * N₂ = 0) :
    (glue N₁ N₂).transpose * split (a + b) + split (a + b) * glue N₁ N₂ = 0 := by
  rw [← glue_split, glue_transpose, glue_mul, glue_mul, glue_add, h₁, h₂, glue_zero]

/-- Glued witnesses split under SO. -/
theorem glue_obstruction (N₁ : Matrix (Fin (a + a)) (Fin (a + a)) K)
    (N₂ : Matrix (Fin (b + b)) (Fin (b + b)) K)
    (h₁ : canon (Matrix.toLin' N₁) = range (Matrix.toLin' (M₀ (R := K) (n := a))))
    (h₂ : canon (Matrix.toLin' N₂) = range (Matrix.toLin' (M₀ (R := K) (n := b))))
    (i₀ : Fin (a + b)) (two : (2 : K) ≠ 0) :
    ¬ ∃ X : Matrix (Fin ((a + b) + (a + b))) (Fin ((a + b) + (a + b))) K,
      X.transpose * split _ * X = split _ ∧ X.det = 1 ∧
      X * glue N₁ N₂ = (Pm i₀ * glue N₁ N₂ * Pm i₀) * X :=
  not_SO_of_canon i₀ two _ (canon_glue N₁ N₂ h₁ h₂)

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms conj_glue
#print axioms canon_glue
#print axioms glue_split
#print axioms lie_glue
#print axioms glue_obstruction
