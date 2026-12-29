import MovingFrames.Phase02

namespace MovingFrames
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- Every step of a block diagonal operator acts independently on the two histories. -/
theorem block_power (N : Module.End F V) (M : Module.End F W) (j : ℕ) (z : V × W) :
    (N.prodMap M ^ j) z = ((N ^ j) z.1, (M ^ j) z.2) := by
  induction j with
  | zero => rfl
  | succ k ih => simp only [pow_succ', Module.End.mul_apply, ih, LinearMap.prodMap_apply]

theorem layer_sum (N : Module.End F V) (M : Module.End F W) (j : ℕ) :
    layer (N.prodMap M) j = (layer N j).prod (layer M j) := by
  ext z
  change z ∈ layer (N.prodMap M) j ↔ z.1 ∈ layer N j ∧ z.2 ∈ layer M j
  simp only [mem_layer, block_power, LinearMap.prodMap_apply, Prod.ext_iff]
  constructor
  · rintro ⟨⟨a,b⟩, w, c,d⟩
    exact ⟨⟨a,w.1,c⟩, b,w.2,d⟩
  · rintro ⟨⟨a,x,c⟩,b,y,d⟩
    exact ⟨⟨a,b⟩,(x,y),c,d⟩

/-- Take e = finSumFinEquiv for the reindexing at Challenge.lean:34335. -/
theorem reindexed_sum {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : Matrix ι ι F) (B : Matrix κ κ F) (e : ι ⊕ κ ≃ τ) (j : ℕ) (x : τ → F) :
    x ∈ layer (Matrix.reindex e e (Matrix.fromBlocks A 0 0 B)).mulVecLin j ↔
      (x ∘ e ∘ Sum.inl) ∈ layer A.mulVecLin j ∧
      (x ∘ e ∘ Sum.inr) ∈ layer B.mulVecLin j := by
  let split := (LinearEquiv.funCongrLeft F F e).trans
    (LinearEquiv.sumArrowLequivProdArrow ι κ F F)
  let D := Matrix.reindex e e (Matrix.fromBlocks A 0 0 B)
  have h (v : τ → F) : split (D.mulVecLin v) =
      (A.mulVecLin.prodMap B.mulVecLin) (split v) := by
    change (D.mulVec v ∘ e ∘ Sum.inl, D.mulVec v ∘ e ∘ Sum.inr) =
      (A.mulVec (v ∘ e ∘ Sum.inl), B.mulVec (v ∘ e ∘ Sum.inr))
    simp [D, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Matrix.fromBlocks_mulVec, Function.comp_def]
  rw [← transport _ _ split h j x, layer_sum]
  rfl

end MovingFrames
