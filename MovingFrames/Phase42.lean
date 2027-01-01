import MovingFrames.Phase39
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Phase 42. The canonical subspace of a block-diagonal endomorphism is the
product of the canonical subspaces. -/

namespace MovingFrames.Canon
open LinearMap Module

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

theorem prodMap_pow (N₁ : Module.End R V) (N₂ : Module.End R W) (i : ℕ) :
    (N₁.prodMap N₂) ^ i = (N₁ ^ i).prodMap (N₂ ^ i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ, ih, prodMap_mul, pow_succ, pow_succ]

theorem iSup_prod {ι : Type*} (a : ι → Submodule R V) (b : ι → Submodule R W) :
    (⨆ i, (a i).prod (b i)) = (⨆ i, a i).prod (⨆ i, b i) := by
  apply le_antisymm
  · exact iSup_le fun i => Submodule.prod_mono (le_iSup a i) (le_iSup b i)
  · have e : (⨆ i, a i).prod (⨆ i, b i) =
        (⨆ i, a i).prod ⊥ ⊔ (⊥ : Submodule R V).prod (⨆ i, b i) := by
      rw [Submodule.prod_sup_prod, sup_bot_eq, bot_sup_eq]
    rw [e, ← Submodule.map_inl, ← Submodule.map_inr, Submodule.map_iSup, Submodule.map_iSup]
    refine sup_le (iSup_le fun i => ?_) (iSup_le fun i => ?_)
    · rw [Submodule.map_inl]
      exact (Submodule.prod_mono le_rfl bot_le).trans (le_iSup (fun i => (a i).prod (b i)) i)
    · rw [Submodule.map_inr]
      exact (Submodule.prod_mono bot_le le_rfl).trans (le_iSup (fun i => (a i).prod (b i)) i)

/-- P58. -/
theorem canon_prod (N₁ : Module.End R V) (N₂ : Module.End R W) :
    canon (N₁.prodMap N₂) = (canon N₁).prod (canon N₂) := by
  unfold canon
  simp_rw [prodMap_pow, range_prodMap, ker_prodMap, Submodule.prod_inf_prod]
  exact iSup_prod _ _

/-- A product of submodules is equivalent to the product of the types. -/
def prodEquiv' (p : Submodule R V) (q : Submodule R W) : (p.prod q) ≃ₗ[R] p × q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- P59. -/
theorem finrank_canon_prod {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (N₁ : Module.End K V) (N₂ : Module.End K W) :
    finrank K (canon (N₁.prodMap N₂)) = finrank K (canon N₁) + finrank K (canon N₂) := by
  rw [canon_prod, (prodEquiv' _ _).finrank_eq, Module.finrank_prod]

end MovingFrames.Canon

open MovingFrames.Canon
#print axioms canon_prod
#print axioms finrank_canon_prod
