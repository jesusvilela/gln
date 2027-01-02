import MovingFrames.Phase39
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Phase 40. An isotropic canonical subspace has at most half the dimension. -/

namespace MovingFrames.Canon
open LinearMap Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- P55. -/
theorem canon_half (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Module.End K V) (h : ∀ x y, B (N x) y = -B x (N y)) :
    2 * finrank K (canon N) ≤ finrank K V := by
  have hle : canon N ≤ B.orthogonal (canon N) := by
    intro w hw
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    exact canon_isotropic B N h hu hw
  have e := B.finrank_add_finrank_orthogonal' (canon N)
  rw [hB.ker_eq_bot, inf_bot_eq, finrank_bot] at e
  have := Submodule.finrank_mono hle
  omega

end MovingFrames.Canon

#print axioms MovingFrames.Canon.canon_half
