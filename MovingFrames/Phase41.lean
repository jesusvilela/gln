import MovingFrames.Phase40

/-! Phase 41. The canonical subspace is Lagrangian for uniform classes
[2s,…,2s], without Jordan chains. -/

namespace MovingFrames.Canon
open LinearMap Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- P56: dim (im Nⁱ ⊓ ker Nⁱ) = rank Nⁱ − rank N²ⁱ. -/
theorem piece_dim (N : Module.End K V) (i : ℕ) :
    finrank K (range (N ^ i) ⊓ ker (N ^ i) : Submodule K V) + finrank K (range (N ^ (i + i))) =
      finrank K (range (N ^ i)) := by
  have h := ((N ^ i).domRestrict (range (N ^ i))).finrank_range_add_finrank_ker
  rw [range_domRestrict, ← range_comp, ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  have e : (N ^ i).comp (N ^ i) = N ^ (i + i) := by rw [pow_add]; rfl
  rw [e] at h
  omega

/-- P57. -/
theorem canon_lagrangian_uniform (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Module.End K V) (h : ∀ x y, B (N x) y = -B x (N y)) (s : ℕ)
    (hz : N ^ (s + s) = 0) (hr : 2 * finrank K (range (N ^ s)) = finrank K V) :
    2 * finrank K (canon N) = finrank K V := by
  have hp := piece_dim N s
  rw [hz, range_zero, finrank_bot] at hp
  have hle : range (N ^ s) ⊓ ker (N ^ s) ≤ canon N :=
    le_iSup (fun i => range (N ^ i) ⊓ ker (N ^ i)) s
  have := Submodule.finrank_mono hle
  have := canon_half B hB N h
  omega

end MovingFrames.Canon

open MovingFrames.Canon
#print axioms piece_dim
#print axioms canon_lagrangian_uniform
