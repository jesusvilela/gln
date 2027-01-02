import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Module.Submodule.Map

/-! Phase 39. The canonical Lagrangian L(N) = ⨆ᵢ (im Nⁱ ⊓ ker Nⁱ):
transport under conjugation, and isotropy for a skew N. No Jordan chains. -/

namespace MovingFrames.Canon
open LinearMap

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The canonical subspace of an endomorphism. -/
def canon (N : Module.End R V) : Submodule R V :=
  ⨆ i : ℕ, range (N ^ i) ⊓ ker (N ^ i)

theorem conj_pow (e : V ≃ₗ[R] W) (N : Module.End R V) (i : ℕ) :
    (e.conj N) ^ i = e.conj (N ^ i) := by
  induction i with
  | zero => ext x; simp [LinearEquiv.conj_apply]
  | succ i ih => rw [pow_succ, ih, pow_succ]; ext x; simp [LinearEquiv.conj_apply]

theorem range_conj (e : V ≃ₗ[R] W) (M : Module.End R V) :
    range (e.conj M) = (range M).map (e : V →ₗ[R] W) := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    exact ⟨M (e.symm x), ⟨e.symm x, rfl⟩, by simp [LinearEquiv.conj_apply]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, by simp [LinearEquiv.conj_apply]⟩

theorem ker_conj (e : V ≃ₗ[R] W) (M : Module.End R V) :
    ker (e.conj M) = (ker M).map (e : V →ₗ[R] W) := by
  ext y; constructor
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    have : e (M (e.symm y)) = 0 := by simpa [LinearEquiv.conj_apply] using hy
    simpa using this
  · rintro ⟨x, hx, rfl⟩
    simp [LinearEquiv.conj_apply, mem_ker.mp hx]

/-- P52. -/
theorem canon_conj (e : V ≃ₗ[R] W) (N : Module.End R V) :
    canon (e.conj N) = (canon N).map (e : V →ₗ[R] W) := by
  rw [canon, canon, Submodule.map_iSup]
  congr 1; ext1 i
  rw [conj_pow, range_conj, ker_conj, Submodule.map_inf _ e.injective]

section Skew
variable (B : LinearMap.BilinForm R V) (N : Module.End R V)

theorem skew_pow (h : ∀ x y, B (N x) y = -B x (N y)) (k : ℕ) (x y : V) :
    B ((N ^ k) x) y = (-1) ^ k * B x ((N ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have hc : N ((N ^ k) y) = (N ^ k) (N y) := by
      rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply]
    rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ', Module.End.mul_apply, hc]
    ring

theorem skew_pow' (h : ∀ x y, B (N x) y = -B x (N y)) (k : ℕ) (x y : V) :
    B x ((N ^ k) y) = (-1) ^ k * B ((N ^ k) x) y := by
  rw [skew_pow B N h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem piece_orth (h : ∀ x y, B (N x) y = -B x (N y)) {i j : ℕ} {u w : V}
    (hu : u ∈ range (N ^ i) ⊓ ker (N ^ i)) (hw : w ∈ range (N ^ j) ⊓ ker (N ^ j)) :
    B u w = 0 := by
  rcases le_total i j with hij | hji
  · obtain ⟨b, rfl⟩ := hw.1
    have : (N ^ j) u = 0 := by
      rw [← Nat.sub_add_cancel hij, pow_add, Module.End.mul_apply, mem_ker.mp hu.2, map_zero]
    rw [skew_pow' B N h, this, map_zero, LinearMap.zero_apply, mul_zero]
  · obtain ⟨a, rfl⟩ := hu.1
    have : (N ^ i) w = 0 := by
      rw [← Nat.sub_add_cancel hji, pow_add, Module.End.mul_apply, mem_ker.mp hw.2, map_zero]
    rw [skew_pow B N h, this, map_zero, mul_zero]

/-- P53: L(N) is isotropic for any skew N. -/
theorem canon_isotropic (h : ∀ x y, B (N x) y = -B x (N y)) {u w : V}
    (hu : u ∈ canon N) (hw : w ∈ canon N) : B u w = 0 := by
  unfold canon at hu hw
  refine Submodule.iSup_induction _ (motive := fun u => B u w = 0) hu ?_ ?_ ?_
  · intro i u hu
    refine Submodule.iSup_induction _ (motive := fun w => B u w = 0) hw ?_ ?_ ?_
    · intro j w hw; exact piece_orth B N h hu hw
    · simp
    · intro w₁ w₂ h₁ h₂; rw [map_add, h₁, h₂, add_zero]
  · simp
  · intro u₁ u₂ h₁ h₂; rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

end Skew

end MovingFrames.Canon

open MovingFrames.Canon
#print axioms canon_conj
#print axioms canon_isotropic
