import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-! Phase 48. Jordan bases for nilpotent operators: the easy direction. -/

namespace MovingFrames.Jordan
open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*} (len : ι → ℕ)

/-- The successor along a chain, or none at its end. -/
def step (len : ι → ℕ) (x : Σ i, Fin (len i)) : Option (Σ i, Fin (len i)) :=
  if h : x.2.val + 1 < len x.1 then some ⟨x.1, ⟨x.2.val + 1, h⟩⟩ else none

/-- N moves each basis vector one step along its chain. -/
def IsJordan (N : Module.End K V) (b : Basis (Σ i, Fin (len i)) K V) : Prop :=
  ∀ x, N (b x) = match step len x with
    | some y => b y
    | none => 0

/-- P76: Jordan bases of the same shape conjugate. -/
theorem conj_of_jordan {N : Module.End K V} {N' : Module.End K W}
    {b : Basis (Σ i, Fin (len i)) K V} {b' : Basis (Σ i, Fin (len i)) K W}
    (h : IsJordan len N b) (h' : IsJordan len N' b') :
    (b.equiv b' (Equiv.refl _)).conj N = N' := by
  apply b'.ext
  intro x
  rw [LinearEquiv.conj_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hx : (b.equiv b' (Equiv.refl _)).symm (b' x) = b x := by
    rw [LinearEquiv.symm_apply_eq, Basis.equiv_apply, Equiv.refl_apply]
  rw [hx, h x, h' x]
  cases step len x with
  | none => simp
  | some y => simp [Basis.equiv_apply]

/-- P77: powers move m steps. -/
theorem pow_jordan {N : Module.End K V} {b : Basis (Σ i, Fin (len i)) K V}
    (h : IsJordan len N b) (m : ℕ) (i : ι) (j : Fin (len i)) :
    (N ^ m) (b ⟨i, j⟩) =
      if hj : j.val + m < len i then b ⟨i, ⟨j.val + m, hj⟩⟩ else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h₁ h₂ h₂
    · rw [h, step]
      have e : j.val + m + 1 < len i := by omega
      simp only [e, ↓reduceDIte]
      simp [Nat.add_assoc]
    · rw [h, step]
      simp only [show ¬ (j.val + m + 1 < len i) by omega, ↓reduceDIte]
    · omega
    · simp

end MovingFrames.Jordan

open MovingFrames.Jordan
#print axioms conj_of_jordan
#print axioms pow_jordan
