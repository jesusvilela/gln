import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A vector in layer j is killed now but has a history of j steps.
An invertible change of frame must carry the history as well as the endpoint. -/
namespace MovingFrames
open LinearMap
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

def layer (N : Module.End F V) (j : ℕ) : Submodule F V :=
  ker N ⊓ range (N ^ j)

theorem mem_layer (N : Module.End F V) (j : ℕ) (x : V) :
    x ∈ layer N j ↔ N x = 0 ∧ ∃ y, (N ^ j) y = x := Iff.rfl

theorem nested (N : Module.End F V) (j : ℕ) : layer N (j+1) ≤ layer N j := by
  intro x hx
  obtain ⟨h, y, rfl⟩ := (mem_layer ..).mp hx
  exact (mem_layer ..).mpr ⟨h, N y, by rw [pow_succ, Module.End.mul_apply]⟩

theorem transport (N : Module.End F V) (M : Module.End F W) (e : V ≃ₗ[F] W)
    (h : ∀ v, e (N v) = M (e v)) (j : ℕ) (x : V) :
    e x ∈ layer M j ↔ x ∈ layer N j := by
  have hp (v : V) : e ((N ^ j) v) = (M ^ j) (e v) := by
    induction j with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply,
        Module.End.mul_apply, h, ih]
  rw [mem_layer, mem_layer, ← h, map_eq_zero_iff e e.injective]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨v, e.injective ((hp v).trans hw)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨e v, (hp v).symm⟩

/-- Literally the matrix expression in Challenge.lean at line 1225. -/
theorem matrix_layer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι F) (j : ℕ) :
    layer N.mulVecLin j = ker N.mulVecLin ⊓ range (N ^ j).mulVecLin := by
  unfold layer
  rw [show (N ^ j).mulVecLin = N.mulVecLin ^ j from Matrix.toLin'_pow N j]

/-- Only the N-intertwining clause of the challenge's Iso is needed. -/
theorem matrix_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι F) (X : (Matrix ι ι F)ˣ) (h : X.val * A = B * X.val)
    (j : ℕ) (x : ι → F) :
    X.val.mulVec x ∈ layer B.mulVecLin j ↔ x ∈ layer A.mulVecLin j := by
  have bij : Function.Bijective X.val.mulVecLin := by
    refine ⟨Matrix.mulVec_injective_of_isUnit X.isUnit, fun y => ?_⟩
    exact ⟨X.inv.mulVec y, by simp [Matrix.mulVec_mulVec]⟩
  apply transport A.mulVecLin B.mulVecLin (LinearEquiv.ofBijective _ bij) _ j x
  intro v
  change X.val.mulVec (A.mulVec v) = B.mulVec (X.val.mulVec v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

end MovingFrames
