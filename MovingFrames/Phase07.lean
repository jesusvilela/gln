import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MovingFrames.Phase02

/-! Pad a finite probe by zeros. Its last boundary equation is x m = 0.
The recurrence then forces every later coordinate to vanish. -/
namespace MovingFrames
open LinearMap Module
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (N : Module.End F V) (m : ℕ)

def probe : Submodule F (ℕ → V) where
  carrier := {x | x m = 0 ∧ ∀ j, x (j+1) = -N (x j)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨by simp [hx.1, hy.1], fun j => ?_⟩
    simp [hx.2, hy.2, add_comm]
  smul_mem' := by
    intro a x hx
    refine ⟨by simp [hx.1], fun j => ?_⟩
    simp [hx.2]

theorem history (x : probe N m) (j : ℕ) :
    x.val j = ((-N)^j) (x.val 0) := by
  induction j with
  | zero => rfl
  | succ k ih => rw [x.property.2, ih, pow_succ', End.mul_apply, neg_apply]

theorem signed_zero (x : V) :
    ((-N)^m) x = 0 ↔ (N^m) x = 0 := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_pow]
  · rw [h.neg_pow, neg_apply, neg_eq_zero]

/-- Evaluation and reconstruction are linear inverses, including for m = 0. -/
def readProbe : probe N m ≃ₗ[F] ker (N^m) where
  toFun x := ⟨x.val 0, (signed_zero N m _).mp ((history N m x m).symm.trans x.property.1)⟩
  invFun v := ⟨fun j => ((-N)^j) v.val, (signed_zero N m _).mpr v.property,
    fun j => by simp only [pow_succ', End.mul_apply, neg_apply]⟩
  left_inv x := Subtype.ext (funext fun j => (history N m x j).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem probe_dimension : finrank F (probe N m) = finrank F (ker (N^m)) :=
  (readProbe N m).finrank_eq

end MovingFrames
