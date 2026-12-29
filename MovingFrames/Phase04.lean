import MovingFrames.Phase03
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A wordlet is one left or right step. At total depth i+j only words
with exactly i left and j right steps survive on the two chosen histories. -/
namespace MovingFrames
open TensorProduct
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
variable (N : Module.End F V) (M : Module.End F W)

def total : Module.End F (V ⊗[F] W) :=
  TensorProduct.map N 1 + TensorProduct.map 1 M

theorem steps_commute :
    Commute (TensorProduct.map N (1 : Module.End F W))
      (TensorProduct.map (1 : Module.End F V) M) := by
  unfold Commute SemiconjBy
  rw [← TensorProduct.map_mul, ← TensorProduct.map_mul]
  simp

theorem cutoff {a b : ℕ} (h : N ^ a = 0) (k : M ^ b = 0) :
    total N M ^ (a+b-1) = 0 := by
  apply (steps_commute N M).add_pow_add_eq_zero_of_pow_eq_zero (m := a) (n := b)
  · simp [h, TensorProduct.map_zero_left]
  · simp [k, TensorProduct.map_zero_right]

private theorem past {i k : ℕ} {u : V} (hu : N ((N ^ i) u) = 0) (hk : i < k) :
    (N ^ k) u = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm (i+1), pow_add, Module.End.mul_apply, pow_succ',
      Module.End.mul_apply, hu, map_zero]

theorem top_wordlets (i j : ℕ) (u : V) (v : W)
    (hu : N ((N ^ i) u) = 0) (hv : M ((M ^ j) v) = 0) :
    (total N M ^ (i+j)) (u ⊗ₜ[F] v) =
      ((i+j).choose i : F) • (((N ^ i) u) ⊗ₜ[F] ((M ^ j) v)) := by
  unfold total
  rw [(steps_commute N M).add_pow, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [← TensorProduct.map_mul, Module.End.mul_apply, Nat.cast_smul_eq_nsmul]
  · intro l _ hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · simp [Module.End.mul_apply, past M hv (show j < i+j-l by omega)]
    · simp [Module.End.mul_apply, past N hu hl]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- The selected endpoints have a combined history in characteristic zero.
The binomial coefficient must be invertible to recover the endpoint itself. -/
theorem tensor_layer [CharZero F] {i j : ℕ} {x : V} {y : W}
    (hx : x ∈ layer N i) (hy : y ∈ layer M j) :
    x ⊗ₜ[F] y ∈ layer (total N M) (i+j) := by
  obtain ⟨hu,u,rfl⟩ := (mem_layer ..).mp hx
  obtain ⟨hv,v,rfl⟩ := (mem_layer ..).mp hy
  apply (mem_layer ..).mpr
  constructor
  · simp [total, hu, hv]
  · have hc : ((i+j).choose i : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    refine ⟨((i+j).choose i : F)⁻¹ • (u ⊗ₜ[F] v), ?_⟩
    rw [map_smul, top_wordlets N M i j u v hu hv, inv_smul_smul₀ hc]

open scoped Kronecker
open Matrix
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

private theorem kron_pow (A : Matrix ι ι F) (B : Matrix κ κ F) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

/-- The precise reindexed Kronecker sum at Challenge.lean:24637. -/
theorem reindexed_cutoff (A : Matrix ι ι F) (B : Matrix κ κ F) (e : ι × κ ≃ τ)
    {a b : ℕ} (h : A ^ a = 0) (k : B ^ b = 0) :
    (reindex e e (A ⊗ₖ (1 : Matrix κ κ F) + (1 : Matrix ι ι F) ⊗ₖ B)) ^ (a+b-1) = 0 := by
  let L := A ⊗ₖ (1 : Matrix κ κ F)
  let R := (1 : Matrix ι ι F) ⊗ₖ B
  have hc : Commute L R := by
    unfold Commute SemiconjBy L R
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp
  have hl : L ^ a = 0 := by rw [kron_pow, h, zero_kronecker]
  have hr : R ^ b = 0 := by rw [kron_pow, k, kronecker_zero]
  have hp (d : ℕ) : (reindex e e (L + R)) ^ d = reindex e e ((L+R) ^ d) := by
    induction d with
    | zero => simp [reindex_apply, submatrix_one_equiv]
    | succ d ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [reindex_apply, submatrix_mul_equiv]
  rw [hp, hc.add_pow_add_eq_zero_of_pow_eq_zero hl hr]
  rfl

end MovingFrames
