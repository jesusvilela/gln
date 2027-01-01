import MovingFrames.Phase52
import Mathlib.Algebra.Lie.Classical

/-! Phase 55. The splitting theorem stated without this programme's definitions, for every
nondegenerate symmetric form. -/

namespace MovingFrames.Parity
open Module MovingFrames.Jordan

variable {K : Type*} [Field K] {n : ℕ}

/-- P91: let 2 ≠ 0, G symmetric and invertible, N nilpotent and G-skew. Every isometry of G
commuting with N has determinant 1 iff 2 dim ker Nᵈ = dim ker Nᵈ⁻¹ + dim ker Nᵈ⁺¹ for every
odd d, that is, iff N has no Jordan block of odd size. -/
theorem centralizer_det_one_iff (two : (2 : K) ≠ 0) {G N : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = G) (uG : IsUnit G) (hN : N.transpose * G + G * N = 0)
    (nil : IsNilpotent N) :
    (∀ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G → X * N = N * X → X.det = 1) ↔
      ∀ c : ℕ, 2 * finrank K (LinearMap.ker (N ^ (2 * c + 1)).mulVecLin) =
        finrank K (LinearMap.ker (N ^ (2 * c)).mulVecLin) +
          finrank K (LinearMap.ker (N ^ (2 * c + 2)).mulVecLin) := by
  obtain ⟨k, hk⟩ := nil
  obtain ⟨ι, _, len, b, hb⟩ := exists_jordan (N := Matrix.toLin' N) (n := k)
    (by rw [Compound.toLin'_pow, hk, map_zero])
  have ndg : (Matrix.toBilin' G).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
      ((Matrix.isUnit_iff_isUnit_det _).1 uG).ne_zero
  have dims : ∀ m, ∑ i, (len i - m) + finrank K (LinearMap.ker (N ^ m).mulVecLin) = n := by
    intro m
    have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' N ^ m)
    rw [rank_pow_jordan hb, Compound.toLin'_pow, Matrix.toLin'_apply', finrank_fin_fun] at this
    exact this
  have key : (∀ c : ℕ, 2 * finrank K (LinearMap.ker (N ^ (2 * c + 1)).mulVecLin) =
      finrank K (LinearMap.ker (N ^ (2 * c)).mulVecLin) +
        finrank K (LinearMap.ker (N ^ (2 * c + 2)).mulVecLin)) ↔ ∀ i, Even (len i) := by
    have card : ∀ c, 2 * finrank K (LinearMap.ker (N ^ (2 * c + 1)).mulVecLin) =
        finrank K (LinearMap.ker (N ^ (2 * c)).mulVecLin) +
          finrank K (LinearMap.ker (N ^ (2 * c + 2)).mulVecLin) ↔
        Fintype.card {i // len i = 2 * c + 1} = 0 := by
      intro c
      have e := count_eq len (2 * c)
      have h₀ := dims (2 * c)
      have h₁ := dims (2 * c + 1)
      have h₂ := dims (2 * c + 2)
      omega
    simp only [card, Fintype.card_eq_zero_iff]
    constructor
    · intro h i
      by_contra hi
      obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 hi
      exact (h c).false ⟨i, hc⟩
    · rintro h c
      refine ⟨fun x => ?_⟩
      have := h x.1
      rw [x.2] at this
      exact Nat.not_even_iff_odd.2 ⟨c, rfl⟩ this
  rw [key]
  constructor
  · intro h i
    by_contra hi
    obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 hi
    obtain ⟨x, hx0, hx1⟩ := exists_anisotropic two _ ndg (toBilin'_symm hG)
      (Compound.skew_of_lie _ _ hN) hb hc
    rw [Compound.toLin'_pow, Matrix.toLin'_apply] at hx0
    rw [Compound.toLin'_pow, Matrix.toLin'_apply, Matrix.toBilin'_apply'] at hx1
    obtain ⟨Y, hY, hd, hYN⟩ := exists_det_neg hG hN x hx0 hx1
    have := h Y hY hYN
    rw [hd] at this
    exact two (by linear_combination -this)
  · intro he X hX hXN
    have hc : Commute (Matrix.toLin' X) (Matrix.toLin' N) := by
      show Matrix.toLin' X * Matrix.toLin' N = Matrix.toLin' N * Matrix.toLin' X
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
        ← Matrix.toLin'_mul, hXN]
    have := det_of_even _ ndg (Compound.skew_of_lie _ _ hN) (toBilin'_isometry hX) hc hb he
    rwa [LinearMap.det_toLin'] at this

/-- P92: the split form used throughout is Mathlib's form of type D. -/
theorem split_eq_JD {R : Type*} [CommRing R] (n : ℕ) :
    Compound.split (R := R) n = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (LieAlgebra.Orthogonal.JD (Fin n) R) := by
  rw [Compound.split_eq]; rfl

end MovingFrames.Parity

open MovingFrames.Parity
#print axioms centralizer_det_one_iff
#print axioms split_eq_JD
