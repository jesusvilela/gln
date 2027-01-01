import MovingFrames.Phase24
import MovingFrames.Phase26

/-! Phase 32. Corrections after external review.

* `idealLabel` is multiplicative only on ideals coprime to M. For mixed
  products it fails. At M = 11, I = (11) and J = (2+i), the labels of I and
  IJ are 1 but that of J is not, see `review_control.py`. The theorem below
  states exactly the multiplicativity that holds.
* `FixesSelfDual U` says that C U fixes the image of 1 + S. It means
  "C U fixes every self-dual vector" only when 2 is a unit. Over ℤ/4 the
  orthogonal map diag(3,1,3,1) of determinant 1 satisfies the predicate
  while sending the self-dual vector e₁∧e₂ to 3 e₁∧e₂. The SO-non-conjugacy
  theorem of Phase 26 is unaffected: it uses the matrix predicate only. -/

namespace MovingFrames.Gauss
variable {M : ℤ}

/-- Multiplicativity of the ideal label on ideals coprime to M. -/
theorem idealLabel_mul (I J : Ideal GaussianInt)
    (hI : IsUnit (mk M (Submodule.IsPrincipal.generator I)))
    (hJ : IsUnit (mk M (Submodule.IsPrincipal.generator J))) :
    idealLabel M (I * J) = idealLabel M I * idealLabel M J := by
  set x := Submodule.IsPrincipal.generator I
  set y := Submodule.IsPrincipal.generator J
  have eI : Ideal.span {x} = I := Ideal.span_singleton_generator I
  have eJ : Ideal.span {y} = J := Ideal.span_singleton_generator J
  have hxy : IsUnit (mk M (x * y)) := by rw [map_mul]; exact hI.mul hJ
  rw [← eI, ← eJ, Ideal.span_singleton_mul_span_singleton, idealLabel_span _ hxy,
    idealLabel_span _ hI, idealLabel_span _ hJ]
  exact ray_mul x y hI hJ hxy

end MovingFrames.Gauss

namespace MovingFrames.Orth
open Matrix

section
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- For an involution S with 2 invertible, T kills the image of 1 + S
exactly when T kills every S-fixed vector. -/
theorem kills_image_iff (T S : Matrix ι ι R) (hS : S * S = 1) (two : IsUnit (2 : R)) :
    T * (1 + S) = 0 ↔ ∀ v : ι → R, S *ᵥ v = v → T *ᵥ v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨u, hu⟩ := two
    have e : (1 + S) *ᵥ ((↑u⁻¹ : R) • v) = v := by
      rw [mulVec_smul, add_mulVec, one_mulVec, hv, ← two_smul R v, smul_smul, ← hu,
        Units.inv_mul, one_smul]
    rw [← e, mulVec_mulVec, h, zero_mulVec]
  · intro h
    ext i j
    have fixed : S *ᵥ ((1 + S) *ᵥ Pi.single j 1) = (1 + S) *ᵥ Pi.single j 1 := by
      rw [mulVec_mulVec, Matrix.mul_add, Matrix.mul_one, hS, add_comm]
    have := congrFun (h _ fixed) i
    rw [mulVec_mulVec, mulVec_single] at this
    simpa using this

/-- The corrected reading of the Phase 26 test. -/
theorem fixesSelfDual_iff (U : Matrix (Fin 4) (Fin 4) R) (two : IsUnit (2 : R)) :
    FixesSelfDual U ↔ ∀ v, S *ᵥ v = v → C U *ᵥ v = v := by
  unfold FixesSelfDual
  rw [kills_image_iff _ _ S_sq two]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [sub_mulVec, one_mulVec, sub_eq_zero]

end

end MovingFrames.Orth

open MovingFrames.Gauss MovingFrames.Orth
#print axioms idealLabel_mul
#print axioms kills_image_iff
#print axioms fixesSelfDual_iff
