import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Phase 62. Alternating matrices: the determinant vanishes in odd size over any commutative
ring, and the rank is even over any field. Depends on Mathlib only. -/

namespace MovingFrames.Alternating
open Module Matrix

/-- P104: an alternating matrix of odd size has determinant 0. The terms of σ and σ⁻¹ cancel,
and an involution of a set of odd size has a fixed point, where the diagonal is zero. -/
theorem det_eq_zero_of_odd {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A.transpose = -A) (h0 : ∀ i, A i i = 0)
    (ho : Odd (Fintype.card ι)) : A.det = 0 := by
  have sk : ∀ i j, A i j = -A j i := fun i j => congrFun (congrFun hA j) i
  rw [det_apply]
  refine Finset.sum_involution (fun σ _ => σ⁻¹) (fun σ _ => ?_) (fun σ _ hσ e => hσ ?_)
    (fun _ _ => Finset.mem_univ _) (fun σ _ => inv_inv σ)
  · have e : ∏ i, A (σ⁻¹ i) i = -∏ i, A (σ i) i := by
      have c : ∏ i, A (σ⁻¹ i) i = ∏ i, A i (σ i) := by
        rw [← Equiv.prod_comp σ]
        exact Finset.prod_congr rfl fun i _ => by
          rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
      rw [c, Finset.prod_congr rfl fun i _ => sk i (σ i), Finset.prod_neg, Finset.card_univ,
        ho.neg_one_pow, neg_one_mul]
    rw [Equiv.Perm.sign_inv, e, smul_neg, add_neg_cancel]
  · have h2 : σ ^ 2 ^ 1 = 1 := by
      rw [pow_one, sq]
      nth_rw 1 [← e]
      exact inv_mul_cancel σ
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1)
      (fun hd => Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2 hd)) h2
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, h0]), smul_zero]

/-- The quadratic form of an alternating matrix is zero. -/
theorem dotProduct_mulVec_self {ι R : Type*} [Fintype ι] [CommRing R] {A : Matrix ι ι R}
    (hA : A.transpose = -A) (h0 : ∀ i, A i i = 0) (u : ι → R) : u ⬝ᵥ A *ᵥ u = 0 := by
  classical
  have sk : ∀ i j, A i j = -A j i := fun i j => congrFun (congrFun hA j) i
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) (fun x _ => ?_) (fun x _ hx e => hx ?_)
    (fun _ _ => by simp) (fun _ _ => rfl)
  · rw [sk x.1 x.2]; ring
  · have : x.2 = x.1 := congrArg Prod.fst e
    rw [this, h0]; ring

/-- P105: an alternating matrix over a field has even rank. -/
theorem even_rank {ι K : Type*} [Fintype ι] [Field K] {A : Matrix ι ι K}
    (hA : A.transpose = -A) (h0 : ∀ i, A i i = 0) : Even A.rank := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker A.mulVecLin)
  have hr : A.rank = finrank K W := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Matrix.rank]; omega
  rw [hr]
  let b := finBasis K W
  let C : Matrix ι (Fin (finrank K W)) K := Matrix.of fun i j => (b j : ι → K) i
  have hC : ∀ v, C *ᵥ v = ((∑ j, v j • b j : W) : ι → K) := by
    intro v
    funext i
    simp [C, mulVec, dotProduct, mul_comm]
  have hS : (C.transpose * A * C).transpose = -(C.transpose * A * C) := by
    simp only [transpose_mul, transpose_transpose, hA, Matrix.mul_assoc, Matrix.neg_mul,
      Matrix.mul_neg]
  have hS0 : ∀ j, (C.transpose * A * C) j j = 0 := by
    intro j
    have := dotProduct_mulVec_self hA h0 fun i => C i j
    rw [← this, Matrix.mul_assoc]
    rfl
  by_contra ho
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2
    (det_eq_zero_of_odd hS hS0 (by rw [Fintype.card_fin]; exact Nat.not_even_iff_odd.1 ho))
  have e' : C.transpose *ᵥ (A *ᵥ (C *ᵥ v)) = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec]; exact e
  have hw : ∀ u : ι → K, u ⬝ᵥ A *ᵥ (C *ᵥ v) = 0 := by
    intro u
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1
      (show u ∈ LinearMap.ker A.mulVecLin ⊔ W by rw [hW.sup_eq_top]; trivial)
    have hk : A *ᵥ k = 0 := hk
    have h1 : k ⬝ᵥ A *ᵥ (C *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, hk, neg_zero, zero_dotProduct]
    have h2 : w ⬝ᵥ A *ᵥ (C *ᵥ v) = 0 := by
      have hw' : w = C *ᵥ (b.repr ⟨w, hw⟩) := by rw [hC, b.sum_repr]
      rw [hw', dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, e', zero_dotProduct]
    rw [add_dotProduct, h1, h2, add_zero]
  have hk : C *ᵥ v ∈ LinearMap.ker A.mulVecLin := by
    show A *ᵥ (C *ᵥ v) = 0
    exact dotProduct_eq_zero _ fun u => by rw [dotProduct_comm]; exact hw u
  have hz : C *ᵥ v = 0 :=
    Submodule.disjoint_def.1 hW.disjoint _ hk (by rw [hC]; exact Subtype.property _)
  rw [hC] at hz
  have hz' : ∑ j, v j • b j = 0 := Subtype.ext hz
  exact hv (funext fun j => Fintype.linearIndependent_iff.1 b.linearIndependent v hz' j)

end MovingFrames.Alternating

open MovingFrames.Alternating
#print axioms det_eq_zero_of_odd
#print axioms even_rank
