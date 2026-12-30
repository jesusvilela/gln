import MovingFrames.Phase12
import Mathlib.RingTheory.Coprime.Lemmas

namespace MovingFrames.Split.Fibre
variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] {p : ℕ}
    (D : Fibre R ι p)

/-- The selector is the zero extension of the principal ideal character
away from the product of the other primes. -/
theorem away [Fintype ι] [DecidableEq ι] {v : ι} {a : R}
    (ha : Selects D.P v a) (I : Ideal R) :
    D.keep a I ↔ IsCoprime I (∏ w ∈ Finset.univ.erase v, D.P w) := by
  rw [IsCoprime.prod_right_iff]
  constructor
  · intro h w hw
    have ne := (Finset.mem_erase.mp hw).1
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra ht
    have e := (D.maxi w).eq_of_le ht (le_sup_right : D.P w ≤ I ⊔ D.P w)
    exact ne ((ha w).mp (h w (e.symm ▸ le_sup_left)))
  · intro h w hw
    apply (ha w).mpr
    by_contra ne
    have e := Ideal.isCoprime_iff_sup_eq.mp (h w (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩))
    exact (D.maxi w).ne_top ((sup_eq_right.mpr hw).symm.trans e)

open Classical in
noncomputable def mask (a : R) : Ideal R →* ℂ where
  toFun I := if D.keep a I then 1 else 0
  map_one' := by
    have h : D.keep a 1 := by
      rw [Ideal.one_eq_top]
      exact fun w hw => ((D.maxi w).ne_top (top_unique hw)).elim
    simp only [h, ↓reduceIte]
  map_mul' I J := by
    by_cases h : D.keep a I <;> simp [D.keep_mul, h]

theorem mask_apply (a : R) (I : Ideal R) [Decidable (D.keep a I)] :
    D.mask a I = if D.keep a I then 1 else 0 := by
  by_cases h : D.keep a I <;> simp [mask,h]

/-- At every excluded place the mask vanishes. A unit-valued character cannot. -/
theorem excluded {v w : ι} {a : R} (ha : Selects D.P v a) (hw : w ≠ v) :
    D.mask a (D.P w) = 0 := by
  classical
  have h : ¬ D.keep a (D.P w) := fun ok => hw ((ha w).mp (ok w le_rfl))
  simp [mask_apply, h]

end MovingFrames.Split.Fibre
