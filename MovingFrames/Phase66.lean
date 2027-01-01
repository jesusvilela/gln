import MovingFrames.Phase65

/-! Phase 66. The collision depth is the order of one element of the ray group.
With ρ = label(2+i) / label(2−i), the labels of (2+i)^j and (2−i)^j agree iff orderOf ρ divides j.
So the lower bound of Phase 21 and the upper bound of Phase 65 are bounds on orderOf ρ. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre
variable {M : ℤ}

/-- P112: the collision depths are exactly the multiples of orderOf ρ. -/
theorem collide_order (h5 : IsCoprime M 5) (j : ℕ) :
    idealLabel M (fibre.P 0 ^ j) = idealLabel M (fibre.P 1 ^ j) ↔
      orderOf (label h5 0 / label h5 1) ∣ j := by
  rw [← monoIdeal_single, ← monoIdeal_single, idealLabel_mono h5, idealLabel_mono h5,
    mono_single, mono_single, orderOf_dvd_iff_pow_eq_one]
  let _ : CommGroup (Ray M) := QuotientGroup.Quotient.commGroup _
  have c : (label h5 0 / label h5 1) ^ j = label h5 0 ^ j / label h5 1 ^ j := div_pow _ _ j
  rw [c, div_eq_one]

/-- P113 (c): the order is positive, since the ray group is finite. -/
theorem order_pos (h5 : IsCoprime M 5) (hM : M ≠ 0) : 0 < orderOf (label h5 0 / label h5 1) := by
  have := finite_ray M hM
  exact (isOfFinOrder_of_finite (label h5 0 / label h5 1)).orderOf_pos

/-- P113 (a): the Phase 21 bound, restated as a bound on the order. -/
theorem order_gt (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M) :
    B < orderOf (label h5 0 / label h5 1) := by
  by_contra h
  push Not at h
  have pos := order_pos h5 (nonzero_modulus big)
  have e := (collide_order h5 _).mpr (dvd_refl _)
  exact ray_sep h5 big _ h _ (by rw [map_pow, split 1])
    (fun h' => powers_ne pos.ne' h'.symm) e

/-- P113 (b): at p ≡ 3 mod 4 the order divides (p+1)/4. -/
theorem order_dvd_prime {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    orderOf (label (coprime_five (p := p) (by omega)) 0 / label (coprime_five (by omega)) 1) ∣
      (p + 1) / 4 :=
  (collide_order _ _).mp (prime_collision hp3)

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms collide_order
#print axioms order_gt
#print axioms order_dvd_prime
