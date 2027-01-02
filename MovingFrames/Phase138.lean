import MovingFrames.Phase135

/-! # Phase 138 · Why the 2-density is 1/4

For a norm-one u, ū = (1+ū)/(1+u), so the square law with g = 1+u,
ℓ = N(1+u) = 2 + 2·re u gives ū^((p∓1)/2) = (2 + tr u)^((p−1)/2). The
square class of u in the norm-one group is the Legendre symbol
((2 + tr u)/p). -/

namespace MovingFrames.Sqrtd

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

theorem one_add_norm {d : ℤ} (u : ℤ√d) (hu : u * star u = 1) :
    (1 + u) * star (1 + u) = ((2 + 2 * u.re : ℤ) : ℤ√d) := by
  have hs : u + star u = ((2 * u.re : ℤ) : ℤ√d) := by
    ext <;> simp [two_mul]
  rw [star_add, star_one, add_mul, one_mul, mul_add, mul_one, hu, Int.cast_add, ← hs,
    Int.cast_ofNat]
  ring

theorem star_one_add {d : ℤ} (u : ℤ√d) (hu : u * star u = 1) :
    star (1 + u) = (1 + u) * star u := by
  rw [star_add, star_one, add_mul, one_mul, hu, add_comm]

theorem ratio_eq_star {d : ℤ} (φ : ℤ√d →+* A) (u : ℤ√d) (hu : u * star u = 1)
    (hg : IsUnit (φ (1 + u))) : φ (star (1 + u)) * Ring.inverse (φ (1 + u)) = φ (star u) := by
  obtain ⟨w, hw⟩ := hg
  rw [star_one_add u hu, map_mul, ← hw, Ring.inverse_unit, mul_comm (w : A), mul_assoc,
    Units.mul_inv, mul_one]

theorem unit_sq_class_split {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = 1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (u : ℤ√d) (hu : u * star u = 1) (hl : IsUnit (φ ((2 + 2 * u.re : ℤ) : ℤ√d))) :
    φ (star u) ^ ((p - 1) / 2) = φ ((2 + 2 * u.re : ℤ) : ℤ√d) ^ ((p - 1) / 2) := by
  have hL := one_add_norm u hu
  have hg : IsUnit (φ (1 + u)) := by
    have : φ (1 + u) * φ (star (1 + u)) = φ ((2 + 2 * u.re : ℤ) : ℤ√d) := by rw [← map_mul, hL]
    exact isUnit_of_mul_isUnit_left (this ▸ hl)
  rw [← ratio_eq_star φ u hu hg]
  exact square_law_split_sqrtd hd hp2 φ (1 + u) _ hL hl

theorem unit_sq_class_inert {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = -1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (u : ℤ√d) (hu : u * star u = 1) (hl : IsUnit (φ ((2 + 2 * u.re : ℤ) : ℤ√d))) :
    φ (star u) ^ ((p + 1) / 2) = φ ((2 + 2 * u.re : ℤ) : ℤ√d) ^ ((p - 1) / 2) := by
  have hL := one_add_norm u hu
  have hg : IsUnit (φ (1 + u)) := by
    have : φ (1 + u) * φ (star (1 + u)) = φ ((2 + 2 * u.re : ℤ) : ℤ√d) := by rw [← map_mul, hL]
    exact isUnit_of_mul_isUnit_left (this ▸ hl)
  rw [← ratio_eq_star φ u hu hg]
  exact square_law_inert_sqrtd hd hp2 φ (1 + u) _ hL hg

end MovingFrames.Sqrtd

open MovingFrames.Sqrtd
#print axioms unit_sq_class_split
#print axioms unit_sq_class_inert
