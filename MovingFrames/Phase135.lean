import MovingFrames.Phase131

/-! # Phase 135 · The unit's square class in ℤ[√d]

At an inert prime, φ(x)^(p+1) = φ(x·x̄). So a unit ε of norm −1 has
(ε²)^((p+1)/2) = −1: ε² is a non-square in the norm-one group. At a split
prime, (ε²)^((p−1)/2) = ε^(p−1) = 1. This is the exact step of §134. -/

namespace MovingFrames.Sqrtd

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

theorem pow_succ_norm_inert {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = -1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (x : ℤ√d) : φ x ^ (p + 1) = φ (x * star x) := by
  rw [map_mul, frob_star hd hp2, pow_succ, mul_comm]

theorem unit_sq_inert {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = -1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (x : ℤ√d) (hx : x * star x = -1) :
    (φ x ^ 2) ^ ((p + 1) / 2) = -1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  rw [← pow_mul, show 2 * ((p + 1) / 2) = p + 1 by omega, pow_succ_norm_inert hd hp2, hx,
    map_neg, map_one]

theorem unit_sq_split {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = 1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (x : ℤ√d) (hu : IsUnit (φ x)) :
    (φ x ^ 2) ^ ((p - 1) / 2) = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have h := frob_trivial hd hp2 φ x
  rw [← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
  obtain ⟨w, hw⟩ := hu
  rw [← hw] at h ⊢
  have e : p = (p - 1) + 1 := by omega
  rw [e, pow_succ] at h
  calc (w : A) ^ (p - 1) = (w : A) ^ (p - 1) * w * ↑w⁻¹ := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 1 := by rw [h, Units.mul_inv]

end MovingFrames.Sqrtd

open MovingFrames.Sqrtd
#print axioms pow_succ_norm_inert
#print axioms unit_sq_inert
#print axioms unit_sq_split
