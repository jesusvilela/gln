import MovingFrames.Phase131

/-! # Phase 132 · The square law for ℤ[ω] via ℤ[√−3]

For g = a + bω, h = 2g = (2a − b) + b√−3 ∈ ℤ[√−3] has h̄/h = ḡ/g and
h·h̄ = 4ℓ. Since 4 is a square, the square law of §130–§131 for d = −3
gives the square law for ℤ[ω] at every odd p ∤ 3ℓ. -/

namespace MovingFrames.Sqrtd

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

theorem two_unit (hp2 : p ≠ 2) : IsUnit ((2 : ℤ) : A) := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  have := (IsUnit.mk0 _ h2).map (ZMod.castHom (dvd_refl p) A)
  rwa [map_intCast] at this

theorem four_mul_pow (hp2 : p ≠ 2) (ℓ : ℤ) :
    ((4 * ℓ : ℤ) : A) ^ ((p - 1) / 2) = (ℓ : A) ^ ((p - 1) / 2) := by
  have hu := two_unit (A := A) hp2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have e2 : (p - 1) / 2 = m := by omega
  have h2p : ((2 : ℤ) : A) ^ (2 * m) = 1 := by
    have h := intCast_pow_char (A := A) (p := p) 2
    rw [hm, pow_succ] at h
    obtain ⟨w, hw⟩ := hu
    rw [← hw] at h ⊢
    calc (w : A) ^ (2 * m) = (w : A) ^ (2 * m) * w * ↑w⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 1 := by rw [h, Units.mul_inv]
  rw [e2, show (4 * ℓ : ℤ) = 2 ^ 2 * ℓ by ring, Int.cast_mul, Int.cast_pow, mul_pow, ← pow_mul, h2p,
    one_mul]

theorem square_law_eisenstein_split (hd : ((-3 : ℤ) : ZMod p) ^ (p / 2) = 1) (hp2 : p ≠ 2)
    (φ : ℤ√(-3) →+* A) (h : ℤ√(-3)) (ℓ : ℤ) (hh : h * star h = (4 * ℓ : ℤ))
    (hu : IsUnit (φ ℓ)) :
    (φ (star h) * Ring.inverse (φ h)) ^ ((p - 1) / 2) = (φ ℓ) ^ ((p - 1) / 2) := by
  have hu4 : IsUnit (φ ((4 * ℓ : ℤ) : ℤ√(-3))) := by
    rw [map_intCast, Int.cast_mul, show ((4 : ℤ) : A) = ((2 : ℤ) : A) * ((2 : ℤ) : A) by push_cast; ring]
    rw [map_intCast] at hu
    exact ((two_unit hp2).mul (two_unit hp2)).mul hu
  rw [square_law_split_sqrtd hd hp2 φ h (4 * ℓ) hh hu4, map_intCast, map_intCast,
    four_mul_pow hp2]

theorem square_law_eisenstein_inert (hd : ((-3 : ℤ) : ZMod p) ^ (p / 2) = -1) (hp2 : p ≠ 2)
    (φ : ℤ√(-3) →+* A) (h : ℤ√(-3)) (ℓ : ℤ) (hh : h * star h = (4 * ℓ : ℤ))
    (hu : IsUnit (φ h)) :
    (φ (star h) * Ring.inverse (φ h)) ^ ((p + 1) / 2) = (φ ℓ) ^ ((p - 1) / 2) := by
  rw [square_law_inert_sqrtd hd hp2 φ h (4 * ℓ) hh hu, map_intCast, map_intCast, four_mul_pow hp2]

end MovingFrames.Sqrtd

open MovingFrames.Sqrtd
#print axioms four_mul_pow
#print axioms square_law_eisenstein_split
#print axioms square_law_eisenstein_inert
