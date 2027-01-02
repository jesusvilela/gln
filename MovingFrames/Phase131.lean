import MovingFrames.Phase130

/-! # Phase 131 · The split square law in every ℤ[√d]

If d is a residue mod an odd prime p, Frobenius fixes the image of ℤ[√d]
in any ring of characteristic p, and for ℓ = g·ḡ a unit there,
(ḡ/g)^((p−1)/2) = ℓ^((p−1)/2). With §130 this is the square law at every
odd p ∤ dℓ, for every d. -/

namespace MovingFrames.Sqrtd

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

theorem frob_trivial {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = 1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (x : ℤ√d) : φ x ^ p = φ x := by
  have hodd : p = 2 * (p / 2) + 1 := by
    have : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
    omega
  have hs : φ Zsqrtd.sqrtd ^ p = φ Zsqrtd.sqrtd := by
    have hd' : (d : A) ^ (p / 2) = 1 := by
      have := congrArg (ZMod.castHom (dvd_refl p) A) hd
      rwa [map_pow, map_intCast, map_one] at this
    rw [hodd, pow_succ, pow_mul, ← map_pow, sq, Zsqrtd.dmuld, map_intCast, hd', one_mul]
  obtain ⟨a, b⟩ := x
  rw [Zsqrtd.decompose, map_add, map_mul, add_pow_char, mul_pow, map_intCast, map_intCast,
    intCast_pow_char, intCast_pow_char, hs]

theorem square_law_split_sqrtd {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = 1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (g : ℤ√d) (ℓ : ℤ) (hg : g * star g = ℓ) (hu : IsUnit (φ ℓ)) :
    (φ (star g) * Ring.inverse (φ g)) ^ ((p - 1) / 2) = (φ ℓ) ^ ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have e2 : (p - 1) / 2 = m := by omega
  rw [e2]
  have hL : φ g * φ (star g) = φ ℓ := by rw [← map_mul, hg]
  have gu : IsUnit (φ g) := isUnit_of_mul_isUnit_left (hL ▸ hu)
  have su : IsUnit (φ (star g)) := isUnit_of_mul_isUnit_right (hL ▸ hu)
  -- v^(2m) = 1 and L^(2m) = 1 from Frobenius
  have fix : ∀ y : ℤ√d, IsUnit (φ y) → φ y ^ (2 * m) = 1 := by
    intro y hy
    have h := frob_trivial hd hp2 φ y
    rw [hm, pow_succ] at h
    obtain ⟨w, hw⟩ := hy
    rw [← hw] at h ⊢
    calc (w : A) ^ (2 * m) = (w : A) ^ (2 * m) * w * ↑w⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 1 := by rw [h, Units.mul_inv]
  have hv := fix _ su
  have hl : (φ ℓ) ^ (2 * m) = 1 := by
    have := fix (ℓ : ℤ√d) (by simpa using hu); simpa using this
  obtain ⟨u, hu'⟩ := gu
  rw [← hu'] at hL ⊢
  rw [Ring.inverse_unit]
  -- (v u⁻¹)^m = L^m  ⟸  (v u⁻¹)^m * u^m * v^m = L^m * (u v)^m ... use L = u v
  have key : (φ (star g) * ↑u⁻¹) ^ m * (φ ℓ) ^ m = 1 := by
    rw [← hL, ← mul_pow, show φ (star g) * ↑u⁻¹ * (↑u * φ (star g)) = φ (star g) ^ 2 by
      rw [mul_assoc, ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul, sq],
      ← pow_mul, hv]
  have hLm : (φ ℓ) ^ m * (φ ℓ) ^ m = 1 := by rw [← pow_add, ← two_mul, hl]
  calc (φ (star g) * ↑u⁻¹) ^ m = (φ (star g) * ↑u⁻¹) ^ m * ((φ ℓ) ^ m * (φ ℓ) ^ m) := by
        rw [hLm, mul_one]
    _ = (φ ℓ) ^ m := by rw [← mul_assoc, key, one_mul]

end MovingFrames.Sqrtd

open MovingFrames.Sqrtd
#print axioms frob_trivial
#print axioms square_law_split_sqrtd
