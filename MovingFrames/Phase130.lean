import Mathlib

/-! # Phase 130 · The inert square law in every ℤ[√d]

If d is a non-residue mod an odd prime p, then Frobenius is conjugation on
the image of ℤ[√d] in any ring of characteristic p. Hence, for ℓ = g·ḡ,
(ḡ/g)^((p+1)/2) = ℓ^((p−1)/2): the square law at inert primes, for every d. -/

namespace MovingFrames.Sqrtd

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

theorem intCast_pow_char (n : ℤ) : (n : A) ^ p = n := by
  have h := ZMod.pow_card (n : ZMod p)
  have := congrArg (ZMod.castHom (dvd_refl p) A) h
  rwa [map_pow, map_intCast] at this

theorem frob_star {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = -1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (x : ℤ√d) : φ (star x) = φ x ^ p := by
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.out.eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
    omega
  have hs : φ Zsqrtd.sqrtd ^ p = - φ Zsqrtd.sqrtd := by
    have hd' : (d : A) ^ (p / 2) = -1 := by
      have := congrArg (ZMod.castHom (dvd_refl p) A) hd
      simpa using this
    rw [hodd, pow_succ, pow_mul, ← map_pow, sq, Zsqrtd.dmuld, map_intCast, hd']
    ring
  obtain ⟨a, b⟩ := x
  rw [Zsqrtd.star_mk, Zsqrtd.decompose, Zsqrtd.decompose (x := a), map_add, map_add, map_mul,
    map_mul, add_pow_char, mul_pow, map_intCast, map_intCast, map_intCast, intCast_pow_char,
    intCast_pow_char, hs, Int.cast_neg]
  ring

theorem square_law_inert_sqrtd {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = -1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (g : ℤ√d) (ℓ : ℤ) (hg : g * star g = ℓ) (hu : IsUnit (φ g)) :
    (φ (star g) * Ring.inverse (φ g)) ^ ((p + 1) / 2) = (φ ℓ) ^ ((p - 1) / 2) := by
  have hy : φ (star g) = φ g ^ p := frob_star hd hp2 φ g
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have e1 : (p + 1) / 2 = m + 1 := by omega
  have e2 : (p - 1) / 2 = m := by omega
  rw [e1, e2, hy, ← hg, map_mul, hy]
  obtain ⟨u, hu'⟩ := hu
  rw [← hu', Ring.inverse_unit, hm]
  have key : (u : A) ^ (2 * m + 1) * ↑u⁻¹ = (u : A) ^ (2 * m) := by
    rw [pow_succ, mul_assoc, Units.mul_inv, mul_one]
  rw [key, ← pow_mul, show (u : A) * (u : A) ^ (2 * m + 1) = (u : A) ^ (2 * m + 2) by ring,
    ← pow_mul]
  congr 1
  ring

end MovingFrames.Sqrtd

open MovingFrames.Sqrtd
#print axioms frob_star
#print axioms square_law_inert_sqrtd
