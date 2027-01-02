import MovingFrames.Phase94

/-! # Phase 122 · The split quartic reduction at every split prime

For every prime p ≡ 1 mod 4 with p ≠ ℓ, modulo a prime π above p, with
x = g, y = ḡ and z = y·x⁻¹: z^((p−1)/4) = 1 iff x^((p−1)/2) = ℓ^((p−1)/4).
That is, the fourth-power bit of z is "the quadratic character of g mod π
equals the quartic character of ℓ mod p" (§92, now without 16 ∣ p − 1). -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

theorem quartic_split_all {ℓ : ℕ} [hl : Fact ℓ.Prime] (hpl : p ≠ ℓ) {a b : ℕ}
    (pp : ((p : ℤ) : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩)
    (hπ : Prime (⟨a, b⟩ : GaussianInt)) (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    (Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) (star g) *
        Ring.inverse (Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) g)) ^ ((p - 1) / 4) = 1 ↔
      Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) g ^ (2 * ((p - 1) / 4)) =
        (ℓ : GaussianInt ⧸ Ideal.span {(⟨a, b⟩ : GaussianInt)}) ^ ((p - 1) / 4) := by
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  set R := GaussianInt ⧸ Ideal.span {π}
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have hc : CharP R p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast q, ← Int.cast_natCast (R := GaussianInt),
      pp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have lu : IsUnit (ℓ : R) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) R)]
    exact (IsUnit.mk0 _ lz).map _
  set x := q g
  set y := q (star g)
  set B := (p - 1) / 4
  have xy : x * y = (ℓ : R) := by rw [← map_mul, hg, map_natCast]
  have xu : IsUnit x := isUnit_of_mul_isUnit_left (xy ▸ lu)
  have xk : IsUnit (x ^ B) := xu.pow B
  rw [mul_pow, Ring.inverse_pow, ← xk.unit_spec, Ring.inverse_unit, Units.mul_inv_eq_one,
    IsUnit.unit_spec]
  -- y^B = x^B  iff  x^B y^B = x^(2B)  iff  ℓ^B = x^(2B)
  have key : x ^ B * y ^ B = (ℓ : R) ^ B := by rw [← mul_pow, xy]
  rw [two_mul, pow_add]
  constructor
  · intro h; rw [← key, h]
  · intro h; rw [← key] at h; exact (xk.mul_left_cancel h).symm

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms quartic_split_all
