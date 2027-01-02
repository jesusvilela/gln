import MovingFrames.Phase94

/-! # Phase 121 · The inert quartic reduction at every inert prime

Phase 94 reduced the fourth-power bit to a quartic character of g only for
p ≡ 15 mod 16. For every prime p ≡ 3 mod 4 with p ≠ ℓ, and z = ḡ·g⁻¹ mod p,
z^((p+1)/4) = 1 iff g^((p²−1)/4) = 1 in ℤ[i]/p ≅ F_{p²}. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

theorem quartic_inert_all {ℓ : ℕ} [hl : Fact ℓ.Prime] (hp3 : p % 4 = 3) (hpl : p ≠ ℓ)
    (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    (mk (p : ℤ) (star g) * Ring.inverse (mk (p : ℤ) g)) ^ ((p + 1) / 4) = 1 ↔
      mk (p : ℤ) g ^ ((p ^ 2 - 1) / 4) = 1 := by
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have := charP_mod (p := p)
  set M : ℤ := (p : ℤ)
  set x := mk M g
  set y := mk M (star g)
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have lu : IsUnit (ℓ : Q M) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) (Q M))]
    exact (IsUnit.mk0 _ lz).map _
  have xy : x * y = (ℓ : Q M) := by rw [← map_mul, hg, map_natCast]
  have xu : IsUnit x := isUnit_of_mul_isUnit_left (xy ▸ lu)
  have x0 : x ≠ 0 := xu.ne_zero
  have yx : y = x ^ p := (frob_three hp3 g).symm
  set B := (p + 1) / 4
  have xk : IsUnit (x ^ B) := xu.pow B
  rw [mul_pow, Ring.inverse_pow, ← xk.unit_spec, Ring.inverse_unit, Units.mul_inv_eq_one,
    IsUnit.unit_spec, yx, ← pow_mul, mul_comm, pow_mul,
    pow_eq_self_iff (pow_ne_zero _ x0) hp.out.one_le, ← pow_mul]
  congr! 2
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  subst hm
  have h1 : (4 * m + 3 + 1) / 4 = m + 1 := by omega
  have h2 : (4 * m + 3) ^ 2 - 1 = 4 * ((m + 1) * (4 * m + 3 - 1)) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith), show 4 * m + 3 - 1 = 4 * m + 2 by omega]; ring
  rw [show B = m + 1 from h1, h2, Nat.mul_div_cancel_left _ (by norm_num)]

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms quartic_inert_all
