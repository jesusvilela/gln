import MovingFrames.Phase85

/-! Phase 94. The inert quartic reduction: at p ≡ 15 mod 16, g and ḡ collide mod p at depth
(p+1)/16 iff g^((p²−1)/4) ≡ 1 mod p. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

/-- In a domain quotient where I² = −1: a collision at depth j iff y^(4j) = x^(4j). -/
theorem coll_iff_pow_four {R : Type*} [CommRing R] [IsDomain R] (q : GaussianInt →+* R)
    (I2 : q ⟨0, 1⟩ ^ 2 = -1) (g : GaussianInt) (j : ℕ) :
    (∃ u : GaussianIntˣ, q (g ^ j * u) = q (star g ^ j)) ↔
      q (star g) ^ (4 * j) = q g ^ (4 * j) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [map_mul, map_pow, map_pow] at hu
    rw [mul_comm 4 j, pow_mul, pow_mul, ← hu, mul_pow, ← map_pow q (u : GaussianInt) 4, unit_pow_four, map_one, mul_one]
  · intro h
    have e : (q (star g ^ j)) ^ 4 = (q (g ^ j)) ^ 4 := by
      rw [map_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm j 4, h]
    obtain ⟨u, hu⟩ := fourth_reach q I2 e
    exact ⟨u, by rw [map_mul]; exact hu⟩

theorem pow_eq_self_iff {R : Type*} [CommRing R] [IsDomain R] {w : R} (w0 : w ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) : w ^ n = w ↔ w ^ (n - 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  constructor
  · intro h; exact mul_right_cancel₀ w0 (by rw [one_mul]; exact h)
  · intro h; rw [h, one_mul]

/-- P159. -/
theorem quartic_inert {ℓ : ℕ} [hl : Fact ℓ.Prime] (hp16 : p % 16 = 15) (hpl : p ≠ ℓ)
    (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    Coll g ((p : ℤ) : GaussianInt) ((p + 1) / 16) ↔
      mk (p : ℤ) g ^ ((p ^ 2 - 1) / 4) = 1 := by
  have hp3 : p % 4 = 3 := by omega
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have := charP_mod (p := p)
  set M : ℤ := (p : ℤ)
  set x := mk M g
  have I2 : mk M ⟨0, 1⟩ ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have inj := (ZMod.castHom (dvd_refl p) (Q M)).injective
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have l0 : (ℓ : Q M) ≠ 0 := by
    intro h; apply lz; apply inj; rw [map_natCast, map_zero]; exact h
  have xy : x * mk M (star g) = (ℓ : Q M) := by rw [← map_mul, hg, map_natCast]
  have x0 : x ≠ 0 := by intro h; rw [h, zero_mul] at xy; exact l0 xy.symm
  have conv : Coll g M ((p + 1) / 16) ↔
      ∃ u : GaussianIntˣ, mk M (g ^ ((p + 1) / 16) * u) = mk M (star g ^ ((p + 1) / 16)) := by
    unfold Coll
    simp only [mk_eq_iff_dvd]
  rw [conv, coll_iff_pow_four (mk M) I2 g, ← frob_three hp3 g]
  obtain ⟨m, hm⟩ : ∃ m, p = 16 * m + 15 := ⟨p / 16, by omega⟩
  have e1 : 4 * ((p + 1) / 16) = 4 * m + 4 := by omega
  have e2 : (p ^ 2 - 1) / 4 = (4 * m + 4) * (p - 1) := by
    rw [hm]
    have : (16 * m + 15) ^ 2 - 1 = 4 * ((4 * m + 4) * (16 * m + 15 - 1)) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      rw [show 16 * m + 15 - 1 = 16 * m + 14 by omega]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e1, e2, ← pow_mul, pow_mul]
  show (x ^ p) ^ (4 * m + 4) = x ^ (4 * m + 4) ↔ x ^ ((4 * m + 4) * (p - 1)) = 1
  rw [← pow_mul, mul_comm p (4 * m + 4), pow_mul, pow_mul]
  exact pow_eq_self_iff (pow_ne_zero _ x0) hp.out.one_le

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms coll_iff_pow_four
#print axioms quartic_inert
