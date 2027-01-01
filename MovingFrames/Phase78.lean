import MovingFrames.Phase76

/-! Phase 78. The square law for every split prime ℓ ≡ 1 mod 4: for g with g ḡ = ℓ and a prime
p ≡ 7 mod 8, g^j u ≡ ḡ^j mod p for some unit u at j = (p+1)/8 iff ℓ is a square mod p. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

/-- QR for a prime ℓ ≡ 1 mod 4. -/
theorem split_square_iff {ℓ : ℕ} [hl : Fact ℓ.Prime] (hl1 : ℓ % 4 = 1) (h2 : p ≠ 2) :
    IsSquare ((ℓ : ℕ) : ZMod p) ↔ IsSquare ((p : ℕ) : ZMod ℓ) :=
  (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := ℓ) (q := p) hl1 h2).symm

/-- P136. -/
theorem gen_square_law_seven {ℓ : ℕ} [hl : Fact ℓ.Prime] (hp8 : p % 8 = 7) (hpl : p ≠ ℓ)
    (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    (∃ u : GaussianIntˣ, ((p : ℤ) : GaussianInt) ∣ g ^ ((p + 1) / 8) * u - star g ^ ((p + 1) / 8)) ↔
      IsSquare ((ℓ : ℕ) : ZMod p) := by
  have hp3 : p % 4 = 3 := by omega
  have := charP_mod (p := p)
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  obtain ⟨m, hm⟩ : ∃ m, p = 8 * m + 7 := ⟨p / 8, by omega⟩
  have hj : (p + 1) / 8 = m + 1 := by omega
  rw [hj]
  set M : ℤ := (p : ℤ) with hM
  set x := mk M g
  set y := mk M (star g)
  set I := mk M ⟨0, 1⟩
  have xy : x * y = (ℓ : Q M) := by rw [← map_mul, hg, map_natCast]
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have Ip : I ^ p = -I := by
    rw [hm, pow_add, pow_mul, show I ^ 8 = ((I ^ 2) ^ 2) ^ 2 by ring, I2]
    rw [show I ^ 7 = (I ^ 2) ^ 3 * I by ring, I2]; ring
  have cast (c : ℤ) : ((c : Q M)) ^ p = c := by
    have h := ZMod.pow_card (c : ZMod p)
    have := congrArg (ZMod.castHom (dvd_refl p) (Q M)) h
    rwa [map_pow, map_intCast] at this
  have f1 : x ^ p = y := by
    have eg : g = (g.re : GaussianInt) + (g.im : GaussianInt) * ⟨0, 1⟩ := by
      ext <;> simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
    have es : star g = (g.re : GaussianInt) - (g.im : GaussianInt) * ⟨0, 1⟩ := by
      ext <;> simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
    rw [show x = mk M g by rfl, show y = mk M (star g) by rfl]
    conv_lhs => rw [eg]
    conv_rhs => rw [es]
    simp only [map_add, map_sub, map_mul, map_intCast]
    rw [add_pow_char, mul_pow, cast, cast, Ip]
    ring
  -- ℓ is nonzero in Q M
  have inj := (ZMod.castHom (dvd_refl p) (Q M)).injective
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have l0 : (ℓ : Q M) ≠ 0 := by
    intro h
    apply lz
    apply inj
    rw [map_natCast, map_zero]; exact h
  have x0 : x ≠ 0 := by intro h; rw [h, zero_mul] at xy; exact l0 xy.symm
  -- step 1: collision ⇔ y^(4j) = x^(4j)
  have step1 : (∃ u : GaussianIntˣ, ((M : ℤ) : GaussianInt) ∣ g ^ (m + 1) * u - star g ^ (m + 1)) ↔
      y ^ (4 * (m + 1)) = x ^ (4 * (m + 1)) := by
    have conv (u : GaussianIntˣ) : ((M : ℤ) : GaussianInt) ∣ g ^ (m + 1) * u - star g ^ (m + 1) ↔
        x ^ (m + 1) * mk M u = y ^ (m + 1) := by
      rw [← mk_eq_iff_dvd, map_mul, map_pow, map_pow]
    simp only [conv]
    constructor
    · rintro ⟨u, hu⟩
      rw [show 4 * (m + 1) = (m + 1) * 4 by ring, pow_mul, pow_mul, ← hu, mul_pow,
        ← map_pow (mk M) (u : GaussianInt), unit_pow_four, map_one, mul_one]
    · intro e
      have fac : (y ^ (m + 1) - x ^ (m + 1)) * (y ^ (m + 1) + x ^ (m + 1)) *
          (y ^ (m + 1) - I * x ^ (m + 1)) * (y ^ (m + 1) + I * x ^ (m + 1)) = 0 := by
        have : y ^ (4 * (m + 1)) = (y ^ (m + 1)) ^ 4 := by ring
        have : x ^ (4 * (m + 1)) = (x ^ (m + 1)) ^ 4 := by ring
        linear_combination e - ((y ^ (m + 1)) ^ 2 - (x ^ (m + 1)) ^ 2) * (x ^ (m + 1)) ^ 2 * I2
      have reach (u : GaussianIntˣ) (hu : mk M (u : GaussianInt) * x ^ (m + 1) = y ^ (m + 1)) :
          ∃ u : GaussianIntˣ, x ^ (m + 1) * mk M u = y ^ (m + 1) := ⟨u, by rw [mul_comm]; exact hu⟩
      rcases mul_eq_zero.mp fac with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact reach 1 (by rw [Units.val_one, map_one, one_mul]; exact (sub_eq_zero.mp h).symm)
          · exact reach (-1) (by
              rw [Units.val_neg, Units.val_one, map_neg, map_one]; linear_combination -h)
        · exact reach unitI (by
            rw [show ((unitI : GaussianIntˣ) : GaussianInt) = ⟨0, 1⟩ by rfl]; linear_combination -h)
      · exact reach unitI⁻¹ (by
          rw [show ((unitI⁻¹ : GaussianIntˣ) : GaussianInt) = -⟨0, 1⟩ by decide, map_neg]
          linear_combination -h)
  -- step 2: ⇔ ℓ^(p/2) = 1
  have step2 : y ^ (4 * (m + 1)) = x ^ (4 * (m + 1)) ↔ (ℓ : Q M) ^ (p / 2) = 1 := by
    have hp2 : p / 2 = 4 * m + 3 := by omega
    have key : x ^ (4 * (m + 1)) * y ^ (4 * (m + 1)) = (ℓ : Q M) * (ℓ : Q M) ^ (p / 2) := by
      rw [← mul_pow, xy, hp2]; ring
    have key2 : x ^ (4 * (m + 1)) * x ^ (4 * (m + 1)) = (ℓ : Q M) := by
      rw [← pow_add, show 4 * (m + 1) + 4 * (m + 1) = p + 1 by omega, pow_succ, f1, mul_comm, xy]
    constructor
    · intro e
      rw [e, key2] at key
      exact mul_left_cancel₀ l0 (key.symm.trans (mul_one _).symm)
    · intro e
      rw [e, mul_one, ← key2] at key
      exact mul_left_cancel₀ (pow_ne_zero _ x0) key
  have step3 : (ℓ : Q M) ^ (p / 2) = 1 ↔ ((ℓ : ℕ) : ZMod p) ^ (p / 2) = 1 := by
    rw [← inj.eq_iff, map_pow, map_one, map_natCast]
  rw [step1, step2, step3, ← ZMod.euler_criterion]
  exact lz

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms split_square_iff
#print axioms gen_square_law_seven
