import MovingFrames.Phase78

/-! Phase 79. The depth bound for every split prime ℓ: with g ḡ = ℓ and an odd prime p ≠ ℓ,
g^B u ≡ ḡ^B mod p for some unit u, where B = (p ∓ 1)/4. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

/-- In a domain where I² = −1, b⁴ = a⁴ makes b a unit multiple of a. -/
theorem fourth_reach {R : Type*} [CommRing R] [IsDomain R] (q : GaussianInt →+* R)
    (I2 : q ⟨0, 1⟩ ^ 2 = -1) {a b : R} (e : b ^ 4 = a ^ 4) :
    ∃ u : GaussianIntˣ, a * q u = b := by
  set I := q ⟨0, 1⟩
  have fac : (b - a) * (b + a) * (b - I * a) * (b + I * a) = 0 := by
    linear_combination e - (b ^ 2 - a ^ 2) * a ^ 2 * I2
  have reach (u : GaussianIntˣ) (hu : q (u : GaussianInt) * a = b) : ∃ u : GaussianIntˣ, a * q u = b :=
    ⟨u, by rw [mul_comm]; exact hu⟩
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

variable {p : ℕ} [hp : Fact p.Prime]

/-- Frobenius at p ≡ 3 mod 4 conjugates every element of ℤ[i]/p. -/
theorem frob_three (hp3 : p % 4 = 3) (g : GaussianInt) :
    (mk (p : ℤ) g) ^ p = mk (p : ℤ) (star g) := by
  have := charP_mod (p := p)
  set M : ℤ := (p : ℤ)
  set I := mk M ⟨0, 1⟩
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have Ip : I ^ p = -I := by
    rw [hk, pow_add, pow_mul, show I ^ 4 = (I ^ 2) ^ 2 by ring, I2]
    rw [show I ^ 3 = I ^ 2 * I by ring, I2]; ring
  have cast (c : ℤ) : ((c : Q M)) ^ p = c := by
    have h := ZMod.pow_card (c : ZMod p)
    have := congrArg (ZMod.castHom (dvd_refl p) (Q M)) h
    rwa [map_pow, map_intCast] at this
  have eg : g = (g.re : GaussianInt) + (g.im : GaussianInt) * ⟨0, 1⟩ := by
    ext <;> simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  have es : star g = (g.re : GaussianInt) - (g.im : GaussianInt) * ⟨0, 1⟩ := by
    ext <;> simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  conv_lhs => rw [eg]
  conv_rhs => rw [es]
  simp only [map_add, map_sub, map_mul, map_intCast]
  rw [add_pow_char, mul_pow, cast, cast, Ip]
  ring

/-- P138, p ≡ 3 mod 4. -/
theorem gen_bound_three (hp3 : p % 4 = 3) (g : GaussianInt) :
    ∃ u : GaussianIntˣ, ((p : ℤ) : GaussianInt) ∣ g ^ ((p + 1) / 4) * u - star g ^ ((p + 1) / 4) := by
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  set M : ℤ := (p : ℤ)
  have I2 : mk M ⟨0, 1⟩ ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have e : (mk M (star g ^ ((p + 1) / 4))) ^ 4 = (mk M (g ^ ((p + 1) / 4))) ^ 4 := by
    rw [map_pow, map_pow, ← pow_mul, ← pow_mul, show (p + 1) / 4 * 4 = p + 1 by omega,
      pow_succ, pow_succ, frob_three hp3, frob_three hp3, star_star, mul_comm]
  obtain ⟨u, hu⟩ := fourth_reach (mk M) I2 e
  exact ⟨u, by rw [← mk_eq_iff_dvd, map_mul]; exact hu⟩

/-- P138, p ≡ 1 mod 4. -/
theorem gen_bound_one {ℓ : ℕ} [hl : Fact ℓ.Prime] (hp1 : p % 4 = 1) (hpl : p ≠ ℓ)
    (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    ∃ u : GaussianIntˣ, ((p : ℤ) : GaussianInt) ∣ g ^ ((p - 1) / 4) * u - star g ^ ((p - 1) / 4) := by
  obtain ⟨a, b, hab, hπ, pp, hπ', nπ⟩ := pi_setup (p := p) hp1
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  set R := GaussianInt ⧸ Ideal.span {π}
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have hc : CharP R p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast q, ← Int.cast_natCast (R := GaussianInt),
      pp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have inj := (ZMod.castHom (dvd_refl p) R).injective
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have l0 : (ℓ : R) ≠ 0 := by
    intro h; apply lz; apply inj; rw [map_natCast, map_zero]; exact h
  have XY : q g * q (star g) = (ℓ : R) := by rw [← map_mul, hg, map_natCast]
  have hX : q g ≠ 0 := by intro h; rw [h, zero_mul] at XY; exact l0 XY.symm
  have hY : q (star g) ≠ 0 := by intro h; rw [h, mul_zero] at XY; exact l0 XY.symm
  have fermat (x : R) (hx : x ≠ 0) : x ^ (p - 1) = 1 := by
    have e := frob_fix hp1 x
    rw [show p = (p - 1) + 1 by omega, pow_succ] at e
    exact mul_left_cancel₀ hx (by rw [mul_comm] at e; rw [e, mul_one])
  have I2 : q ⟨0, 1⟩ ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have e : (q (star g ^ ((p - 1) / 4))) ^ 4 = (q (g ^ ((p - 1) / 4))) ^ 4 := by
    rw [map_pow, map_pow, ← pow_mul, ← pow_mul, show (p - 1) / 4 * 4 = p - 1 by omega,
      fermat _ hX, fermat _ hY]
  obtain ⟨u, hu⟩ := fourth_reach q I2 e
  refine ⟨u, lift_pi_gen hp1 hab pp hπ' nπ u _ (conj_rel g _ u) ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul]
  exact hu

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms fourth_reach
#print axioms gen_bound_three
#print axioms gen_bound_one
