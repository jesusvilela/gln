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

/-- Phase 74's lifting step, for any D with D = −u D̄. -/
theorem lift_pi_gen (hp1 : p % 4 = 1) {a b : ℕ} (hab : a ^ 2 + b ^ 2 = p)
    (pp : ((p : ℤ) : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩)
    (hπ' : Prime (star (⟨a, b⟩ : GaussianInt))) (nπ : (⟨a, b⟩ : GaussianInt).norm = p)
    (u : GaussianIntˣ) (D : GaussianInt) (e : D = -((u : GaussianInt) * star D))
    (hu : (⟨a, b⟩ : GaussianInt) ∣ D) :
    ((p : ℤ) : GaussianInt) ∣ D := by
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have nstar : (star π).norm = π.norm := by simp [Zsqrtd.norm_def]
  have hs : star π ∣ D := by
    obtain ⟨c, hc⟩ := hu
    have h1 : star π ∣ star D := ⟨star c, by rw [← star_mul', ← hc]⟩
    rw [e]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right h1 _)
  have hpD : ((p : ℤ) : GaussianInt) ∣ D := by
    obtain ⟨c, hc⟩ := hu
    rw [hc] at hs
    rcases hπ'.dvd_or_dvd hs with h | h
    · exfalso
      obtain ⟨e, he⟩ := h
      have ne := congrArg Zsqrtd.norm he
      rw [Zsqrtd.norm_mul, nstar] at ne
      have e1 : e.norm = 1 := by
        have : π.norm ≠ 0 := by rw [nπ]; exact_mod_cast hp.out.ne_zero
        exact (mul_eq_left₀ this).mp ne.symm
      obtain ⟨v, rfl⟩ := ((Zsqrtd.norm_eq_one_iff' (by norm_num) e).mp e1)
      have p2 := hp.out.two_le
      rcases unit_cases v with ev | ev | ev | ev <;> rw [ev] at he <;>
        have hre := congrArg Zsqrtd.re he <;> have him := congrArg Zsqrtd.im he <;>
        simp [hπdef, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
      · have b0 : b = 0 := by omega
        subst b0
        rcases hp.out.eq_one_or_self_of_dvd a ⟨a, by rw [← hab]; ring⟩ with h | h
        · subst h; omega
        · rw [h] at hab; nlinarith
      · have a0 : a = 0 := by omega
        subst a0
        rcases hp.out.eq_one_or_self_of_dvd b ⟨b, by rw [← hab]; ring⟩ with h | h
        · subst h; omega
        · rw [h] at hab; nlinarith
      · have ab : a = b := by omega
        subst ab
        have : p = 2 * a ^ 2 := by omega
        omega
      · have : a = 0 ∧ b = 0 := by omega
        obtain ⟨rfl, rfl⟩ := this
        omega
    · obtain ⟨e, rfl⟩ := h
      exact ⟨e, by rw [hc, pp]; ring⟩
  exact hpD

theorem conj_rel (g : GaussianInt) (m : ℕ) (u : GaussianIntˣ) :
    g ^ m * u - star g ^ m = -((u : GaussianInt) * star (g ^ m * u - star g ^ m)) := by
  have us := mul_star_unit u
  rw [star_sub, star_mul', star_pow, star_pow, star_star]
  linear_combination (star g ^ m) * us

/-- P137. -/
theorem gen_square_law_one {ℓ : ℕ} [hl : Fact ℓ.Prime] (hp8 : p % 8 = 1) (hpl : p ≠ ℓ)
    (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    (∃ u : GaussianIntˣ, ((p : ℤ) : GaussianInt) ∣ g ^ ((p - 1) / 8) * u - star g ^ ((p - 1) / 8)) ↔
      IsSquare ((ℓ : ℕ) : ZMod p) := by
  have hp1 : p % 4 = 1 := by omega
  obtain ⟨a, b, hab, hπ, pp, hπ', nπ⟩ := pi_setup (p := p) hp1
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  obtain ⟨m, hm⟩ : ∃ m, p = 8 * m + 1 := ⟨p / 8, by omega⟩
  have hj : (p - 1) / 8 = m := by omega
  rw [hj]
  have step0 : (∃ u : GaussianIntˣ, ((p : ℤ) : GaussianInt) ∣ g ^ m * u - star g ^ m) ↔
      ∃ u : GaussianIntˣ, π ∣ g ^ m * u - star g ^ m := by
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u, (Dvd.intro _ pp.symm).trans hu⟩
    · rintro ⟨u, hu⟩; exact ⟨u, lift_pi_gen hp1 hab pp hπ' nπ u _ (conj_rel g m u) hu⟩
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
    intro h
    apply lz
    apply inj
    rw [map_natCast, map_zero]; exact h
  set X := q g
  set Y := q (star g)
  have XY : X * Y = (ℓ : R) := by rw [← map_mul, hg, map_natCast]
  have hX : X ≠ 0 := by intro h; rw [h, zero_mul] at XY; exact l0 XY.symm
  have fermat (x : R) (hx : x ≠ 0) : x ^ (p - 1) = 1 := by
    have e := frob_fix hp1 x
    rw [show p = (p - 1) + 1 by omega, pow_succ] at e
    exact mul_left_cancel₀ hx (by rw [mul_comm] at e; rw [e, mul_one])
  set I := q ⟨0, 1⟩
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have X8 : X ^ (4 * m) * X ^ (4 * m) = 1 := by
    rw [← pow_add, show 4 * m + 4 * m = p - 1 by omega]; exact fermat X hX
  have step1 : (∃ u : GaussianIntˣ, π ∣ g ^ m * u - star g ^ m) ↔ Y ^ (4 * m) = X ^ (4 * m) := by
    have conv (u : GaussianIntˣ) : π ∣ g ^ m * u - star g ^ m ↔ X ^ m * q u = Y ^ m := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, map_pow, map_pow]
    simp only [conv]
    constructor
    · rintro ⟨u, hu⟩
      rw [show 4 * m = m * 4 by ring, pow_mul, pow_mul, ← hu, mul_pow, ← map_pow (q) (u : GaussianInt),
        unit_pow_four, map_one, mul_one]
    · intro e
      have fac : (Y ^ m - X ^ m) * (Y ^ m + X ^ m) * (Y ^ m - I * X ^ m) * (Y ^ m + I * X ^ m) = 0 := by
        have : Y ^ (4 * m) = (Y ^ m) ^ 4 := by ring
        have : X ^ (4 * m) = (X ^ m) ^ 4 := by ring
        linear_combination e - ((Y ^ m) ^ 2 - (X ^ m) ^ 2) * (X ^ m) ^ 2 * I2
      have reach (u : GaussianIntˣ) (hu : q (u : GaussianInt) * X ^ m = Y ^ m) :
          ∃ u : GaussianIntˣ, X ^ m * q u = Y ^ m := ⟨u, by rw [mul_comm]; exact hu⟩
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
  have step2 : Y ^ (4 * m) = X ^ (4 * m) ↔ (ℓ : R) ^ (p / 2) = 1 := by
    have hp2 : p / 2 = 4 * m := by omega
    have key : X ^ (4 * m) * Y ^ (4 * m) = (ℓ : R) ^ (p / 2) := by rw [← mul_pow, XY, hp2]
    constructor
    · intro e; rw [← key, e, X8]
    · intro e
      rw [e, ← X8] at key
      exact mul_left_cancel₀ (pow_ne_zero _ hX) key
  have step3 : (ℓ : R) ^ (p / 2) = 1 ↔ ((ℓ : ℕ) : ZMod p) ^ (p / 2) = 1 := by
    rw [← inj.eq_iff, map_pow, map_one, map_natCast]
  rw [step0, step1, step2, step3, ← ZMod.euler_criterion]
  exact lz

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms split_square_iff
#print axioms gen_square_law_seven
#print axioms gen_square_law_one
