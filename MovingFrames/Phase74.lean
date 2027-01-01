import MovingFrames.Phase72
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Phase 74. The square law at p ≡ 7 mod 8: r(p) divides (p+1)/8 iff p ≡ ±1 mod 5.
In the domain ℤ[i]/p put x = 2+i, y = 2−i, j = (p+1)/8. A collision at depth j is y^(4j) = x^(4j);
multiplying by x^(4j) and using x^p = y, xy = 5 turns this into 5^(p/2) = 1, and Euler's criterion
with quadratic reciprocity for 5 finishes. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

/-- 5 is a square mod p (p ≠ 2, 5) iff p ≡ ±1 mod 5. -/
theorem five_square_iff (h2 : p ≠ 2) (h5 : p ≠ 5) :
    IsSquare ((5 : ℕ) : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) h2,
    ← ZMod.natCast_mod p 5]
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h0 : p % 5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp.out).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  generalize p % 5 = r at hlt h0 ⊢
  interval_cases r <;> first | (exact absurd rfl h0) | (clear h0 hlt; decide +revert)

/-- P128. -/
theorem square_law_seven (hp8 : p % 8 = 7) :
    Collides (p : ℤ) ((p + 1) / 8) ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have hp3 : p % 4 = 3 := by omega
  have := charP_mod (p := p)
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have h5 : IsCoprime (p : ℤ) 5 := coprime_five (by omega)
  obtain ⟨m, hm⟩ : ∃ m, p = 8 * m + 7 := ⟨p / 8, by omega⟩
  have hj : (p + 1) / 8 = m + 1 := by omega
  rw [hj]
  set M : ℤ := (p : ℤ) with hM
  set x := mk M v0
  set y := mk M w0
  set I := mk M ⟨0, 1⟩
  have ux : IsUnit x := unit_mod h5 v0 w0 product
  have xy : x * y = 5 := by rw [← map_mul, product, map_ofNat]
  have xv : x = 2 + I := by
    rw [show x = mk M (2 + ⟨0, 1⟩) by rfl, map_add, map_ofNat]
  have yw : y = 2 - I := by
    rw [show y = mk M (2 - ⟨0, 1⟩) by rfl, map_sub, map_ofNat]
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have Ip : I ^ p = -I := by
    rw [hm, pow_add, pow_mul, show I ^ 8 = ((I ^ 2) ^ 2) ^ 2 by ring, I2]
    rw [show I ^ 7 = (I ^ 2) ^ 3 * I by ring, I2]; ring
  have two : (2 : Q M) ^ p = 2 := by
    have h := ZMod.pow_card (2 : ZMod p)
    have := congrArg (ZMod.castHom (dvd_refl p) (Q M)) h
    rwa [map_pow, map_ofNat] at this
  have f1 : x ^ p = y := by rw [xv, add_pow_char, two, Ip, yw]; ring
  have u5 : IsUnit (5 : Q M) := xy ▸ (ux.mul (unit_mod h5 w0 v0 (by rw [mul_comm]; exact product)))
  -- step 1: collision ⇔ y^(4j) = x^(4j)
  have step1 : Collides M (m + 1) ↔ y ^ (4 * (m + 1)) = x ^ (4 * (m + 1)) := by
    constructor
    · intro c
      have := collides_four c
      rw [map_pow, map_pow] at this
      exact this.symm
    · intro e
      have fac : (y ^ (m + 1) - x ^ (m + 1)) * (y ^ (m + 1) + x ^ (m + 1)) *
          (y ^ (m + 1) - I * x ^ (m + 1)) * (y ^ (m + 1) + I * x ^ (m + 1)) = 0 := by
        have : y ^ (4 * (m + 1)) = (y ^ (m + 1)) ^ 4 := by ring
        have : x ^ (4 * (m + 1)) = (x ^ (m + 1)) ^ 4 := by ring
        linear_combination e - ((y ^ (m + 1)) ^ 2 - (x ^ (m + 1)) ^ 2) * (x ^ (m + 1)) ^ 2 * I2
      have reach (u : GaussianIntˣ) (hu : mk M (u : GaussianInt) * x ^ (m + 1) = y ^ (m + 1)) :
          Collides M (m + 1) := ⟨u, by rw [map_mul, map_pow, map_pow, mul_comm]; exact hu⟩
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
  -- step 2: y^(4j) = x^(4j) ⇔ 5^(p/2) = 1
  have step2 : y ^ (4 * (m + 1)) = x ^ (4 * (m + 1)) ↔ (5 : Q M) ^ (p / 2) = 1 := by
    have hp2 : p / 2 = 4 * m + 3 := by omega
    have key : x ^ (4 * (m + 1)) * y ^ (4 * (m + 1)) = 5 * 5 ^ (p / 2) := by
      rw [← mul_pow, xy, hp2]; ring
    have key2 : x ^ (4 * (m + 1)) * x ^ (4 * (m + 1)) = 5 := by
      rw [← pow_add, show 4 * (m + 1) + 4 * (m + 1) = p + 1 by omega, pow_succ, f1, mul_comm, xy]
    constructor
    · intro e
      rw [e, key2] at key
      exact (u5.mul_left_cancel (key.symm.trans (mul_one 5).symm))
    · intro e
      rw [e, mul_one, ← key2] at key
      exact (ux.pow _).mul_left_cancel key
  -- step 3: transfer to ZMod p
  have step3 : (5 : Q M) ^ (p / 2) = 1 ↔ ((5 : ℕ) : ZMod p) ^ (p / 2) = 1 := by
    have inj := (ZMod.castHom (dvd_refl p) (Q M)).injective
    rw [← inj.eq_iff, map_pow, map_one, map_natCast]
    norm_num
  rw [step1, step2, step3, ← ZMod.euler_criterion, five_square_iff (by omega) (by omega)]
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).mp h
  omega

/-- P128 as a statement about the depth. -/
theorem square_law_seven' (hp8 : p % 8 = 7) :
    orderOf (label (coprime_five (p := p) (by omega)) 0 / label (coprime_five (by omega)) 1) ∣
        (p + 1) / 8 ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  rw [← collide_order (coprime_five (by omega)), label_iff_collides (coprime_five (by omega)),
    square_law_seven hp8]

/-- A prime π above p ≡ 1 mod 4, with p = π π̄. -/
theorem pi_setup (hp1 : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧
    Prime (⟨a, b⟩ : GaussianInt) ∧ ((p : ℤ) : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩ ∧
    Prime (star (⟨a, b⟩ : GaussianInt)) ∧ (⟨a, b⟩ : GaussianInt).norm = p := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have nπ : π.norm = p := by
    rw [Zsqrtd.norm_def, ← hab]; push_cast; ring
  have nstar : (star π).norm = π.norm := by simp [Zsqrtd.norm_def]
  have pp : ((p : ℤ) : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, nπ]
  have pr : π.norm.natAbs.Prime := by rw [nπ]; simpa using hp.out
  exact ⟨a, b, hab, prime_of_norm_prime pr, pp,
    prime_of_norm_prime (by rw [nstar]; exact pr), nπ⟩

/-- A congruence modulo π lifts to one modulo p (copied from the proof of Phase 67). -/
theorem lift_pi (hp1 : p % 4 = 1) {a b : ℕ} (hab : a ^ 2 + b ^ 2 = p)
    (pp : ((p : ℤ) : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩)
    (hπ' : Prime (star (⟨a, b⟩ : GaussianInt))) (nπ : (⟨a, b⟩ : GaussianInt).norm = p)
    (m : ℕ) (u : GaussianIntˣ) (hu : (⟨a, b⟩ : GaussianInt) ∣ v0 ^ m * u - w0 ^ m) :
    ((p : ℤ) : GaussianInt) ∣ v0 ^ m * u - w0 ^ m := by
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have nstar : (star π).norm = π.norm := by simp [Zsqrtd.norm_def]
  set D := v0 ^ m * u - w0 ^ m with hD
  have hs : star π ∣ D := by
    obtain ⟨c, hc⟩ := hu
    have h1 : star π ∣ star D := ⟨star c, by rw [← star_mul', ← hc]⟩
    have e : D = -((u : GaussianInt) * star D) := by
      have us := mul_star_unit u
      rw [hD, star_sub, star_mul', star_pow, star_pow, star_v0, star_w0]
      linear_combination (w0 ^ m) * us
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

/-- ℤ[i]/π for π above p ≡ 1 mod 4: a domain of characteristic p in which 2 ± i are nonzero. -/
theorem pi_field (hp1 : p % 4 = 1) (h5 : p ≠ 5) {π : GaussianInt} (hπ : Prime π)
    (pp : ((p : ℤ) : GaussianInt) = π * star π) (pnorm : π.norm = p) :
    CharP (GaussianInt ⧸ Ideal.span {π}) p ∧
      Ideal.Quotient.mk (Ideal.span {π}) v0 ≠ 0 := by
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  set q := Ideal.Quotient.mk (Ideal.span {π})
  refine ⟨?_, ?_⟩
  · rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast q, ← Int.cast_natCast (R := GaussianInt),
      pp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have := Int.le_of_dvd (by norm_num) ((show v0.norm = 5 by decide) ▸ pnorm ▸ norm_dvd_norm h)
    have p2 := hp.out.two_le
    have : p ≤ 5 := by exact_mod_cast this
    omega

/-- P129. -/
theorem square_law_one (hp8 : p % 8 = 1) :
    Collides (p : ℤ) ((p - 1) / 8) ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have hp1 : p % 4 = 1 := by omega
  have h5 : p ≠ 5 := by omega
  obtain ⟨a, b, hab, hπ, pp, hπ', nπ⟩ := pi_setup (p := p) hp1
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  obtain ⟨m, hm⟩ : ∃ m, p = 8 * m + 1 := ⟨p / 8, by omega⟩
  have hj : (p - 1) / 8 = m := by omega
  rw [hj]
  -- step 0: collision mod p ⇔ collision mod π
  have step0 : Collides (p : ℤ) m ↔ ∃ u : GaussianIntˣ, π ∣ v0 ^ m * u - w0 ^ m := by
    simp only [Collides, mk_eq_iff_dvd]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u, (Dvd.intro _ pp.symm).trans hu⟩
    · rintro ⟨u, hu⟩; exact ⟨u, lift_pi hp1 hab pp hπ' nπ m u hu⟩
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  obtain ⟨hc, hX⟩ := pi_field hp1 h5 hπ pp nπ
  set R := GaussianInt ⧸ Ideal.span {π}
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have fermat (x : R) (hx : x ≠ 0) : x ^ (p - 1) = 1 := by
    have e := frob_fix hp1 x
    rw [show p = (p - 1) + 1 by omega, pow_succ] at e
    exact mul_left_cancel₀ hx (by rw [mul_comm] at e; rw [e, mul_one])
  set X := q v0
  set Y := q w0
  set I := q ⟨0, 1⟩
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have XY : X * Y = 5 := by rw [← map_mul, product, map_ofNat]
  have X8 : X ^ (4 * m) * X ^ (4 * m) = 1 := by
    rw [← pow_add, show 4 * m + 4 * m = p - 1 by omega]; exact fermat X hX
  have ux : IsUnit (X ^ (4 * m)) := (Units.mkOfMulEqOne _ _ X8).isUnit
  -- step 1: ⇔ Y^(4m) = X^(4m)
  have step1 : (∃ u : GaussianIntˣ, π ∣ v0 ^ m * u - w0 ^ m) ↔ Y ^ (4 * m) = X ^ (4 * m) := by
    have conv (u : GaussianIntˣ) : π ∣ v0 ^ m * u - w0 ^ m ↔ X ^ m * q u = Y ^ m := by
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
  -- step 2: ⇔ 5^(p/2) = 1
  have step2 : Y ^ (4 * m) = X ^ (4 * m) ↔ (5 : R) ^ (p / 2) = 1 := by
    have hp2 : p / 2 = 4 * m := by omega
    have key : X ^ (4 * m) * Y ^ (4 * m) = 5 ^ (p / 2) := by rw [← mul_pow, XY, hp2]
    constructor
    · intro e; rw [← key, e, X8]
    · intro e
      rw [e, ← X8] at key
      exact ux.mul_left_cancel key
  have step3 : (5 : R) ^ (p / 2) = 1 ↔ ((5 : ℕ) : ZMod p) ^ (p / 2) = 1 := by
    have inj := (ZMod.castHom (dvd_refl p) R).injective
    rw [← inj.eq_iff, map_pow, map_one, map_natCast]
    norm_num
  rw [step0, step1, step2, step3, ← ZMod.euler_criterion, five_square_iff (by omega) h5]
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).mp h
  omega

/-- P129 as a statement about the depth. -/
theorem square_law_one' (hp8 : p % 8 = 1) :
    orderOf (label (coprime_five (p := p) (by omega)) 0 / label (coprime_five (by omega)) 1) ∣
        (p - 1) / 8 ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  rw [← collide_order (coprime_five (by omega)), label_iff_collides (coprime_five (by omega)),
    square_law_one hp8]

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms five_square_iff
#print axioms square_law_seven
#print axioms square_law_seven'
#print axioms square_law_one
#print axioms square_law_one'
