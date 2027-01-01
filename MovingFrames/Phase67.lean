import MovingFrames.Phase66
import Mathlib.NumberTheory.SumTwoSquares

/-! Phase 67. The prime upper bound for p ≡ 1 mod 4, p ≠ 5.
Write p = a² + b² and π = a + bi. In ℤ[i]/π Frobenius fixes everything, so (2−i)^m ≡ u (2+i)^m
mod π for a unit u, where m = (p−1)/4. Conjugating gives the same mod π̄, and p = π π̄. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

theorem norm_dvd_norm {x y : GaussianInt} (h : x ∣ y) : x.norm ∣ y.norm := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

/-- An element of ℤ[i] whose norm is a rational prime is prime. -/
theorem prime_of_norm_prime {π : GaussianInt} (h : π.norm.natAbs.Prime) : Prime π := by
  refine irreducible_iff_prime.mp ⟨fun u => ?_, fun a b e => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff] at u
    exact h.one_lt.ne' u
  · rw [e, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h)

theorem star_v0 : star v0 = w0 := by decide
theorem star_w0 : star w0 = v0 := by decide

theorem mul_star_unit (u : GaussianIntˣ) : (u : GaussianInt) * star (u : GaussianInt) = 1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit]
  rfl

variable {p : ℕ} [hp : Fact p.Prime]

/-- Frobenius fixes every element of ℤ[i]/π when p = N(π) ≡ 1 mod 4. -/
theorem frob_fix {π : GaussianInt} (hp1 : p % 4 = 1) [CharP (GaussianInt ⧸ Ideal.span {π}) p]
    (x : GaussianInt ⧸ Ideal.span {π}) : x ^ p = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  set I := Ideal.Quotient.mk (Ideal.span {π}) ⟨0, 1⟩
  have ey : y = (y.re : GaussianInt) + (y.im : GaussianInt) * ⟨0, 1⟩ := by
    ext <;> simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  have cast (c : ℤ) : ((c : GaussianInt ⧸ Ideal.span {π})) ^ p = c := by
    have h := ZMod.pow_card (c : ZMod p)
    have := congrArg (ZMod.castHom (dvd_refl p) (GaussianInt ⧸ Ideal.span {π})) h
    rwa [map_pow, map_intCast] at this
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
  have Ip : I ^ p = I := by
    rw [hk, pow_add, pow_mul, show I ^ 4 = (I ^ 2) ^ 2 by ring, I2]; ring
  rw [ey, map_add, map_mul, map_intCast, map_intCast, add_pow_char, mul_pow, cast, cast, Ip]

/-- The congruence modulo one prime factor π of p. -/
theorem cong_mod_pi (hp1 : p % 4 = 1) (h5 : p ≠ 5) {π : GaussianInt} (hπ : Prime π)
    (pp : ((p : ℤ) : GaussianInt) = π * star π) (m : ℕ) (hm : 4 * m = p - 1) :
    ∃ u : GaussianIntˣ, π ∣ v0 ^ m * u - w0 ^ m := by
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  set R := GaussianInt ⧸ Ideal.span {π}
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have : CharP R p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast q, ← Int.cast_natCast (R := GaussianInt),
      pp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have pnorm : π.norm = p := by
    have := congrArg Zsqrtd.norm pp
    rw [Zsqrtd.norm_mul, show (star π).norm = π.norm by simp [Zsqrtd.norm_def],
      show ((p : ℤ) : GaussianInt).norm = p * p by simp [Zsqrtd.norm_def]] at this
    have pos := hp.out.pos
    have n0 := GaussianInt.norm_nonneg π
    nlinarith
  have nz (x : GaussianInt) (hx : x.norm = 5) : q x ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have := Int.le_of_dvd (by norm_num) (hx ▸ pnorm ▸ norm_dvd_norm h)
    have p2 := hp.out.two_le
    have : p ≤ 5 := by exact_mod_cast this
    omega
  have fermat (x : R) (hx : x ≠ 0) : x ^ (p - 1) = 1 := by
    have e := frob_fix hp1 x
    rw [show p = (p - 1) + 1 by omega, pow_succ] at e
    exact mul_left_cancel₀ hx (by rw [mul_comm] at e; rw [e, mul_one])
  set X := q v0
  set Y := q w0
  have fX := fermat X (nz v0 (by decide))
  have fY := fermat Y (nz w0 (by decide))
  set I := q ⟨0, 1⟩
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  set s := Y ^ m * X ^ ((p - 2) * m)
  have s4 : s ^ 4 = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show m * 4 = p - 1 by omega,
      show (p - 2) * m * 4 = (p - 1) * (p - 2) by rw [mul_assoc, show m * 4 = p - 1 by omega, mul_comm],
      pow_mul, fY, fX, one_pow, one_mul]
  have Xs : X ^ m * s = Y ^ m := by
    rw [mul_left_comm, ← pow_add, show m + (p - 2) * m = (p - 1) * m by
      have : p - 1 = (p - 2) + 1 := by have := hp.out.two_le; omega
      rw [this, add_mul, one_mul, add_comm], pow_mul, fX, one_pow, mul_one]
  have fac : (s - 1) * (s + 1) * (s - I) * (s + I) = 0 := by
    linear_combination s4 + (1 - s ^ 2) * I2
  have reach (u : GaussianIntˣ) (hu : q (u : GaussianInt) = s) : ∃ u : GaussianIntˣ,
      π ∣ v0 ^ m * u - w0 ^ m := by
    refine ⟨u, ?_⟩
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, map_pow, map_pow, hu]
    exact Xs
  rcases mul_eq_zero.mp fac with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact reach 1 (by rw [Units.val_one, map_one]; exact (sub_eq_zero.mp h).symm)
      · exact reach (-1) (by
          rw [Units.val_neg, Units.val_one, map_neg, map_one]; exact (eq_neg_of_add_eq_zero_left h).symm)
    · exact reach unitI (sub_eq_zero.mp h).symm
  · exact reach unitI⁻¹ (by
      rw [show ((unitI⁻¹ : GaussianIntˣ) : GaussianInt) = -⟨0, 1⟩ by decide, map_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm)

/-- P114: at p ≡ 1 mod 4, p ≠ 5, the labels of (2+i)^m and (2−i)^m agree at m = (p−1)/4. -/
theorem prime_collision_one (hp1 : p % 4 = 1) (h5 : p ≠ 5) :
    idealLabel (p : ℤ) (fibre.P 0 ^ ((p - 1) / 4)) =
      idealLabel (p : ℤ) (fibre.P 1 ^ ((p - 1) / 4)) := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have nπ : π.norm = p := by
    rw [Zsqrtd.norm_def, ← hab]; push_cast; ring
  have nstar : (star π).norm = π.norm := by simp [Zsqrtd.norm_def]
  have pp : ((p : ℤ) : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, nπ]
  have pr : π.norm.natAbs.Prime := by rw [nπ]; simpa using hp.out
  have hπ : Prime π := prime_of_norm_prime pr
  have hπ' : Prime (star π) := prime_of_norm_prime (by rw [nstar]; exact pr)
  set m := (p - 1) / 4
  obtain ⟨u, hu⟩ := cong_mod_pi hp1 h5 hπ pp m (by omega)
  set D := v0 ^ m * u - w0 ^ m with hD
  -- the conjugate congruence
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
  -- back to labels
  have h5' : IsCoprime (p : ℤ) 5 := coprime_five h5
  obtain ⟨z, hz⟩ : ∃ z, z = v0 ^ m := ⟨_, rfl⟩
  have hw : w0 ^ m = star z := by rw [w0_pow, hz]
  have P0 : fibre.P 0 ^ m = Ideal.span {z} := by rw [hz, ← Ideal.span_singleton_pow]; rfl
  have P1 : fibre.P 1 ^ m = Ideal.span {star z} := by rw [← hw, ← Ideal.span_singleton_pow]; rfl
  have uz : IsUnit (mk (p : ℤ) z) := by rw [hz, map_pow]; exact (unit_mod h5' v0 w0 product).pow _
  have us : IsUnit (mk (p : ℤ) (star z)) := by
    rw [← hw, map_pow]
    exact (unit_mod (M := (p : ℤ)) h5' w0 v0 (by rw [mul_comm]; exact product)).pow _
  rw [P0, P1, idealLabel_span _ uz, idealLabel_span _ us, ray_eq_iff]
  refine ⟨u, ?_⟩
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← hw, hz]
  exact hpD

/-- With Phase 66: the collision depth divides (p−1)/4. -/
theorem order_dvd_prime_one (hp1 : p % 4 = 1) (h5 : p ≠ 5) :
    orderOf (label (coprime_five (p := p) h5) 0 / label (coprime_five h5) 1) ∣ (p - 1) / 4 :=
  (collide_order _ _).mp (prime_collision_one hp1 h5)

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms prime_collision_one
#print axioms order_dvd_prime_one
