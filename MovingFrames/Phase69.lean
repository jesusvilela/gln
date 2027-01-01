import MovingFrames.Phase68
import Mathlib.NumberTheory.Basic

/-! Phase 69. Prime powers. For a prime p ≠ 5, r(p) ∣ r(p^(k+1)) ∣ p^k r(p): a collision mod p lifts
to p^(k+1) after raising to the p^k-th power. The right-hand divisibility is usually equality
(measured), but not always: r(463) = r(463²) = 116, certified here by kernel computation. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

theorem mk_eq_iff_dvd {K : ℤ} (x y : GaussianInt) : mk K x = mk K y ↔ (K : GaussianInt) ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- Lifting: a collision mod p at depth j gives one mod p^(k+1) at depth j p^k. -/
theorem collides_lift {p : ℕ} {j : ℕ} (c : Collides (p : ℤ) j) (k : ℕ) :
    Collides ((p : ℤ) ^ (k + 1)) (j * p ^ k) := by
  obtain ⟨u, hu⟩ := c
  rw [mk_eq_iff_dvd, Int.cast_natCast] at hu
  have h := dvd_sub_pow_of_dvd_sub hu k
  refine ⟨u ^ p ^ k, ?_⟩
  rw [mk_eq_iff_dvd]
  push_cast
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  exact h

variable {p : ℕ} [hp : Fact p.Prime]

/-- P117. -/
theorem order_prime_pow (h5 : p ≠ 5) (k : ℕ) :
    orderOf (label (coprime_five (p := p) h5) 0 / label (coprime_five h5) 1) ∣
        orderOf (label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 0 /
          label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 1) ∧
      orderOf (label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 0 /
          label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 1) ∣
        p ^ k * orderOf (label (coprime_five (p := p) h5) 0 / label (coprime_five h5) 1) := by
  set h1 := coprime_five (p := p) h5
  set hk := h1.pow_left (m := k + 1)
  constructor
  · have c : Collides ((p : ℤ) ^ (k + 1)) (orderOf (label hk 0 / label hk 1)) :=
      (label_iff_collides hk _).mp ((collide_order hk _).mpr (dvd_refl _))
    exact (collide_order h1 _).mp ((label_iff_collides h1 _).mpr
      (collides_of_dvd (dvd_pow_self _ (Nat.succ_ne_zero k)) c))
  · have c : Collides (p : ℤ) (orderOf (label h1 0 / label h1 1)) :=
      (label_iff_collides h1 _).mp ((collide_order h1 _).mpr (dvd_refl _))
    rw [mul_comm]
    exact (collide_order hk _).mp ((label_iff_collides hk _).mpr (collides_lift c k))

/-! The exceptional prime 463. -/

theorem h463 : IsCoprime (463 : ℤ) 5 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
theorem h463sq : IsCoprime ((463 : ℤ) * 463) 5 := h463.mul_left h463

/-- P118: r(463) = r(463²) = 116. -/
theorem exceptional_463 :
    orderOf (label h463 0 / label h463 1) = 116 ∧ orderOf (label h463sq 0 / label h463sq 1) = 116 := by
  have c116 : orderOf (label h463sq 0 / label h463sq 1) ∣ 116 := by
    rw [← collide_order h463sq, collide_iff h463sq]
    right; right; right
    decide +kernel
  have n58 : ¬ orderOf (label h463 0 / label h463 1) ∣ 58 := by
    rw [← collide_order h463, collide_iff h463]
    decide +kernel
  have n4 : ¬ orderOf (label h463 0 / label h463 1) ∣ 4 := by
    rw [← collide_order h463, collide_iff h463]
    decide +kernel
  have low : orderOf (label h463 0 / label h463 1) ∣ orderOf (label h463sq 0 / label h463sq 1) := by
    have c : Collides ((463 : ℤ) * 463) (orderOf (label h463sq 0 / label h463sq 1)) :=
      (label_iff_collides h463sq _).mp ((collide_order h463sq _).mpr (dvd_refl _))
    exact (collide_order h463 _).mp ((label_iff_collides h463 _).mpr
      (collides_of_dvd (dvd_mul_right _ _) c))
  have r1 : orderOf (label h463 0 / label h463 1) = 116 := by
    have hd : orderOf (label h463 0 / label h463 1) ∈ Nat.divisors 116 :=
      Nat.mem_divisors.2 ⟨low.trans c116, by norm_num⟩
    rw [show Nat.divisors 116 = {1, 2, 4, 29, 58, 116} by decide] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h | h | h | h <;> rw [h] at n58 n4 ⊢ <;> omega
  exact ⟨r1, Nat.dvd_antisymm c116 (r1 ▸ low)⟩

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms order_prime_pow
#print axioms exceptional_463
