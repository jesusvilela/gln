import MovingFrames.Phase71
import Mathlib.Tactic.NormNum.Prime

/-! Phase 72. After one step with factor p, every later step has factor p (p odd, p ≠ 5).
The argument avoids primality of p in ℤ[i], which fails for p ≡ 1 mod 4. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre
open Finset

/-- Cancel an integer coprime to K from a divisibility by K in ℤ[i]. -/
theorem dvd_of_coprime_mul {K m : ℤ} (hc : IsCoprime K m) {w : GaussianInt}
    (h : (K : GaussianInt) ∣ (m : GaussianInt) * w) : (K : GaussianInt) ∣ w := by
  rw [Zsqrtd.intCast_dvd] at h ⊢
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul,
    mul_zero, add_zero] at h
  exact ⟨hc.dvd_of_dvd_mul_left h.1, hc.dvd_of_dvd_mul_left h.2⟩

/-- (A) Exact lifting: p^(k+1) ∤ x − y forces p^(k+2) ∤ x^p − y^p. -/
theorem not_dvd_lift {p k : ℕ} (hp : Odd p) (hp0 : p ≠ 0) (hk : 1 ≤ k) {x y z : GaussianInt} {m : ℤ}
    (hm : IsCoprime ((p : ℤ) ^ (k + 1)) m) (hyz : y * z = m)
    (h : (p : GaussianInt) ^ k ∣ x - y) (hn : ¬ (p : GaussianInt) ^ (k + 1) ∣ x - y) :
    ¬ (p : GaussianInt) ^ (k + 2) ∣ x ^ p - y ^ p := by
  intro hd
  obtain ⟨c, hc⟩ := h
  have hx : x = y + p * (p ^ (k - 1) * c) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk, ← hc]; ring
  obtain ⟨t, ht⟩ := odd_sq_dvd_geom_sum₂_sub (R := GaussianInt) y (p ^ (k - 1) * c) hp
  rw [← hx] at ht
  have hS : ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) = p * (y ^ (p - 1) + p * t) := by
    rw [eq_add_of_sub_eq ht]; ring
  rw [← geom_sum₂_mul, hS, pow_succ', mul_assoc] at hd
  have hp' : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp0
  have h1 := (mul_dvd_mul_iff_left hp').mp hd
  have h2 : (p : GaussianInt) ^ (k + 1) ∣ p * t * (x - y) := by
    rw [hc, pow_succ']; exact ⟨t * c, by ring⟩
  have h3 : (p : GaussianInt) ^ (k + 1) ∣ y ^ (p - 1) * (x - y) := by
    have := dvd_sub h1 h2
    rwa [show (y ^ (p - 1) + p * t) * (x - y) - p * t * (x - y) = y ^ (p - 1) * (x - y) by ring]
      at this
  have h4 : (p : GaussianInt) ^ (k + 1) ∣ ((m ^ (p - 1) : ℤ) : GaussianInt) * (x - y) := by
    have := dvd_mul_of_dvd_right h3 (z ^ (p - 1))
    push_cast
    rwa [show z ^ (p - 1) * (y ^ (p - 1) * (x - y)) = (y * z) ^ (p - 1) * (x - y) by ring, hyz]
      at this
  apply hn
  have := dvd_of_coprime_mul (hm.pow_right (n := p - 1)) (by push_cast at h4 ⊢; exact h4)
  push_cast at this
  exact this

/-- (B) Units of ℤ[i] congruent modulo an odd p ≥ 3 are equal. -/
theorem units_eq_of_dvd {p : ℕ} (hp : 3 ≤ p) {u u' : GaussianIntˣ}
    (h : (p : GaussianInt) ∣ (u : GaussianInt) - u') : u = u' := by
  rw [← Int.cast_natCast, Zsqrtd.intCast_dvd] at h
  have nu := (Zsqrtd.norm_eq_one_iff' (by norm_num) (u : GaussianInt)).mpr u.isUnit
  have nu' := (Zsqrtd.norm_eq_one_iff' (by norm_num) (u' : GaussianInt)).mpr u'.isUnit
  rw [Zsqrtd.norm_def] at nu nu'
  have n1 : (u : GaussianInt).re * (u : GaussianInt).re + (u : GaussianInt).im * (u : GaussianInt).im = 1 := by
    linarith
  have n2 : (u' : GaussianInt).re * (u' : GaussianInt).re +
      (u' : GaussianInt).im * (u' : GaussianInt).im = 1 := by linarith
  have b1 : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (u : GaussianInt).im]
  have b2 : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (u : GaussianInt).re]
  have b3 : -1 ≤ (u' : GaussianInt).re ∧ (u' : GaussianInt).re ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (u' : GaussianInt).im]
  have b4 : -1 ≤ (u' : GaussianInt).im ∧ (u' : GaussianInt).im ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (u' : GaussianInt).re]
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub] at h
  have z1 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h.1 (by omega)
  have z2 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h.2 (by omega)
  exact Units.ext (Zsqrtd.ext (by omega) (by omega))

theorem order_dvd_iff {K : ℤ} (h5 : IsCoprime K 5) (j : ℕ) :
    orderOf (label h5 0 / label h5 1) ∣ j ↔
      ∃ u : GaussianIntˣ, (K : GaussianInt) ∣ v0 ^ j * u - w0 ^ j := by
  rw [← collide_order h5, label_iff_collides h5]
  simp only [Collides, mk_eq_iff_dvd]

variable {p : ℕ} [hp : Fact p.Prime]

/-- The collision depth modulo p^n. -/
noncomputable def rr (h5 : p ≠ 5) (n : ℕ) : ℕ :=
  orderOf (label ((coprime_five (p := p) h5).pow_left (m := n)) 0 /
    label ((coprime_five (p := p) h5).pow_left (m := n)) 1)

theorem rr_dvd_iff (h5 : p ≠ 5) (n j : ℕ) :
    rr h5 n ∣ j ↔ ∃ u : GaussianIntˣ, (p : GaussianInt) ^ n ∣ v0 ^ j * u - w0 ^ j := by
  rw [rr, order_dvd_iff]
  push_cast
  rfl

theorem rr_pos (h5 : p ≠ 5) (n : ℕ) : 0 < rr h5 n :=
  order_pos _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))

theorem rr_step (h5 : p ≠ 5) {k : ℕ} (hk : 1 ≤ k) :
    rr h5 k ∣ rr h5 (k + 1) ∧ rr h5 (k + 1) ∣ p * rr h5 k :=
  order_step h5 hk

/-- P124. -/
theorem step_exact (hodd : Odd p) (h5 : p ≠ 5) {k : ℕ} (hk : 1 ≤ k)
    (E : rr h5 (k + 1) = p * rr h5 k) : rr h5 (k + 1 + 1) = p * rr h5 (k + 1) := by
  have p3 : 3 ≤ p := by
    have := hp.out.two_le
    rcases hodd with ⟨t, ht⟩
    omega
  obtain ⟨lo, hi⟩ := rr_step h5 (k := k + 1) (by omega)
  obtain ⟨d, hd⟩ := lo
  have hdp : d ∣ p := by
    rw [hd, mul_comm] at hi
    exact (Nat.mul_dvd_mul_iff_right (rr_pos h5 _)).mp hi
  rcases (Nat.dvd_prime hp.out).mp hdp with rfl | rfl
  swap
  · rw [hd, mul_comm]
  exfalso
  rw [mul_one] at hd
  set j' := rr h5 k
  obtain ⟨u, hu⟩ := (rr_dvd_iff h5 k j').mp (dvd_refl _)
  have hn : ¬ (p : GaussianInt) ^ (k + 1) ∣ v0 ^ j' * u - w0 ^ j' := by
    intro h
    have := (rr_dvd_iff h5 (k + 1) j').mpr ⟨u, h⟩
    rw [E] at this
    have := Nat.le_of_dvd (rr_pos h5 k) this
    nlinarith [rr_pos h5 k]
  have hyz : w0 ^ j' * v0 ^ j' = (((5 : ℤ) ^ j' : ℤ) : GaussianInt) := by
    rw [← mul_pow, mul_comm, product]; push_cast; rfl
  have hm : IsCoprime ((p : ℤ) ^ (k + 1)) ((5 : ℤ) ^ j') :=
    ((coprime_five h5).pow_left).pow_right
  have A := not_dvd_lift hodd hp.out.ne_zero hk hm hyz hu hn
  have lift := lift_step hk hu
  have e : (v0 ^ j' * u) ^ p - (w0 ^ j') ^ p =
      v0 ^ rr h5 (k + 1) * ((u ^ p : GaussianIntˣ) : GaussianInt) - w0 ^ rr h5 (k + 1) := by
    rw [E, mul_pow, ← pow_mul, ← pow_mul, mul_comm j' p, Units.val_pow_eq_pow_val]
  rw [e] at A lift
  obtain ⟨u2, hu2⟩ := (rr_dvd_iff h5 (k + 1 + 1) (rr h5 (k + 1))).mp (by rw [hd])
  have diff : (p : GaussianInt) ^ (k + 1) ∣
      (((5 : ℤ) ^ rr h5 (k + 1) : ℤ) : GaussianInt) * ((u2 : GaussianInt) - (u ^ p : GaussianIntˣ)) := by
    have h1 : (p : GaussianInt) ^ (k + 1) ∣ v0 ^ rr h5 (k + 1) * u2 - w0 ^ rr h5 (k + 1) :=
      (pow_dvd_pow _ (Nat.le_succ _)).trans hu2
    have := dvd_mul_of_dvd_right (dvd_sub h1 lift) (w0 ^ rr h5 (k + 1))
    push_cast
    rw [← product, mul_pow]
    convert this using 1
    rw [Units.val_pow_eq_pow_val]
    ring
  have hc := dvd_of_coprime_mul (K := (p : ℤ) ^ (k + 1))
    (((coprime_five h5).pow_left).pow_right) (by push_cast at diff ⊢; exact diff)
  push_cast at hc
  rw [← Units.val_pow_eq_pow_val] at hc
  have ueq := units_eq_of_dvd p3
    ((dvd_pow_self (p : GaussianInt) (Nat.succ_ne_zero k)).trans hc)
  rw [ueq] at hu2
  exact A hu2

theorem steps_after (hodd : Odd p) (h5 : p ≠ 5) (E : rr h5 2 = p * rr h5 1) (k : ℕ) :
    rr h5 (k + 2) = p * rr h5 (k + 1) := by
  induction k with
  | zero => simpa using E
  | succ k ih => exact step_exact hodd h5 (by omega) ih

/-- P125: once r(p²) = p r(p), r(p^(k+1)) = p^k r(p) for all k. -/
theorem all_steps (hodd : Odd p) (h5 : p ≠ 5) (E : rr h5 2 = p * rr h5 1) (k : ℕ) :
    rr h5 (k + 1) = p ^ k * rr h5 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [steps_after hodd h5 E k, ih, pow_succ]; ring

theorem rr_dvd_test (h5 : p ≠ 5) (n j : ℕ) :
    rr h5 n ∣ j ↔
      (p : ℤ) ^ n ∣ 2 * (v0 ^ j).re ∨ (p : ℤ) ^ n ∣ 2 * (v0 ^ j).im ∨
        (p : ℤ) ^ n ∣ (v0 ^ j).re + (v0 ^ j).im ∨ (p : ℤ) ^ n ∣ (v0 ^ j).re - (v0 ^ j).im := by
  rw [rr, ← collide_order, collide_iff ((coprime_five h5).pow_left)]

end MovingFrames.Gauss

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

instance fact463 : Fact (Nat.Prime 463) := ⟨by norm_num⟩

/-- P125 at 463: r(463^(k+2)) = 463^k · 116 for every k. -/
theorem depth_463 (k : ℕ) : rr (p := 463) (by norm_num) (k + 2) = 463 ^ k * 116 := by
  have h5 : (463 : ℕ) ≠ 5 := by norm_num
  have c2 : rr h5 2 ∣ 116 := by
    rw [rr_dvd_test]; right; right; right; decide +kernel
  have n58 : ¬ rr h5 1 ∣ 58 := by rw [rr_dvd_test]; decide +kernel
  have n4 : ¬ rr h5 1 ∣ 4 := by rw [rr_dvd_test]; decide +kernel
  have n3 : ¬ rr h5 3 ∣ 116 := by rw [rr_dvd_test]; decide +kernel
  have r1 : rr h5 1 = 116 := by
    have hd : rr h5 1 ∈ Nat.divisors 116 :=
      Nat.mem_divisors.2 ⟨(rr_step h5 le_rfl).1.trans c2, by norm_num⟩
    rw [show Nat.divisors 116 = {1, 2, 4, 29, 58, 116} by decide] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h | h | h | h <;> rw [h] at n58 n4 ⊢ <;> omega
  have r2 : rr h5 2 = 116 :=
    Nat.dvd_antisymm c2 (r1 ▸ (rr_step h5 le_rfl).1)
  have r3 : rr h5 (2 + 1) = 463 * rr h5 2 := by
    obtain ⟨lo, hi⟩ := rr_step h5 (k := 2) (by norm_num)
    obtain ⟨e, he⟩ := lo
    have hep : e ∣ 463 := by
      rw [he, mul_comm] at hi
      exact (Nat.mul_dvd_mul_iff_right (rr_pos h5 _)).mp hi
    rcases (Nat.dvd_prime fact463.out).mp hep with rfl | rfl
    · exfalso; rw [mul_one, r2] at he; exact n3 (he ▸ dvd_refl _)
    · rw [he, mul_comm]
  have odd : Odd 463 := by decide
  have step : ∀ m, rr h5 (m + 2 + 1) = 463 * rr h5 (m + 2) := by
    intro m
    induction m with
    | zero => exact r3
    | succ m ih => exact step_exact odd h5 (by omega) ih
  induction k with
  | zero => simpa using r2
  | succ k ih => rw [show k + 1 + 2 = k + 2 + 1 by ring, step k, ih, pow_succ]; ring

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms not_dvd_lift
#print axioms units_eq_of_dvd
#print axioms step_exact
#print axioms all_steps
#print axioms depth_463
