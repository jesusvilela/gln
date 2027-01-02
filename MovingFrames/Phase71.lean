import MovingFrames.Phase70
import Mathlib.NumberTheory.Multiplicity

/-! Phase 71. The step law at prime powers: for a prime p ≠ 5 and k ≥ 1,
r(p^k) ∣ r(p^(k+1)) ∣ p r(p^k). If p^k ∣ x − y with k ≥ 1 then p divides the geometric sum
Σ x^i y^(p−1−i), so p^(k+1) ∣ x^p − y^p. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

theorem lift_step {p k : ℕ} (hk : 1 ≤ k) {x y : GaussianInt} (h : (p : GaussianInt) ^ k ∣ x - y) :
    (p : GaussianInt) ^ (k + 1) ∣ x ^ p - y ^ p := by
  rw [← geom_sum₂_mul, pow_succ']
  exact mul_dvd_mul (dvd_geom_sum₂_self ((dvd_pow_self _ (by omega)).trans h)) h

theorem collides_step {p k j : ℕ} (hk : 1 ≤ k) (c : Collides ((p : ℤ) ^ k) j) :
    Collides ((p : ℤ) ^ (k + 1)) (j * p) := by
  obtain ⟨u, hu⟩ := c
  rw [mk_eq_iff_dvd] at hu
  push_cast at hu
  refine ⟨u ^ p, ?_⟩
  rw [mk_eq_iff_dvd]
  push_cast
  have := lift_step hk hu
  rw [mul_pow, ← pow_mul, ← pow_mul] at this
  exact this

variable {p : ℕ} [hp : Fact p.Prime]

/-- P122. -/
theorem order_step (h5 : p ≠ 5) {k : ℕ} (hk : 1 ≤ k) :
    orderOf (label ((coprime_five (p := p) h5).pow_left (m := k)) 0 /
        label ((coprime_five (p := p) h5).pow_left (m := k)) 1) ∣
        orderOf (label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 0 /
          label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 1) ∧
      orderOf (label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 0 /
          label ((coprime_five (p := p) h5).pow_left (m := k + 1)) 1) ∣
        p * orderOf (label ((coprime_five (p := p) h5).pow_left (m := k)) 0 /
          label ((coprime_five (p := p) h5).pow_left (m := k)) 1) := by
  set a := (coprime_five (p := p) h5).pow_left (m := k)
  set b := (coprime_five (p := p) h5).pow_left (m := k + 1)
  constructor
  · have c : Collides ((p : ℤ) ^ (k + 1)) (orderOf (label b 0 / label b 1)) :=
      (label_iff_collides b _).mp ((collide_order b _).mpr (dvd_refl _))
    exact (collide_order a _).mp ((label_iff_collides a _).mpr
      (collides_of_dvd (pow_dvd_pow _ (Nat.le_succ k)) c))
  · have c : Collides ((p : ℤ) ^ k) (orderOf (label a 0 / label a 1)) :=
      (label_iff_collides a _).mp ((collide_order a _).mpr (dvd_refl _))
    rw [mul_comm]
    exact (collide_order b _).mp ((label_iff_collides b _).mpr (collides_step hk c))

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms order_step
