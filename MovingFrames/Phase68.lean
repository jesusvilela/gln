import MovingFrames.Phase67

/-! Phase 68. The collision depth across coprime moduli: with L = lcm(r(M), r(N)),
L ∣ r(MN) ∣ 4L. Fourth powers of the units of ℤ[i] are 1, which is where the 4 comes from. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

/-- A collision at depth j modulo K, stated in ℤ[i]. -/
def Collides (K : ℤ) (j : ℕ) : Prop := ∃ u : GaussianIntˣ, mk K (v0 ^ j * u) = mk K (w0 ^ j)

theorem label_iff_collides {K : ℤ} (h5 : IsCoprime K 5) (j : ℕ) :
    idealLabel K (fibre.P 0 ^ j) = idealLabel K (fibre.P 1 ^ j) ↔ Collides K j := by
  obtain ⟨z, hz⟩ : ∃ z, z = v0 ^ j := ⟨_, rfl⟩
  have hw : w0 ^ j = star z := by rw [w0_pow, hz]
  have P0 : fibre.P 0 ^ j = Ideal.span {z} := by rw [hz, ← Ideal.span_singleton_pow]; rfl
  have P1 : fibre.P 1 ^ j = Ideal.span {star z} := by rw [← hw, ← Ideal.span_singleton_pow]; rfl
  have uz : IsUnit (mk K z) := by rw [hz, map_pow]; exact (unit_mod h5 v0 w0 product).pow _
  have us : IsUnit (mk K (star z)) := by
    rw [← hw, map_pow]; exact (unit_mod (M := K) h5 w0 v0 (by rw [mul_comm]; exact product)).pow _
  rw [P0, P1, idealLabel_span _ uz, idealLabel_span _ us, ray_eq_iff, Collides, ← hz, hw]

theorem collides_of_dvd {M K : ℤ} (h : M ∣ K) {j : ℕ} (c : Collides K j) : Collides M j := by
  obtain ⟨u, hu⟩ := c
  rw [mk_eq_iff] at hu
  exact ⟨u, (mk_eq_iff _ _).2 ⟨h.trans hu.1, h.trans hu.2⟩⟩

theorem unit_pow_four (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  rcases unit_cases u with e | e | e | e <;> rw [e] <;> decide

/-- A collision at depth j gives an exact congruence at depth 4j. -/
theorem collides_four {K : ℤ} {j : ℕ} (c : Collides K j) : mk K (v0 ^ (4 * j)) = mk K (w0 ^ (4 * j)) := by
  obtain ⟨u, hu⟩ := c
  have := congrArg (· ^ 4) hu
  simp only [← map_pow, mul_pow, unit_pow_four, mul_one] at this
  rw [mul_comm 4 j, pow_mul, pow_mul, this]

variable {M N : ℤ}

theorem collides_mul (hMN : IsCoprime M N) {j : ℕ} (hM : mk M (v0 ^ j) = mk M (w0 ^ j))
    (hN : mk N (v0 ^ j) = mk N (w0 ^ j)) : Collides (M * N) j := by
  rw [mk_eq_iff] at hM hN
  refine ⟨1, (mk_eq_iff _ _).2 ⟨?_, ?_⟩⟩ <;> rw [Units.val_one, mul_one]
  · exact hMN.mul_dvd hM.1 hN.1
  · exact hMN.mul_dvd hM.2 hN.2

/-- P115. -/
theorem order_mul (hM : IsCoprime M 5) (hN : IsCoprime N 5) (hMN : IsCoprime M N) :
    Nat.lcm (orderOf (label hM 0 / label hM 1)) (orderOf (label hN 0 / label hN 1)) ∣
        orderOf (label (hM.mul_left hN) 0 / label (hM.mul_left hN) 1) ∧
      orderOf (label (hM.mul_left hN) 0 / label (hM.mul_left hN) 1) ∣
        4 * Nat.lcm (orderOf (label hM 0 / label hM 1)) (orderOf (label hN 0 / label hN 1)) := by
  set rM := orderOf (label hM 0 / label hM 1)
  set rN := orderOf (label hN 0 / label hN 1)
  set h := hM.mul_left hN
  set L := Nat.lcm rM rN
  have at_order : Collides (M * N) (orderOf (label h 0 / label h 1)) :=
    (label_iff_collides h _).mp ((collide_order h _).mpr (dvd_refl _))
  constructor
  · apply Nat.lcm_dvd
    · exact (collide_order hM _).mp ((label_iff_collides hM _).mpr
        (collides_of_dvd (dvd_mul_right M N) at_order))
    · exact (collide_order hN _).mp ((label_iff_collides hN _).mpr
        (collides_of_dvd (dvd_mul_left N M) at_order))
  · have cM : Collides M L := (label_iff_collides hM _).mp ((collide_order hM _).mpr (Nat.dvd_lcm_left _ _))
    have cN : Collides N L := (label_iff_collides hN _).mp ((collide_order hN _).mpr (Nat.dvd_lcm_right _ _))
    exact (collide_order h _).mp ((label_iff_collides h _).mpr
      (collides_mul hMN (collides_four cM) (collides_four cN)))

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms order_mul
