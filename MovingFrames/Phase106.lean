import MovingFrames.Phase94

/-! # Phase 106 · The unit order: ρ/r = gcd(ρ, 4)

If z has order n, then z^(m k) = 1 iff n / gcd(n, m) divides k. With
`coll_iff_pow_four` this says a collision occurs at depth j exactly when
ρ / gcd(ρ, 4) divides j, where ρ is the order of z = q(ḡ)/q(g). So the
depth is r = ρ / gcd(ρ, 4), and the unit there has order ρ / r = gcd(ρ, 4). -/

namespace MovingFrames.Gauss

theorem dvd_mul_iff_div_gcd (n m k : ℕ) (hm : 0 < m) : n ∣ m * k ↔ n / Nat.gcd n m ∣ k := by
  have hd : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_right n hm
  have cop := Nat.coprime_div_gcd_div_gcd hd
  have en := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
  have em := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
  generalize Nat.gcd n m = d at hd cop en em ⊢
  generalize n / d = a at cop en ⊢
  generalize m / d = b at cop em
  subst en em
  rw [mul_assoc, Nat.mul_dvd_mul_iff_left hd]
  exact cop.dvd_mul_left

/-- In any monoid, `x ^ (m * k) = 1` iff `orderOf x / gcd (orderOf x) m ∣ k`. -/
theorem pow_mul_eq_one_iff {M : Type*} [Monoid M] (x : M) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    x ^ (m * k) = 1 ↔ orderOf x / Nat.gcd (orderOf x) m ∣ k := by
  rw [← orderOf_dvd_iff_pow_eq_one, dvd_mul_iff_div_gcd _ _ _ hm]

/-- The collision depths are exactly the multiples of ρ / gcd(ρ, 4), where ρ is the
order of z = q(ḡ)/q(g). -/
theorem coll_iff_order {R : Type*} [Field R] (q : GaussianInt →+* R)
    (I2 : q ⟨0, 1⟩ ^ 2 = -1) (g : GaussianInt) (hg : q g ≠ 0) (j : ℕ) :
    (∃ u : GaussianIntˣ, q (g ^ j * u) = q (star g ^ j)) ↔
      orderOf (q (star g) / q g) / Nat.gcd (orderOf (q (star g) / q g)) 4 ∣ j := by
  rw [coll_iff_pow_four q I2 g j, ← pow_mul_eq_one_iff _ (by norm_num : 0 < 4) j, div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ hg)]

/-- Hence the least collision depth is ρ / gcd(ρ, 4). -/
theorem coll_least {R : Type*} [Field R] (q : GaussianInt →+* R)
    (I2 : q ⟨0, 1⟩ ^ 2 = -1) (g : GaussianInt) (hg : q g ≠ 0) :
    let ρ := orderOf (q (star g) / q g)
    (∃ u : GaussianIntˣ, q (g ^ (ρ / Nat.gcd ρ 4) * u) = q (star g ^ (ρ / Nat.gcd ρ 4))) ∧
      ∀ j, 0 < j → (∃ u : GaussianIntˣ, q (g ^ j * u) = q (star g ^ j)) → ρ / Nat.gcd ρ 4 ≤ j := by
  intro ρ
  refine ⟨(coll_iff_order q I2 g hg _).2 dvd_rfl, fun j hj h => ?_⟩
  exact Nat.le_of_dvd hj ((coll_iff_order q I2 g hg j).1 h)

end MovingFrames.Gauss

#print axioms MovingFrames.Gauss.pow_mul_eq_one_iff
#print axioms MovingFrames.Gauss.coll_iff_order
#print axioms MovingFrames.Gauss.coll_least
