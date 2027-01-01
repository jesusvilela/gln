import MovingFrames.Phase74

/-! Phase 76. The exact factor for coprime moduli: r(MN) = L · ord(u_M u_N⁻¹), where
L = lcm(r(M), r(N)) and u_M, u_N are the units with (2+i)^L u ≡ (2−i)^L mod M, resp. N. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

/-- Units of ℤ[i] congruent modulo an integer K ≥ 3 are equal. -/
theorem units_eq_of_dvd_int {K : ℤ} (hK : 3 ≤ K) {u u' : GaussianIntˣ}
    (h : (K : GaussianInt) ∣ (u : GaussianInt) - u') : u = u' := by
  have e : ((K.toNat : ℕ) : GaussianInt) = (K : GaussianInt) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  exact units_eq_of_dvd (p := K.toNat) (by omega) (e ▸ h)

/-- Cancel a power of 2+i modulo K prime to 5. -/
theorem cancel_v0 {K : ℤ} (h5 : IsCoprime K 5) (j : ℕ) {x : GaussianInt}
    (h : (K : GaussianInt) ∣ v0 ^ j * x) : (K : GaussianInt) ∣ x := by
  have h' : (K : GaussianInt) ∣ ((5 ^ j : ℤ) : GaussianInt) * x := by
    have := dvd_mul_of_dvd_right h (w0 ^ j)
    push_cast
    rwa [← mul_assoc, ← mul_pow, mul_comm w0 v0, product] at this
  exact dvd_of_coprime_mul (h5.pow_right) h'

theorem unit_power {K : ℤ} {j : ℕ} {u : GaussianIntˣ}
    (h : (K : GaussianInt) ∣ v0 ^ j * u - w0 ^ j) (k : ℕ) :
    (K : GaussianInt) ∣ v0 ^ (j * k) * ((u ^ k : GaussianIntˣ) : GaussianInt) - w0 ^ (j * k) := by
  have := h.trans (sub_dvd_pow_sub_pow (v0 ^ j * u) (w0 ^ j) k)
  rwa [mul_pow, ← pow_mul, ← pow_mul, ← Units.val_pow_eq_pow_val] at this

variable {M N : ℤ}

/-- P132. -/
theorem order_mul_exact (hM : IsCoprime M 5) (hN : IsCoprime N 5) (hMN : IsCoprime M N)
    (M3 : 3 ≤ M) (N3 : 3 ≤ N) (uM uN : GaussianIntˣ)
    (huM : (M : GaussianInt) ∣ v0 ^ Nat.lcm (orderOf (label hM 0 / label hM 1))
        (orderOf (label hN 0 / label hN 1)) * uM -
      w0 ^ Nat.lcm (orderOf (label hM 0 / label hM 1)) (orderOf (label hN 0 / label hN 1)))
    (huN : (N : GaussianInt) ∣ v0 ^ Nat.lcm (orderOf (label hM 0 / label hM 1))
        (orderOf (label hN 0 / label hN 1)) * uN -
      w0 ^ Nat.lcm (orderOf (label hM 0 / label hM 1)) (orderOf (label hN 0 / label hN 1))) :
    orderOf (label (hM.mul_left hN) 0 / label (hM.mul_left hN) 1) =
      Nat.lcm (orderOf (label hM 0 / label hM 1)) (orderOf (label hN 0 / label hN 1)) *
        orderOf (uM * uN⁻¹) := by
  set L := Nat.lcm (orderOf (label hM 0 / label hM 1)) (orderOf (label hN 0 / label hN 1))
  set h := hM.mul_left hN
  set r := orderOf (label h 0 / label h 1)
  have cop : IsCoprime (M : GaussianInt) (N : GaussianInt) := by
    have := hMN.map (Int.castRingHom GaussianInt)
    simpa using this
  -- the key equivalence at depths L·k
  have key (k : ℕ) : r ∣ L * k ↔ (uM * uN⁻¹) ^ k = 1 := by
    rw [order_dvd_iff h]
    constructor
    · rintro ⟨u, hu⟩
      push_cast at hu
      have hM' : (M : GaussianInt) ∣ v0 ^ (L * k) * u - w0 ^ (L * k) :=
        (dvd_mul_right _ _).trans hu
      have hN' : (N : GaussianInt) ∣ v0 ^ (L * k) * u - w0 ^ (L * k) :=
        (dvd_mul_left _ _).trans hu
      have e1 : u = uM ^ k := by
        apply units_eq_of_dvd_int M3
        apply cancel_v0 hM (L * k)
        have := dvd_sub hM' (unit_power huM k)
        rw [show v0 ^ (L * k) * u - w0 ^ (L * k) -
            (v0 ^ (L * k) * ((uM ^ k : GaussianIntˣ) : GaussianInt) - w0 ^ (L * k)) =
            v0 ^ (L * k) * ((u : GaussianInt) - ((uM ^ k : GaussianIntˣ) : GaussianInt)) by ring] at this
        exact this
      have e2 : u = uN ^ k := by
        apply units_eq_of_dvd_int N3
        apply cancel_v0 hN (L * k)
        have := dvd_sub hN' (unit_power huN k)
        rw [show v0 ^ (L * k) * u - w0 ^ (L * k) -
            (v0 ^ (L * k) * ((uN ^ k : GaussianIntˣ) : GaussianInt) - w0 ^ (L * k)) =
            v0 ^ (L * k) * ((u : GaussianInt) - ((uN ^ k : GaussianIntˣ) : GaussianInt)) by ring] at this
        exact this
      rw [mul_pow, inv_pow, ← e1, ← e2, mul_inv_cancel]
    · intro e
      have e' : uM ^ k = uN ^ k := by
        rw [mul_pow, inv_pow, mul_inv_eq_one] at e; exact e
      refine ⟨uM ^ k, ?_⟩
      push_cast
      have a := unit_power huM k
      have b := unit_power huN k
      rw [← e'] at b
      exact cop.mul_dvd a b
  obtain ⟨lo, -⟩ := order_mul hM hN hMN
  obtain ⟨k, hk⟩ := lo
  have hk2 : r = L * k := hk
  have hk' : r ∣ L * k := hk2 ▸ dvd_refl _
  apply Nat.dvd_antisymm
  · exact (key _).mpr (pow_orderOf_eq_one _)
  · rw [hk2]
    exact Nat.mul_dvd_mul_left L (orderOf_dvd_of_pow_eq_one ((key k).mp hk'))

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms units_eq_of_dvd_int
#print axioms order_mul_exact
