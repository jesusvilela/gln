import MovingFrames.Phase138
import MovingFrames.Phase132

/-! # Phase 145 · The index-3 cube rule

If x ∈ ℤ[√d] has x·x̄ = 4σ with σ^k = 1 and x^(3k) = 8^k·u (so u = η^(3k)
for the half-integer unit η = x/2), then u is a cube in the norm-one group
mod p whenever 3 | p ∓ 1: φ(u)^((p∓1)/3) = 1. This is the exact rule behind
§139–§141. -/

namespace MovingFrames.Sqrtd

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

theorem two_pow_char : (2 : A) ^ p = 2 := by
  have := intCast_pow_char (p := p) (A := A) 2
  simpa using this

theorem cube_index_inert {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = -1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (x u : ℤ√d) (σ : ℤ) (k : ℕ) (hx : x * star x = ((4 * σ : ℤ) : ℤ√d))
    (hσ : σ ^ k = 1) (hu : x ^ (3 * k) = ((8 ^ k : ℤ) : ℤ√d) * u) (h3 : 3 ∣ p + 1) :
    φ u ^ ((p + 1) / 3) = 1 := by
  obtain ⟨m, hm⟩ := h3
  have hm' : (p + 1) / 3 = m := by omega
  rw [hm']
  have h1 : φ x ^ (p + 1) = (4 : A) * (σ : A) := by
    rw [pow_succ_norm_inert hd hp2, hx, map_intCast]; push_cast; ring
  have h8 : (8 : A) ^ k * φ u = φ x ^ (3 * k) := by
    rw [← map_pow, hu, map_mul, map_intCast]; push_cast; ring
  have hσA : (σ : A) ^ k = 1 := by exact_mod_cast congrArg (fun t : ℤ => (t : A)) hσ
  have h2p : (2 : A) ^ (p + 1) = 4 := by rw [pow_succ, two_pow_char]; norm_num
  have key : (4 : A) ^ k * φ u ^ m = (4 : A) ^ k := by
    have e1 : ((8 : A) ^ k * φ u) ^ m = (φ x ^ (p + 1)) ^ k := by
      rw [h8, ← pow_mul, ← pow_mul, hm]; ring_nf
    have e2 : ((8 : A) ^ k) ^ m = (4 : A) ^ k := by
      rw [show (8 : A) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul,
        show 3 * (k * m) = (p + 1) * k by rw [hm]; ring, pow_mul, h2p]
    rw [mul_pow, e2, h1, mul_pow, hσA, mul_one] at e1
    exact e1
  have h4 : IsUnit ((4 : A) ^ k) := by
    have h2' : IsUnit (2 : A) := by simpa using two_unit (p := p) (A := A) hp2
    have h4' : IsUnit (4 : A) := by
      simpa [show (2 : A) * 2 = 4 by norm_num] using h2'.mul h2'
    exact h4'.pow k
  exact h4.mul_left_cancel (by rw [key, mul_one])

theorem cube_index_split {d : ℤ} (hd : (d : ZMod p) ^ (p / 2) = 1) (hp2 : p ≠ 2)
    (φ : ℤ√d →+* A) (x u : ℤ√d) (σ : ℤ) (k : ℕ) (hx : x * star x = ((4 * σ : ℤ) : ℤ√d))
    (hσ : σ ^ k = 1) (hu : x ^ (3 * k) = ((8 ^ k : ℤ) : ℤ√d) * u) (h3 : 3 ∣ p - 1) :
    φ u ^ ((p - 1) / 3) = 1 := by
  obtain ⟨m, hm⟩ := h3
  have hm' : (p - 1) / 3 = m := by omega
  rw [hm']
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : u = 1 := by simpa using hu.symm
    rw [this, map_one, one_pow]
  have h2u := two_unit (p := p) (A := A) hp2
  have h4 : IsUnit (4 : A) := by
    have h2' : IsUnit (2 : A) := by simpa using h2u
    simpa [show (2 : A) * 2 = 4 by norm_num] using h2'.mul h2'
  have hσA : (σ : A) ^ k = 1 := by exact_mod_cast congrArg (fun t : ℤ => (t : A)) hσ
  have hσu : IsUnit (σ : A) := by
    refine isUnit_iff_exists_inv.mpr ⟨(σ : A) ^ (k - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel hk, hσA]
  have hxu : IsUnit (φ x) := by
    have : φ x * φ (star x) = (4 : A) * (σ : A) := by
      rw [← map_mul, hx, map_intCast]; push_cast; ring
    exact isUnit_of_mul_isUnit_left (this ▸ h4.mul hσu)
  have hfe : φ x ^ (p - 1) = 1 := by
    obtain ⟨w, hw⟩ := hxu
    have hf := frob_trivial hd hp2 φ x
    rw [← hw] at hf ⊢
    have : (w : A) ^ (p - 1) * w = 1 * w := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, hf, one_mul]
    exact (Units.mul_left_inj w).mp this
  have h2f : (2 : A) ^ (p - 1) = 1 := by
    obtain ⟨w, hw⟩ := h2u
    have hf : (w : A) ^ p = w := by rw [hw]; push_cast; exact two_pow_char
    have : (w : A) ^ (p - 1) * w = 1 * w := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, hf, one_mul]
    have := (Units.mul_left_inj w).mp this
    rw [hw] at this; simpa using this
  have h8 : (8 : A) ^ k * φ u = φ x ^ (3 * k) := by
    rw [← map_pow, hu, map_mul, map_intCast]; push_cast; ring
  have e1 : ((8 : A) ^ k * φ u) ^ m = 1 := by
    rw [h8, ← pow_mul, show 3 * k * m = (p - 1) * k by rw [hm]; ring, pow_mul, hfe, one_pow]
  have e2 : ((8 : A) ^ k) ^ m = 1 := by
    rw [show (8 : A) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul,
      show 3 * (k * m) = (p - 1) * k by rw [hm]; ring, pow_mul, h2f, one_pow]
  rw [mul_pow, e2, one_mul] at e1
  exact e1

end MovingFrames.Sqrtd

open MovingFrames.Sqrtd
#print axioms cube_index_inert
#print axioms cube_index_split
