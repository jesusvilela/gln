import MovingFrames.Phase79

/-! Phase 81. The exceptional-prime criterion for every split prime ℓ = g ḡ, without orders.
C K j: some unit u has K ∣ g^j u − ḡ^j. The depths S_K = {j | C K j} contain 0 and are closed under
sums and differences, hence under gcd. A collision mod p² at depth B = (p ∓ 1)/4 then makes
S_{p²} = S_p. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

/-- Collision of g and ḡ at depth j modulo K. -/
def Coll (g : GaussianInt) (K : GaussianInt) (j : ℕ) : Prop :=
  ∃ u : GaussianIntˣ, K ∣ g ^ j * u - star g ^ j

variable {g : GaussianInt} {K : GaussianInt}

theorem coll_zero : Coll g K 0 := ⟨1, by simp⟩

theorem coll_add {j k : ℕ} (hj : Coll g K j) (hk : Coll g K k) : Coll g K (j + k) := by
  obtain ⟨u, hu⟩ := hj
  obtain ⟨v, hv⟩ := hk
  refine ⟨u * v, ?_⟩
  have : g ^ (j + k) * ((u * v : GaussianIntˣ) : GaussianInt) - star g ^ (j + k) =
      (g ^ j * u - star g ^ j) * (g ^ k * v) + star g ^ j * (g ^ k * v - star g ^ k) := by
    rw [Units.val_mul, pow_add, pow_add]; ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hv _)

theorem coll_mul {j : ℕ} (hj : Coll g K j) (n : ℕ) : Coll g K (n * j) := by
  induction n with
  | zero => simpa using coll_zero
  | succ n ih => rw [Nat.succ_mul]; exact coll_add ih hj

/-- Cancelling g^k needs g to be invertible modulo K: here K ∣ g^k x ⇒ K ∣ x. -/
theorem coll_sub (canc : ∀ (k : ℕ) (x : GaussianInt), K ∣ g ^ k * x → K ∣ x) {j k : ℕ}
    (hjk : Coll g K (j + k)) (hk : Coll g K k) : Coll g K j := by
  obtain ⟨u, hu⟩ := hjk
  obtain ⟨v, hv⟩ := hk
  refine ⟨u * v⁻¹, ?_⟩
  apply canc k
  -- g^k (g^j u v⁻¹ − ḡ^j) = v⁻¹ (g^(j+k) u − ḡ^(j+k)) − v⁻¹ ḡ^j (g^k v − ḡ^k)
  have hvv : ((v : GaussianInt)) * ((v⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have : g ^ k * (g ^ j * ((u * v⁻¹ : GaussianIntˣ) : GaussianInt) - star g ^ j) =
      ((v⁻¹ : GaussianIntˣ) : GaussianInt) * (g ^ (j + k) * u - star g ^ (j + k)) -
        ((v⁻¹ : GaussianIntˣ) : GaussianInt) * star g ^ j * (g ^ k * v - star g ^ k) := by
    rw [Units.val_mul, pow_add]
    linear_combination (g ^ k * star g ^ j) * hvv
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

theorem coll_gcd (canc : ∀ (k : ℕ) (x : GaussianInt), K ∣ g ^ k * x → K ∣ x) :
    ∀ a b : ℕ, Coll g K a → Coll g K b → Coll g K (Nat.gcd a b) := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 n => intro _ hn; simpa using hn
  | H1 m n hm ih =>
    intro ha hb
    rw [Nat.gcd_rec]
    apply ih _ ha
    have e : n % m + n / m * m = n := by rw [add_comm, mul_comm]; exact Nat.div_add_mod n m
    exact coll_sub canc (e ▸ hb) (coll_mul ha _)

variable {p : ℕ} [hp : Fact p.Prime]

/-- g cancels modulo p^n when g ḡ = ℓ is a prime different from p. -/
theorem canc_pow {ℓ : ℕ} [hl : Fact ℓ.Prime] (hpl : p ≠ ℓ) (hg : g * star g = (ℓ : GaussianInt))
    (n k : ℕ) (x : GaussianInt) (h : (((p : ℤ) ^ n : ℤ) : GaussianInt) ∣ g ^ k * x) :
    (((p : ℤ) ^ n : ℤ) : GaussianInt) ∣ x := by
  have cop : IsCoprime ((p : ℤ) ^ n) ((ℓ : ℤ) ^ k) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast (Nat.coprime_primes hp.out hl.out).mpr hpl
  apply dvd_of_coprime_mul cop
  have := dvd_mul_of_dvd_right h (star g ^ k)
  push_cast at this ⊢
  rwa [← mul_assoc, ← mul_pow, mul_comm (star g) g, hg] at this

/-- P141. -/
theorem gen_exceptional_iff {ℓ : ℕ} [hl : Fact ℓ.Prime] (hpl : p ≠ ℓ)
    (hg : g * star g = (ℓ : GaussianInt)) {B : ℕ} (hB0 : 0 < B) (hBp : B < p)
    (hB : Coll g ((p : ℤ) : GaussianInt) B) :
    Coll g ((((p : ℤ) ^ 2 : ℤ)) : GaussianInt) B ↔
      ∀ j, Coll g ((p : ℤ) : GaussianInt) j ↔ Coll g ((((p : ℤ) ^ 2 : ℤ)) : GaussianInt) j := by
  have down : ∀ j, Coll g ((((p : ℤ) ^ 2 : ℤ)) : GaussianInt) j → Coll g ((p : ℤ) : GaussianInt) j := by
    rintro j ⟨u, hu⟩
    exact ⟨u, (by push_cast; exact dvd_pow_self _ two_ne_zero : ((p : ℤ) : GaussianInt) ∣ _).trans hu⟩
  constructor
  · intro h2 j
    refine ⟨fun hj => ?_, down j⟩
    -- lift: C(p, j) ⇒ C(p², p j)
    have lift : Coll g ((((p : ℤ) ^ 2 : ℤ)) : GaussianInt) (j * p) := by
      obtain ⟨u, hu⟩ := hj
      refine ⟨u ^ p, ?_⟩
      have := lift_step (p := p) (k := 1) le_rfl (x := g ^ j * u) (y := star g ^ j)
        (by rw [pow_one]; push_cast at hu ⊢; exact hu)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Units.val_pow_eq_pow_val] at this
      push_cast; exact this
    have canc := canc_pow (g := g) hpl hg 2
    have hgcd := coll_gcd (fun k x h => canc k x h) _ _ h2 lift
    have e : Nat.gcd B (j * p) = Nat.gcd B j := by
      apply Nat.Coprime.gcd_mul_right_cancel_right
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).mpr
        (fun h => by have := Nat.le_of_dvd hB0 h; omega)
    rw [e] at hgcd
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right B j
    rw [hc, mul_comm]
    exact coll_mul hgcd c
  · intro h; exact (h B).mp hB

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms coll_gcd
#print axioms gen_exceptional_iff
