import MovingFrames.Phase08
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.RingTheory.PowerSeries.Basic

namespace MovingFrames
open Filter Polynomial Module
/-- The selected coefficients must encode one complete reciprocal factor.
At split primes this generally describes an aggregate unless extra data separate places. -/
def Isolated (f : ℕ → ℂ) (p : ℕ) (P : Polynomial ℂ) : Prop :=
  ∃ S : PowerSeries ℂ, (∀ k, PowerSeries.coeff k S = f (p^k)) ∧
    (P : PowerSeries ℂ) * S = 1

def SameTail (f g : ℕ → ℂ) : Prop :=
  LSeries.abscissaOfAbsConv f < ⊤ ∧ LSeries.abscissaOfAbsConv g < ⊤ ∧
  (fun t : ℝ => LSeries f t) =ᶠ[atTop] fun t => LSeries g t

theorem local_factor {f g : ℕ → ℂ} {p : ℕ} (hp : p ≠ 0)
    {P Q : Polynomial ℂ} (h : SameTail f g)
    (a : Isolated f p P) (b : Isolated g p Q) : P = Q := by
  obtain ⟨S,hs,ha⟩ := a
  obtain ⟨T,ht,hb⟩ := b
  have eq : S = T := by
    ext k
    rw [hs, ht]
    exact LSeries.eq_of_LSeries_eventually_eq h.1 h.2.1 h.2.2 (pow_ne_zero _ hp)
  subst T
  apply Polynomial.coe_injective ℂ
  calc
    (P : PowerSeries ℂ) = P * (S * (Q : PowerSeries ℂ)) := by rw [mul_comm S, hb, mul_one]
    _ = Q := by rw [← mul_assoc, ha, one_mul]

/-- At each depth ask for the analytic comparison and explicit degree calibration. -/
structure Family (p : ℕ) (d : ℕ → ℕ) where
  series : ℕ → ℕ → ℂ
  factor : ℕ → Polynomial ℂ
  isolate : ∀ m, Isolated (series m) p (factor m)
  degree : ∀ m, (factor m).natDegree = d m

variable {p : ℕ} {d e : ℕ → ℕ}
theorem degree_eq (hp : p ≠ 0) (A : Family p d) (B : Family p e) (m : ℕ)
    (h : SameTail (A.series m) (B.series m)) : d m = e m := by
  rw [← A.degree, ← B.degree, local_factor hp h (A.isolate m) (B.isolate m)]

theorem global_count (hp : p ≠ 0) (s t : List ℕ)
    (A : Family p (profile s)) (B : Family p (profile t)) (m : ℕ)
    (h : ∀ j, m ≤ j → j ≤ m+2 → SameTail (A.series j) (B.series j)) :
    s.count (m+1) = t.count (m+1) := by
  rw [← recover s m, ← recover t m]
  have eq (j : ℕ) (lo : m ≤ j) (hi : j ≤ m+2) :=
    degree_eq hp A B j (h j lo hi)
  rw [eq m (by omega) (by omega), eq (m+1) (by omega) (by omega),
    eq (m+2) (by omega) (by omega)]

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem global_layer (hp : p ≠ 0) (N : Module.End ℂ V) (M : Module.End ℂ W)
    (A : Family p (fun j => finrank ℂ (probe N j)))
    (B : Family p (fun j => finrank ℂ (probe M j))) (m : ℕ)
    (h : SameTail (A.series m) (B.series m))
    (k : SameTail (A.series (m+1)) (B.series (m+1))) :
    finrank ℂ (layer N m) = finrank ℂ (layer M m) := by
  have e₀ := degree_eq hp A B m h
  have e₁ := degree_eq hp A B (m+1) k
  rw [increment, increment, e₀] at e₁
  exact Nat.add_left_cancel e₁

/-- A nonzero eigenvalue contributes exactly one degree. -/
theorem spectral_degree {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, a i ≠ 0) :
    (∏ i, (1 - C (a i) * X)).natDegree = n := by
  have one (i : Fin n) : (1 - C (a i) * X).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul (ha i), natDegree_X]
    simp [natDegree_C_mul (ha i)]
  rw [natDegree_prod]
  · simp [one]
  · intro i _ h
    have z := one i
    simp [h] at z

/-- B bounds each chain length. Only depths through B+1 enter. -/
theorem global_partition (hp : p ≠ 0) (s t : List ℕ) (bound : ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ k ≤ bound) (ht : ∀ k ∈ t, 0 < k ∧ k ≤ bound)
    (A : Family p (profile s)) (B : Family p (profile t))
    (h : ∀ j ≤ bound+1, SameTail (A.series j) (B.series j)) : s.Perm t := by
  apply List.perm_iff_count.mpr
  intro k
  by_cases ok : 0 < k ∧ k ≤ bound
  · cases k with
    | zero => omega
    | succ m => exact global_count hp s t A B m (fun j _ hj => h j (by omega))
  · rw [List.count_eq_zero.mpr (fun z => ok (hs k z)),
        List.count_eq_zero.mpr (fun z => ok (ht k z))]

/-- At split primes even the whole product forgets the ordering of places. -/
theorem swapped (P Q : Polynomial ℂ) (h : P ≠ Q) :
    P * Q = Q * P ∧ (P,Q) ≠ (Q,P) :=
  ⟨mul_comm _ _, fun e => h (congrArg Prod.fst e)⟩

#print axioms readProbe
#print axioms probe_dimension
#print axioms increment
#print axioms first_difference
#print axioms recover
#print axioms local_factor
#print axioms global_count
#print axioms global_layer
#print axioms spectral_degree
#print axioms global_partition
#print axioms swapped
end MovingFrames
