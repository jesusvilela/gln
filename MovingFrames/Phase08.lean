import MovingFrames.Phase07

namespace MovingFrames
open LinearMap Module
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Restrict N to its m-th image. The lost rank counts exactly the endpoints
which still admit m steps of history. No Jordan basis needs to be chosen. -/
theorem increment (N : Module.End F V) (m : ℕ) :
    finrank F (probe N (m+1)) = finrank F (probe N m) + finrank F (layer N m) := by
  rw [probe_dimension, probe_dimension]
  have h := (N.domRestrict (range (N^m))).finrank_range_add_finrank_ker
  rw [range_domRestrict, ← range_comp, ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm] at h
  have e : N.comp (N^m) = N^(m+1) := by rw [pow_succ']; rfl
  rw [e] at h
  have h₀ := (N^m).finrank_range_add_finrank_ker
  have h₁ := (N^(m+1)).finrank_range_add_finrank_ker
  unfold layer
  omega

/-- An s-chain contributes min(m,s) free initial coordinates. -/
def profile (sizes : List ℕ) (m : ℕ) := (sizes.map (min m)).sum

theorem first_difference (s : List ℕ) (m : ℕ) :
    profile s (m+1) = profile s m + (s.filter (fun n => decide (m < n))).length := by
  induction s with
  | nil => simp [profile]
  | cons n s ih =>
    unfold profile at *
    by_cases h : m < n <;> simp [h] <;> omega

theorem recover (s : List ℕ) (m : ℕ) :
    (profile s (m+1) - profile s m) - (profile s (m+2) - profile s (m+1)) =
      s.count (m+1) := by
  have h : (s.filter (fun n => decide (m < n))).length =
      (s.filter (fun n => decide (m+1 < n))).length + s.count (m+1) := by
    induction s with
    | nil => simp
    | cons n s ih =>
      by_cases a : n = m+1
      · subst n; simp [ih, Nat.add_assoc, Nat.add_comm]
      by_cases b : m < n
      · have c : m+1 < n := by omega
        simp [a, b, c, ih, Nat.add_comm, Nat.add_left_comm]
      · have c : ¬ m+1 < n := by omega
        simp [a, b, c, ih]
  have h₀ := first_difference s m
  have h₁ := first_difference s (m+1)
  rw [h₁, Nat.add_sub_cancel_left, h₀, Nat.add_sub_cancel_left, h, Nat.add_sub_cancel_left]

end MovingFrames
