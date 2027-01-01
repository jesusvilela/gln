import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Pi

/-! Phase 19. A finite fibre with labels in a commutative group.
The first depth at which a competitor shares the target's label is the
least length of a zero-sum word in the label ratios. -/

namespace MovingFrames.ZeroSum
variable {ι G : Type*} [Fintype ι] [CommGroup G] (c : ι → G) (v : ι)

/-- Label of the monomial with exponent vector a. -/
def mono (a : ι → ℕ) : G := ∏ u, c u ^ a u

/-- A nonzero exponent vector avoiding v whose label ratios multiply to one. -/
def Word (s : ℕ) : Prop :=
  ∃ b : ι → ℕ, b v = 0 ∧ ∑ u, b u = s ∧ ∏ u, (c u / c v) ^ b u = 1

theorem mono_add (a b : ι → ℕ) : mono c (a + b) = mono c a * mono c b := by
  simp [mono, pow_add, Finset.prod_mul_distrib]

theorem ratio (b : ι → ℕ) : ∏ u, (c u / c v) ^ b u = mono c b / c v ^ ∑ u, b u := by
  simp [mono, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

variable [DecidableEq ι]

/-- Every other exponent vector of total degree k carries a different label. -/
def Separated (k : ℕ) : Prop :=
  ∀ a : ι → ℕ, ∑ u, a u = k → a ≠ Pi.single v k → mono c a ≠ c v ^ k

theorem mono_single (u : ι) (n : ℕ) : mono c (Pi.single u n) = c u ^ n := by
  unfold mono
  rw [Fintype.prod_eq_single u (fun x hx => by simp [hx])]
  simp

theorem sum_single (u : ι) (n : ℕ) : ∑ x, (Pi.single u n : ι → ℕ) x = n := by
  rw [Fintype.sum_eq_single u (fun x hx => by simp [hx])]
  simp

/-- The exact separation criterion. -/
theorem separated_iff (k : ℕ) :
    Separated c v k ↔ ∀ s, 0 < s → s ≤ k → ¬ Word c v s := by
  constructor
  · rintro sep s hs hk ⟨b,hv,hsum,hprod⟩
    obtain ⟨u,hu⟩ : ∃ u, b u ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hsum
      omega
    have uv : u ≠ v := by rintro rfl; exact hu hv
    apply sep (b + Pi.single v (k - s))
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hsum, sum_single]; omega
    · intro e
      have := congrFun e u
      simp [uv] at this
      exact hu this
    · rw [ratio, hsum, div_eq_one] at hprod
      rw [mono_add, mono_single, hprod, ← pow_add]
      congr 1; omega
  · intro h a hsum ne eq
    let b := Function.update a v 0
    have split : a = b + Pi.single v (a v) := by
      funext u
      by_cases e : u = v
      · subst e; simp [b]
      · simp [b, e]
    have total : ∑ u, b u + a v = k := by
      rw [← hsum]
      conv_rhs => rw [split]
      simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, sum_single]
    have pos : 0 < ∑ u, b u := by
      by_contra z
      have zero : ∀ u, b u = 0 := fun u =>
        (Finset.sum_eq_zero_iff.mp (by omega)) u (Finset.mem_univ u)
      apply ne
      rw [split, show b = 0 from funext zero, zero_add]
      congr 1; omega
    apply h _ pos (by omega)
    refine ⟨b, by simp [b], rfl, ?_⟩
    rw [ratio, div_eq_one]
    rw [split, mono_add, mono_single, ← total, pow_add] at eq
    exact mul_right_cancel eq

variable {c v}
attribute [local instance] Classical.propDecidable

/-- With a positive zero-sum word available, separation holds exactly
below the least such length. -/
theorem separated_iff_lt (h : ∃ s, 0 < s ∧ Word c v s) (k : ℕ) :
    Separated c v k ↔ k < Nat.find h := by
  rw [separated_iff, Nat.lt_find_iff]
  constructor
  · rintro H s hs ⟨pos,w⟩; exact H s pos hs w
  · intro H s pos hs w; exact H s hs ⟨pos,w⟩

/-- Each single competing place gives a word of length its ratio order. -/
theorem single_word [Finite G] {u : ι} (uv : u ≠ v) :
    0 < orderOf (c u / c v) ∧ Word c v (orderOf (c u / c v)) := by
  refine ⟨orderOf_pos _, Pi.single u _, by simp [Ne.symm uv],
    sum_single _ _, ?_⟩
  rw [Fintype.prod_eq_single u (fun x hx => by simp [hx])]
  simp [pow_orderOf_eq_one]

theorem depth_le_order [Finite G] (h : ∃ s, 0 < s ∧ Word c v s) {u : ι} (uv : u ≠ v) :
    Nat.find h ≤ orderOf (c u / c v) :=
  Nat.find_min' h (single_word uv)

/-- With exactly two places the collision depth is the Phase 18 order. -/
theorem two_places [Finite G] {w : ι} (wv : w ≠ v) (cover : ∀ u, u = v ∨ u = w)
    (h : ∃ s, 0 < s ∧ Word c v s) : Nat.find h = orderOf (c w / c v) := by
  apply le_antisymm (depth_le_order h wv)
  obtain ⟨pos,b,hv,hsum,hprod⟩ := Nat.find_spec h
  have off (x : ι) (hx : x ≠ w) : b x = 0 := by
    rcases cover x with rfl | rfl
    · exact hv
    · exact absurd rfl hx
  rw [Fintype.prod_eq_single w (fun x hx => by simp [off x hx])] at hprod
  rw [Fintype.sum_eq_single w off] at hsum
  rw [← hsum]
  exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hprod)

/-! Refinement. A label group mapping onto a coarser one separates at
least as deep. -/

variable {G' : Type*} [CommGroup G'] (c' : ι → G') (π : G' →* G)

omit [DecidableEq ι] in
theorem word_map (e : ∀ u, c u = π (c' u)) (s : ℕ) (w : Word c' v s) : Word c v s := by
  obtain ⟨b,hv,hsum,hprod⟩ := w
  refine ⟨b,hv,hsum,?_⟩
  have := congrArg π hprod
  simpa [map_prod, map_pow, map_div, ← e] using this

theorem refinement (e : ∀ u, c u = π (c' u)) (k : ℕ) (sep : Separated c v k) :
    Separated c' v k := by
  rw [separated_iff] at sep ⊢
  exact fun s hs hk w => sep s hs hk (word_map c' π e s w)

end MovingFrames.ZeroSum
