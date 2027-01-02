import MovingFrames.Phase18
import MovingFrames.Phase19

/-! Phase 20. In a fibre where every place has norm p, every ideal of norm
pᵏ is a monomial in the places. The zero-sum criterion of Phase 19 then
governs ideal-class separation at every depth, for any number of places. -/

namespace MovingFrames.Split.Fibre
open MovingFrames.FiniteTests MovingFrames.ZeroSum
open scoped nonZeroDivisors
variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] {p : ℕ} (D : Fibre R ι p)

/-- The ideal with exponent vector a. -/
def monoIdeal [Fintype ι] (a : ι → ℕ) : Ideal R := ∏ u, D.P u ^ a u

theorem monoIdeal_add [Fintype ι] (a b : ι → ℕ) :
    D.monoIdeal (a + b) = D.monoIdeal a * D.monoIdeal b := by
  simp [monoIdeal, pow_add, Finset.prod_mul_distrib]

theorem nonzero [Module.Free ℤ R] [Module.Finite ℤ R] [Infinite R] {x : ι} (h : (D.P x).absNorm = p) : D.P x ∈ (Ideal R)⁰ := by
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro z
  rw [z] at h
  exact D.prime.ne_zero (by simpa using h.symm)

variable [Fintype ι] [DecidableEq ι]

theorem monoIdeal_single (u : ι) (n : ℕ) : D.monoIdeal (Pi.single u n) = D.P u ^ n := by
  unfold monoIdeal
  rw [Fintype.prod_eq_single u (fun x hx => by simp [hx])]
  simp

variable [Module.Free ℤ R] [Module.Finite ℤ R] [Infinite R]

/-- Every ideal of norm pᵏ is a monomial of total degree k. -/
theorem monomials (split : ∀ u, (D.P u).absNorm = p) (k : ℕ) (I : Ideal R)
    (hn : I.absNorm = p^k) : ∃ a : ι → ℕ, ∑ u, a u = k ∧ I = D.monoIdeal a := by
  induction k generalizing I with
  | zero =>
    have e := Ideal.absNorm_eq_one_iff.mp (show I.absNorm = 1 by simpa using hn)
    exact ⟨0, by simp, by simp [monoIdeal, e, Ideal.top_pow]⟩
  | succ k ih =>
    obtain ⟨Q,hQ,hp,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' D.prime I
      (by rw [hn, pow_succ']; exact dvd_mul_right _ _)
    obtain ⟨u,rfl⟩ := D.full Q hQ hp
    obtain ⟨J,rfl⟩ := hdiv
    rw [map_mul, split u, pow_succ'] at hn
    obtain ⟨a,e,rfl⟩ := ih J (Nat.eq_of_mul_eq_mul_left D.prime.pos hn)
    refine ⟨a + Pi.single u 1, ?_, ?_⟩
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, e, sum_single]
    · rw [monoIdeal_add, monoIdeal_single, pow_one, mul_comm]

omit [DecidableEq ι] in
/-- The ideal class of a monomial is the monomial in the classes. -/
theorem class_mono (split : ∀ u, (D.P u).absNorm = p) (a : ι → ℕ) :
    idealClass (D.monoIdeal a) = mono (fun u => idealClass (D.P u)) a := by
  let A : ι → (Ideal R)⁰ := fun u => ⟨D.P u, D.nonzero (split u)⟩
  have e : D.monoIdeal a = ((∏ u, A u ^ a u : (Ideal R)⁰) : Ideal R) := by
    simp [monoIdeal, A]
  rw [e, class_on_nonzero, map_prod]
  unfold mono
  apply Finset.prod_congr rfl
  intro u _
  rw [map_pow, ← class_on_nonzero]

/-- No short zero-sum word means every competitor up to depth B is separated
by ideal-class characters. This is the premise of Phase 18's `class_count`. -/
theorem word_test (split : ∀ u, (D.P u).absNorm = p) {v : ι} {B : ℕ}
    (none : ∀ s, 0 < s → s ≤ B → ¬ Word (fun u => idealClass (D.P u)) v s)
    (k : ℕ) (hk : k ≤ B) (I : Ideal R) (hn : I.absNorm = p^k) (ne : I ≠ D.P v ^ k) :
    idealClass (D.P v ^ k) ≠ idealClass I := by
  obtain ⟨a,hsum,rfl⟩ := D.monomials split k I hn
  have sep := (separated_iff (fun u => idealClass (D.P u)) v k).mpr
    (fun s hs hsk => none s hs (hsk.trans hk))
  intro eq
  apply sep a hsum (fun e => ne (by rw [e, monoIdeal_single]))
  rw [← D.class_mono split, ← eq, ← D.monoIdeal_single, D.class_mono split, mono_single]

/-- The chain count of Phase 18 with its separation premise replaced by the
absence of zero-sum words of length at most B. -/
theorem word_count [Finite (ClassGroup R)] (split : ∀ u, (D.P u).absNorm = p) {v : ι}
    (s t : List ℕ) (L : D.LocalData v (profile s)) (M : D.LocalData v (profile t))
    (m B : ℕ)
    (bound : ∀ j, m ≤ j → j ≤ m+2 → profile s j ≤ B ∧ profile t j ≤ B)
    (none : ∀ n, 0 < n → n ≤ B → ¬ Word (fun u => idealClass (D.P u)) v n)
    (h : ∀ j, m ≤ j → j ≤ m+2 → ∀ f ∈ tests (idealClass (R := R)),
      SameTail (twist (L.weight j) f) (twist (M.weight j) f)) :
    s.count (m+1) = t.count (m+1) :=
  D.class_count (split v) s t L M m B bound (D.word_test split none) h

/-- A zero-sum word of length s produces a distinct ideal of norm pˢ that no
ideal-class character distinguishes from the target power. -/
theorem word_collision (split : ∀ u, (D.P u).absNorm = p) {v : ι} {s : ℕ} (hs : 0 < s)
    (w : Word (fun u => idealClass (D.P u)) v s) :
    ∃ I : Ideal R, I.absNorm = p^s ∧ I ≠ D.P v ^ s ∧
      ∀ f ∈ tests (idealClass (R := R)), f I = f (D.P v ^ s) := by
  obtain ⟨b,hv,hsum,hprod⟩ := w
  refine ⟨D.monoIdeal b, ?_, ?_, ?_⟩
  · simp only [monoIdeal, map_prod, map_pow, split]
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  · obtain ⟨u,hu⟩ : ∃ u, b u ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hsum
      omega
    have uv : u ≠ v := by rintro rfl; exact hu hv
    intro eq
    have le : D.P v ^ s ≤ D.P u := by
      rw [← eq]
      exact (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ u))).trans
        (Ideal.pow_le_self hu)
    let _ := D.maxi u
    exact uv (D.inj ((D.maxi v).eq_of_le (D.maxi u).ne_top
      ((Ideal.IsPrime.pow_le_iff hs.ne').mp le))).symm
  · have e : idealClass (D.monoIdeal b) = idealClass (D.P v ^ s) := by
      rw [ratio, hsum, div_eq_one] at hprod
      rw [D.class_mono split, hprod, ← D.monoIdeal_single, D.class_mono split, mono_single]
    rintro _ ⟨χ,rfl⟩
    simp only [e]

end MovingFrames.Split.Fibre

open MovingFrames.ZeroSum MovingFrames.Split
#print axioms separated_iff
#print axioms separated_iff_lt
#print axioms depth_le_order
#print axioms MovingFrames.ZeroSum.two_places
#print axioms refinement
#print axioms Fibre.monomials
#print axioms Fibre.class_mono
#print axioms Fibre.word_test
#print axioms Fibre.word_count
#print axioms Fibre.word_collision
