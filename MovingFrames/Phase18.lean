import MovingFrames.Phase15
import MovingFrames.Phase16
import MovingFrames.Phase17

namespace MovingFrames.Split.Fibre
open MovingFrames.FiniteTests
variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R] [Infinite R] {p : ℕ} (D : Fibre R ι p)

/-- A finite abelian label space can change with the exponent. The label
itself must distinguish the selected ideal from all others of that norm.
No character separation hypothesis is required. -/
theorem finite_factor {v : ι} {d e : ℕ → ℕ} (hv : (D.P v).absNorm = p)
    (L : D.LocalData v d) (M : D.LocalData v e) (m B : ℕ)
    (hd : d m ≤ B) (he : e m ≤ B)
    {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, Finite (G k)]
    (q : ∀ k, Ideal R → G k)
    (sep : ∀ k ≤ B, ∀ I : Ideal R, I.absNorm = p^k → I ≠ D.P v ^ k →
      q k (D.P v ^ k) ≠ q k I)
    (h : ∀ k ≤ B, ∀ f ∈ tests (q k),
      SameTail (twist (L.weight m) f) (twist (M.weight m) f)) :
    L.poly m = M.poly m := by
  obtain ⟨S,hs,hl⟩ := L.reciprocal m
  obtain ⟨U,hu,hr⟩ := M.reciprocal m
  apply finite_inverse (D := B) (by rwa [L.degree]) (by rwa [M.degree]) hl hr
  intro k hk
  rw [hs, hu]
  apply recover_weight _ (trivial_mem (q k)) (closed (q k)) _ _ _ _ _ (h k hk)
  · rw [map_pow, hv]; exact pow_ne_zero _ D.prime.ne_zero
  · intro I hn ne
    rw [map_pow, hv] at hn
    exact (separates _ _ _).mpr (sep k hk I hn ne)

/-- Specialize to actual ideal-class characters. A single analytic comparison
per character at each of three depths serves all the required exponents. -/
theorem class_count [Finite (ClassGroup R)] {v : ι} (hv : (D.P v).absNorm = p)
    (s t : List ℕ) (L : D.LocalData v (profile s)) (M : D.LocalData v (profile t))
    (m B : ℕ)
    (bound : ∀ j, m ≤ j → j ≤ m+2 → profile s j ≤ B ∧ profile t j ≤ B)
    (sep : ∀ k ≤ B, ∀ I : Ideal R, I.absNorm = p^k → I ≠ D.P v ^ k →
      idealClass (D.P v ^ k) ≠ idealClass I)
    (h : ∀ j, m ≤ j → j ≤ m+2 → ∀ f ∈ tests (idealClass (R := R)),
      SameTail (twist (L.weight j) f) (twist (M.weight j) f)) :
    s.count (m+1) = t.count (m+1) := by
  have eq (j : ℕ) (a : m ≤ j) (b : j ≤ m+2) : profile s j = profile t j := by
    obtain ⟨hs,ht⟩ := bound j a b
    rw [← L.degree, ← M.degree, D.finite_factor hv L M j B hs ht
      (G := fun _ => ClassGroup R) (fun _ => idealClass) sep (fun _ _ => h j a b)]
  rw [← recover s m, ← recover t m, eq m (by omega) (by omega),
    eq (m+1) (by omega) (by omega), eq (m+2) (by omega) (by omega)]

/-- If exactly two places lie above p, both of norm p, every competitor
is a mixed monomial in those two ideals. -/
theorem two_places {v w : ι} (cover : ∀ i, i = v ∨ i = w)
    (hv : (D.P v).absNorm = p) (hw : (D.P w).absNorm = p)
    (k : ℕ) (I : Ideal R) (hn : I.absNorm = p^k) :
    ∃ i j : ℕ, i+j = k ∧ I = D.P v ^ i * D.P w ^ j := by
  induction k generalizing I with
  | zero =>
    have e := Ideal.absNorm_eq_one_iff.mp (show I.absNorm = 1 by simpa using hn)
    exact ⟨0,0,rfl,by simp [e]⟩
  | succ k ih =>
    obtain ⟨Q,hQ,hp,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' D.prime I
      (by rw [hn, pow_succ']; exact dvd_mul_right _ _)
    obtain ⟨u,rfl⟩ := D.full Q hQ hp
    obtain ⟨J,rfl⟩ := hdiv
    have hu : (D.P u).absNorm = p := by
      rcases cover u with rfl | rfl
      · exact hv
      · exact hw
    rw [map_mul, hu, pow_succ'] at hn
    obtain ⟨i,j,e,rfl⟩ := ih J (Nat.eq_of_mul_eq_mul_left D.prime.pos hn)
    rcases cover u with rfl | rfl
    · exact ⟨i+1,j,by omega,by rw [pow_succ', mul_assoc]⟩
    · exact ⟨i,j+1,by omega,by rw [pow_succ', mul_left_comm]⟩

open scoped nonZeroDivisors

/-- One order test discharges the whole finite separation condition. -/
theorem order_test {v w : ι} (cover : ∀ i, i = v ∨ i = w)
    (hv : (D.P v).absNorm = p) (hw : (D.P w).absNorm = p)
    {B : ℕ} (big : B < orderOf (idealClass (D.P w) / idealClass (D.P v)))
    (k : ℕ) (hk : k ≤ B) (I : Ideal R) (hn : I.absNorm = p^k) (ne : I ≠ D.P v ^ k) :
    idealClass (D.P v ^ k) ≠ idealClass I := by
  obtain ⟨i,j,rfl,rfl⟩ := D.two_places cover hv hw k I hn
  have pos : j ≠ 0 := by intro e; subst j; simp at ne
  have nz (x : ι) (h : (D.P x).absNorm = p) : D.P x ∈ (Ideal R)⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro z
    rw [z] at h
    exact D.prime.ne_zero (by simpa using h.symm)
  let A : (Ideal R)⁰ := ⟨D.P v,nz v hv⟩
  let C : (Ideal R)⁰ := ⟨D.P w,nz w hw⟩
  intro eq
  change idealClass (A ^ (i+j)).val = idealClass (A^i * C^j).val at eq
  rw [class_on_nonzero, class_on_nonzero, map_pow, map_mul, map_pow, map_pow, pow_add] at eq
  apply pow_ne_one_of_lt_orderOf pos (lt_of_le_of_lt (by omega : j ≤ B) big)
  change (idealClass C.val / idealClass A.val) ^ j = 1
  rw [class_on_nonzero, class_on_nonzero, div_pow, div_eq_one]
  exact (mul_left_cancel eq).symm

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
theorem first_collision [Finite (ClassGroup R)] {v w : ι} (distinct : v ≠ w)
    (hv : (D.P v).absNorm = p) (hw : (D.P w).absNorm = p) :
    let n := orderOf (idealClass (D.P w) / idealClass (D.P v))
    0 < n ∧ D.P w ^ n ≠ D.P v ^ n ∧ (D.P w ^ n).absNorm = p^n ∧
      ∀ f ∈ tests (idealClass (R := R)), f (D.P w ^ n) = f (D.P v ^ n) := by
  intro n
  have hn : 0 < n := orderOf_pos _
  refine ⟨hn, ?_, by rw [map_pow,hw], ?_⟩
  · intro eq
    let _ := D.maxi v
    have le : D.P w ^ n ≤ D.P v := by
      rw [eq]
      exact (Ideal.IsPrime.pow_le_iff hn.ne').mpr le_rfl
    exact distinct (D.inj ((D.maxi w).eq_of_le (D.maxi v).ne_top
      ((Ideal.IsPrime.pow_le_iff hn.ne').mp le))).symm
  · have power (x : ι) (h : (D.P x).absNorm = p) :
        idealClass (D.P x ^ n) = idealClass (D.P x) ^ n := by
      have nz : D.P x ∈ (Ideal R)⁰ := by
        apply mem_nonZeroDivisors_iff_ne_zero.mpr
        intro z
        rw [z] at h
        exact D.prime.ne_zero (by simpa using h.symm)
      let A : (Ideal R)⁰ := ⟨D.P x,nz⟩
      change idealClass (A ^ n).val = idealClass A.val ^ n
      rw [class_on_nonzero, class_on_nonzero, map_pow]
    have e : (idealClass (D.P w) / idealClass (D.P v)) ^ n = 1 := pow_orderOf_eq_one _
    rw [div_pow, div_eq_one] at e
    rintro _ ⟨χ,rfl⟩
    simp only [power w hw, power v hv, e]

end MovingFrames.Split.Fibre
open MovingFrames.FiniteTests MovingFrames.Split.Fibre
#print axioms trivial_mem
#print axioms closed
#print axioms nonzero
#print axioms finite
#print axioms separates
#print axioms collision
#print axioms class_on_nonzero
#print axioms principal
#print axioms class_collision
#print axioms MovingFrames.finite_inverse
#print axioms finite_factor
#print axioms class_count
#print axioms two_places
#print axioms order_test
#print axioms first_collision
