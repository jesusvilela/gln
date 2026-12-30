import MovingFrames.Phase13
import MovingFrames.Phase14

namespace MovingFrames.Split.Fibre
variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R] {p : ℕ} (D : Fibre R ι p)

noncomputable def twist (b f : Ideal R → ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := R) n).toFinset, b I * f I

theorem principal_twist (a : R) (b : Ideal R → ℂ) :
    twist b (D.mask a) = D.sieve a b := by
  classical
  funext n
  unfold twist sieve
  apply Finset.sum_congr rfl
  intro I _
  by_cases h : D.keep a I <;> simp [D.mask_apply, h]

variable [Infinite R]
/-- At each norm the available tests may vary. Only the target needs
to be distinguishable from its competitors. -/
theorem recover_weight (T : Set (Ideal R → ℂ)) (one : 1 ∈ T)
    (mul : ∀ f ∈ T, ∀ g ∈ T, f*g ∈ T)
    (a b : Ideal R → ℂ) (I : Ideal R) (hn : I.absNorm ≠ 0)
    (sep : ∀ J : Ideal R, J.absNorm = I.absNorm → J ≠ I → ∃ f ∈ T, f I ≠ f J)
    (h : ∀ f ∈ T, SameTail (twist a f) (twist b f)) : a I = b I := by
  apply Twists.read_one T one mul I
    (Ideal.finite_setOfPred_absNorm_eq (S := R) I.absNorm).toFinset (by simp)
  · exact fun J hJ => sep J (by simpa using hJ)
  · intro f hf
    obtain ⟨hl,hr,he⟩ := h f hf
    exact LSeries.eq_of_LSeries_eventually_eq hl hr he hn

/-- All competitor separations can be witnessed by the same mask.
This is the deletion case, independent of the existence of unit twists. -/
theorem mask_separates {v : ι} {a : R} (ha : Selects D.P v a)
    (hv : (D.P v).absNorm = p) (k : ℕ) (J : Ideal R)
    (hn : J.absNorm = p^k) (hne : J ≠ D.P v ^ k) :
    D.mask a (D.P v ^ k) ≠ D.mask a J := by
  classical
  have bad : ¬ D.keep a J := fun ok => hne (D.only_power ha hv k J hn ok)
  simp [mask_apply, bad, D.powers ha k]

theorem twisted_factor {v : ι} {d e : ℕ → ℕ} (hv : (D.P v).absNorm = p)
    (L : D.LocalData v d) (M : D.LocalData v e) (m : ℕ)
    (T : ℕ → Set (Ideal R → ℂ)) (one : ∀ k, 1 ∈ T k)
    (mul : ∀ k, ∀ f ∈ T k, ∀ g ∈ T k, f*g ∈ T k)
    (sep : ∀ k, ∀ J : Ideal R, J.absNorm = p^k → J ≠ D.P v ^ k →
      ∃ f ∈ T k, f (D.P v ^ k) ≠ f J)
    (h : ∀ k, ∀ f ∈ T k, SameTail (twist (L.weight m) f) (twist (M.weight m) f)) :
    L.poly m = M.poly m := by
  obtain ⟨S,hs,hl⟩ := L.reciprocal m
  obtain ⟨U,hu,hr⟩ := M.reciprocal m
  have eq : S = U := by
    ext k
    rw [hs, hu]
    apply recover_weight (T k) (one k) (mul k) _ _ _ _ _ (h k)
    · rw [map_pow, hv]; exact pow_ne_zero _ D.prime.ne_zero
    · rw [map_pow, hv]; exact sep k
  subst U
  apply Polynomial.coe_injective ℂ
  calc
    (L.poly m : PowerSeries ℂ) = L.poly m * (S * (M.poly m : PowerSeries ℂ)) := by
      rw [mul_comm S, hr, mul_one]
    _ = M.poly m := by rw [← mul_assoc, hl, one_mul]

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
/-- Pullbacks of rational tests see the same norm at both places. -/
theorem norm_blind {v w : ι} (hv : (D.P v).absNorm = p) (hw : (D.P w).absNorm = p)
    (ne : v ≠ w) (T : Set (Ideal R → ℂ))
    (pull : ∀ f ∈ T, ∃ g : ℕ → ℂ, ∀ I, f I = g I.absNorm) :
    D.P v ≠ D.P w ∧ ∀ f ∈ T, f (D.P v) = f (D.P w) := by
  refine ⟨D.inj.ne ne, ?_⟩
  intro f hf
  obtain ⟨g,hg⟩ := pull f hf
  rw [hg, hg, hv, hw]

/-- Three depths suffice for the multiplicity of one length. Each exponent
and depth can use its own family, under the stated analytic comparisons. -/
theorem twisted_count {v : ι} (hv : (D.P v).absNorm = p)
    (s t : List ℕ) (L : D.LocalData v (profile s)) (M : D.LocalData v (profile t))
    (m : ℕ) (T : ℕ → ℕ → Set (Ideal R → ℂ)) (one : ∀ j k, 1 ∈ T j k)
    (mul : ∀ j k, ∀ f ∈ T j k, ∀ g ∈ T j k, f*g ∈ T j k)
    (sep : ∀ j k, ∀ J : Ideal R, J.absNorm = p^k → J ≠ D.P v ^ k →
      ∃ f ∈ T j k, f (D.P v ^ k) ≠ f J)
    (h : ∀ j, m ≤ j → j ≤ m+2 → ∀ k, ∀ f ∈ T j k,
      SameTail (twist (L.weight j) f) (twist (M.weight j) f)) :
    s.count (m+1) = t.count (m+1) := by
  have eq (j : ℕ) (a : m ≤ j) (b : j ≤ m+2) : profile s j = profile t j := by
    rw [← L.degree, ← M.degree,
      D.twisted_factor hv L M j (T j) (one j) (mul j) (sep j) (h j a b)]
  rw [← recover s m, ← recover t m, eq m (by omega) (by omega),
    eq (m+1) (by omega) (by omega), eq (m+2) (by omega) (by omega)]

#print axioms away
#print axioms mask
#print axioms mask_apply
#print axioms excluded
#print axioms MovingFrames.Twists.distinguish
#print axioms MovingFrames.Twists.read_one
#print axioms principal_twist
#print axioms recover_weight
#print axioms mask_separates
#print axioms twisted_factor
#print axioms norm_blind
#print axioms twisted_count
end MovingFrames.Split.Fibre
