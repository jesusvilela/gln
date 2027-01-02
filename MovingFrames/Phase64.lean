import MovingFrames.Phase63

/-! Phase 64. Exactly which moduli attain the depth bound of Phases 21 and 24.
Write (2+i)^j = a + b i. For M prime to 5 the labels of (2+i)^j and (2−i)^j agree iff M divides
2a, 2b, a + b or a − b: these are the contents of (2+i)^j u − (2−i)^j for the four units u. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre
variable {M : ℤ}

/-- Two ray labels agree iff the elements agree modulo M up to a global unit. -/
theorem ray_eq_iff {x y : GaussianInt} (hx : IsUnit (mk M x)) (hy : IsUnit (mk M y)) :
    ray x hx = ray y hy ↔ ∃ u : GaussianIntˣ, mk M (x * u) = mk M y := by
  unfold ray
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨u, hu⟩
    have e := congrArg Units.val hu
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, Units.val_mul] at e
    refine ⟨u, ?_⟩
    rw [map_mul, e, ← mul_assoc, IsUnit.mul_val_inv, one_mul, IsUnit.unit_spec]
  · rintro ⟨u, hu⟩
    refine ⟨u, Units.ext ?_⟩
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, Units.val_mul,
      IsUnit.unit_spec]
    rw [← hu, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

theorem mk_eq_iff (x y : GaussianInt) : mk M x = mk M y ↔ M ∣ (x - y).re ∧ M ∣ (x - y).im := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Zsqrtd.intCast_dvd]

/-- The four units of ℤ[i]. -/
theorem unit_cases (u : GaussianIntˣ) : (u : GaussianInt) = ⟨1, 0⟩ ∨ (u : GaussianInt) = ⟨-1, 0⟩ ∨
    (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have h := (Zsqrtd.norm_eq_one_iff' (by norm_num) (u : GaussianInt)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at h
  obtain ⟨r, hr⟩ : ∃ r, r = (u : GaussianInt).re := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = (u : GaussianInt).im := ⟨_, rfl⟩
  rw [← hr, ← hi] at h
  have e : (u : GaussianInt) = ⟨r, i⟩ := Zsqrtd.ext hr.symm hi.symm
  rw [e]
  have h' : r * r + i * i = 1 := by linarith
  clear e hr hi
  have r0 : -1 ≤ r := by nlinarith [mul_self_nonneg i]
  have r1 : r ≤ 1 := by nlinarith [mul_self_nonneg i]
  have i0 : -1 ≤ i := by nlinarith [mul_self_nonneg r]
  have i1 : i ≤ 1 := by nlinarith [mul_self_nonneg r]
  interval_cases r <;> interval_cases i <;> first | (norm_num at h'; done) | simp

/-- The element i as a unit. -/
def unitI : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

theorem conv {X Y : ℤ} (h : M ∣ Y) (e : X = Y ∨ X = -Y) : M ∣ X := by
  rcases e with e | e <;> rw [e]
  · exact h
  · exact dvd_neg.mpr h

theorem conv' {X Y : ℤ} (h : M ∣ X) (e : X = Y ∨ X = -Y) : M ∣ Y := by
  rcases e with e | e <;> rw [e] at h
  · exact h
  · exact dvd_neg.mp h

/-- P108: the collision criterion at depth j. -/
theorem collide_iff (h5 : IsCoprime M 5) (j : ℕ) :
    idealLabel M (fibre.P 0 ^ j) = idealLabel M (fibre.P 1 ^ j) ↔
      M ∣ 2 * (v0 ^ j).re ∨ M ∣ 2 * (v0 ^ j).im ∨ M ∣ (v0 ^ j).re + (v0 ^ j).im ∨
        M ∣ (v0 ^ j).re - (v0 ^ j).im := by
  obtain ⟨z, hz⟩ : ∃ z, z = v0 ^ j := ⟨_, rfl⟩
  have hw : w0 ^ j = star z := by rw [w0_pow, hz]
  have P0 : fibre.P 0 ^ j = Ideal.span {z} := by rw [hz, ← Ideal.span_singleton_pow]; rfl
  have P1 : fibre.P 1 ^ j = Ideal.span {star z} := by rw [← hw, ← Ideal.span_singleton_pow]; rfl
  have uz : IsUnit (mk M z) := by rw [hz, map_pow]; exact (unit_mod h5 v0 w0 product).pow _
  have us : IsUnit (mk M (star z)) := by
    rw [← hw, map_pow]; exact (unit_mod (M := M) h5 w0 v0 (by rw [mul_comm]; exact product)).pow _
  rw [P0, P1, idealLabel_span _ uz, idealLabel_span _ us, ray_eq_iff, ← hz]
  have key (p q : ℤ) : (z * ⟨p, q⟩ - star z).re = z.re * p - z.im * q - z.re ∧
      (z * ⟨p, q⟩ - star z).im = z.re * q + z.im * p + z.im := by
    constructor <;> (simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_star, Zsqrtd.im_star]; ring)
  have v1 : ((1 : GaussianIntˣ) : GaussianInt) = ⟨1, 0⟩ := rfl
  have vm : ((-1 : GaussianIntˣ) : GaussianInt) = ⟨-1, 0⟩ := rfl
  have vi : ((unitI : GaussianIntˣ) : GaussianInt) = ⟨0, 1⟩ := rfl
  have vj : ((unitI⁻¹ : GaussianIntˣ) : GaussianInt) = ⟨0, -1⟩ := rfl
  constructor
  · rintro ⟨u, hu⟩
    rw [mk_eq_iff] at hu
    obtain ⟨hre, him⟩ := hu
    rcases unit_cases u with e | e | e | e <;> rw [e, (key _ _).1] at hre <;> rw [e, (key _ _).2] at him
    · exact Or.inr (Or.inl (conv' him (Or.inl (by ring))))
    · exact Or.inl (conv' hre (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (conv' him (Or.inl (by ring)))))
    · exact Or.inr (Or.inr (Or.inr (conv' hre (Or.inr (by ring)))))
  · intro h
    rcases h with h | h | h | h
    · refine ⟨-1, (mk_eq_iff _ _).2 ⟨?_, ?_⟩⟩ <;> rw [vm]
      · rw [(key _ _).1]; exact conv h (Or.inr (by ring))
      · rw [(key _ _).2]; exact conv (dvd_zero M) (Or.inl (by ring))
    · refine ⟨1, (mk_eq_iff _ _).2 ⟨?_, ?_⟩⟩ <;> rw [v1]
      · rw [(key _ _).1]; exact conv (dvd_zero M) (Or.inl (by ring))
      · rw [(key _ _).2]; exact conv h (Or.inl (by ring))
    · refine ⟨unitI, (mk_eq_iff _ _).2 ⟨?_, ?_⟩⟩ <;> rw [vi]
      · rw [(key _ _).1]; exact conv h (Or.inr (by ring))
      · rw [(key _ _).2]; exact conv h (Or.inl (by ring))
    · refine ⟨unitI⁻¹, (mk_eq_iff _ _).2 ⟨?_, ?_⟩⟩ <;> rw [vj]
      · rw [(key _ _).1]; exact conv h (Or.inr (by ring))
      · rw [(key _ _).2]; exact conv h (Or.inr (by ring))

/-- P109: at the first depth the bound does not cover, some ideal of the same norm shares the label
of (2+i)^(B+1) iff M divides one of the four numbers. Only (2−i)^(B+1) can do so. With Phase 24
this classifies exactly the moduli for which the bound is attained. -/
theorem tight_iff (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M) :
    (∃ I : Ideal GaussianInt, I.absNorm = 5 ^ (B + 1) ∧ I ≠ fibre.P 0 ^ (B + 1) ∧
      idealLabel M (fibre.P 0 ^ (B + 1)) = idealLabel M I) ↔
      M ∣ 2 * (v0 ^ (B + 1)).re ∨ M ∣ 2 * (v0 ^ (B + 1)).im ∨
        M ∣ (v0 ^ (B + 1)).re + (v0 ^ (B + 1)).im ∨ M ∣ (v0 ^ (B + 1)).re - (v0 ^ (B + 1)).im := by
  rw [← collide_iff h5]
  constructor
  · rintro ⟨I, hn, ne, e⟩
    obtain ⟨a, hsum, rfl⟩ := fibre.monomials split (B + 1) I hn
    rw [← monoIdeal_single, idealLabel_mono h5, idealLabel_mono h5, mono_single] at e
    have ha : a 0 + a 1 = B + 1 := by simpa [Fin.sum_univ_two] using hsum
    have hm : mono (label h5) a = label h5 0 ^ a 0 * label h5 1 ^ a 1 := by
      simp [mono, Fin.prod_univ_two]
    rw [hm] at e
    have c : label h5 1 ^ a 1 = label h5 0 ^ a 1 := by
      rw [← ha, pow_add] at e
      have := congrArg (fun t => (label h5 0 ^ a 0)⁻¹ * t) e
      simp only [inv_mul_cancel_left] at this
      exact this.symm
    have a1 : a 1 = B + 1 := by
      by_contra hne
      have a1pos : a 1 ≠ 0 := by
        intro h0
        apply ne
        have : a = Pi.single 0 (B + 1) := by
          funext x
          fin_cases x
          · simp; omega
          · simpa using h0
        rw [this, monoIdeal_single]
      have sep := ray_separated h5 big (a 1) (by omega) (Pi.single 1 (a 1)) (sum_single _ _) (by
        intro h
        have := congrFun h 1
        simp at this
        omega)
      rw [mono_single] at sep
      exact sep c
    rw [a1] at c
    rw [← monoIdeal_single, ← monoIdeal_single, idealLabel_mono h5, idealLabel_mono h5,
      mono_single, mono_single]
    exact c.symm
  · intro e
    exact ⟨_, by rw [map_pow, split 1], fun h => powers_ne (Nat.succ_ne_zero B) h.symm, e⟩

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms collide_iff
#print axioms tight_iff
