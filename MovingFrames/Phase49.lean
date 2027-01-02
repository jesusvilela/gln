import MovingFrames.Phase48
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Phase 49. Every nilpotent operator on a finite-dimensional space has a Jordan basis. -/

namespace MovingFrames.Jordan
open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (N : Module.End K V)

/-- The chain family (i, j) ↦ Nʲ vᵢ, for j ≤ ℓᵢ. -/
def fam {ι : Type} (ℓ : ι → ℕ) (v : ι → V) : (Σ i, Fin (ℓ i + 1)) → V :=
  fun x => (N ^ (x.2 : ℕ)) (v x.1)

/-- W is spanned by independent N-chains. -/
def Chains (W : Submodule K V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → ℕ) (v : ι → V),
    LinearIndependent K (fam N ℓ v) ∧ span K (Set.range (fam N ℓ v)) = W ∧
      ∀ i, (N ^ (ℓ i + 1)) (v i) = 0

variable {N}

omit [FiniteDimensional K V] in
theorem pow_mem {W : Submodule K V} (hW : ∀ x ∈ W, N x ∈ W) (j : ℕ) {x : V} (hx : x ∈ W) :
    (N ^ j) x ∈ W := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hW _ ih

theorem chains_step (W : Submodule K V) (hW : ∀ x ∈ W, N x ∈ W) (h : Chains N (W.map N)) :
    Chains N W := by
  obtain ⟨ι, _, ℓ, w, hind, hspan, hnil⟩ := h
  have hmapW : ∀ y ∈ W.map N, y ∈ W := by
    rintro _ ⟨y, hy, rfl⟩; exact hW y hy
  have hw : ∀ i, w i ∈ W.map N := fun i =>
    hspan ▸ subset_span ⟨⟨i, 0⟩, by simp [fam]⟩
  choose v hvW hv using fun i => (hw i)
  let t : ι → V := fun i => fam N ℓ w ⟨i, Fin.last _⟩
  have ht : LinearIndependent K t :=
    hind.comp _ (fun a b h => (Sigma.mk.inj_iff.1 h).1)
  let K0 := W ⊓ LinearMap.ker N
  have htK : span K (Set.range t) ≤ K0 := by
    rw [span_le]; rintro _ ⟨i, rfl⟩
    refine ⟨pow_mem hW _ (hmapW _ (hw i)), ?_⟩
    show N ((N ^ ℓ i) (w i)) = 0
    rw [← Module.End.mul_apply, ← pow_succ', hnil]
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (span K (Set.range t))
  let C := Q ⊓ K0
  have hsup : span K (Set.range t) ⊔ C = K0 := by
    rw [← sup_inf_assoc_of_le Q htK, hQ.sup_eq_top, top_inf_eq]
  have hdis : Disjoint (span K (Set.range t)) C := hQ.disjoint.mono_right inf_le_left
  let b := Module.finBasis K C
  let u : Fin (finrank K C) → V := fun k => (b k : V)
  have hu : LinearIndependent K u := b.linearIndependent.map' C.subtype C.ker_subtype
  have hspanu : span K (Set.range u) = C := by
    have : Set.range u = C.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have htu : LinearIndependent K (Sum.elim t u) := ht.sum_type hu (by rw [hspanu]; exact hdis)
  have huK : ∀ k, u k ∈ K0 := fun k => (b k).2.2
  let ℓ' : ι ⊕ Fin (finrank K C) → ℕ := Sum.elim (fun i => ℓ i + 1) (fun _ => 0)
  let v' : ι ⊕ Fin (finrank K C) → V := Sum.elim v u
  have F1 : ∀ i (j : Fin (ℓ i + 1)),
      fam N ℓ' v' ⟨Sum.inl i, j.succ⟩ = fam N ℓ w ⟨i, j⟩ := by
    intro i j
    simp only [fam, Fin.val_succ, pow_succ, Module.End.mul_apply, v', Sum.elim_inl, hv]
  have F4 : ∀ i (j : Fin (ℓ i + 1)),
      N (fam N ℓ' v' ⟨Sum.inl i, j.castSucc⟩) = fam N ℓ w ⟨i, j⟩ := by
    intro i j
    show N ((N ^ (j : ℕ)) (v i)) = (N ^ (j : ℕ)) (w i)
    rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply, hv]
  have hNu : ∀ k, N (u k) = 0 := fun k => (huK k).2
  refine ⟨ι ⊕ Fin (finrank K C), inferInstance, ℓ', v', ?_, ?_, ?_⟩
  · -- independence
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have decomp : ∑ x, g x • fam N ℓ' v' x =
        ∑ i, g ⟨Sum.inl i, 0⟩ • v i +
        ∑ y : Σ i, Fin (ℓ i + 1), g ⟨Sum.inl y.1, y.2.succ⟩ • fam N ℓ w y +
        ∑ k, g ⟨Sum.inr k, 0⟩ • u k := by
      rw [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_sigma, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ]
        congr 1
        exact Finset.sum_congr rfl fun j _ => congrArg _ (F1 i j)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => j.elim0]
        simp [fam, v']
    rw [decomp] at hg
    -- apply N
    have hN := congrArg N hg
    simp only [map_add, map_sum, map_smul, hv, hNu, smul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hN
    let c : (Σ i, Fin (ℓ i + 1)) → K := fun y => g ⟨Sum.inl y.1, y.2.succ⟩
    let dd : (Σ i, Fin (ℓ i + 1)) → K := fun y =>
      Fin.cases (motive := fun _ => K) (g ⟨Sum.inl y.1, 0⟩) (fun j => c ⟨y.1, j.castSucc⟩) y.2
    have hNfam : ∀ y : Σ i, Fin (ℓ i + 1), N (fam N ℓ w y) = (N ^ ((y.2 : ℕ) + 1)) (w y.1) := by
      intro y; show N ((N ^ (y.2 : ℕ)) (w y.1)) = _
      rw [← Module.End.mul_apply, ← pow_succ']
    have hd : ∑ y, dd y • fam N ℓ w y = 0 := by
      rw [← hN, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [dd, Fin.cases_zero, Fin.cases_succ, hNfam, Fin.val_last, hnil, smul_zero,
        add_zero]
      congr 1
    have hd0 := (Fintype.linearIndependent_iff.1 hind) dd hd
    have ha : ∀ i, g ⟨Sum.inl i, 0⟩ = 0 := fun i => by
      simpa [dd] using hd0 ⟨i, 0⟩
    have hc : ∀ i (j : Fin (ℓ i)), c ⟨i, j.castSucc⟩ = 0 := fun i j => by
      simpa [dd] using hd0 ⟨i, j.succ⟩
    have hrest : ∑ x, (Sum.elim (fun i => c ⟨i, Fin.last _⟩) (fun k => g ⟨Sum.inr k, 0⟩) x) •
        Sum.elim t u x = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← hg]
      simp only [ha, zero_smul, Finset.sum_const_zero, zero_add]
      congr 1
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc]
      simp only [show ∀ j : Fin (ℓ i), g ⟨Sum.inl i, j.castSucc.succ⟩ = 0 from hc i, zero_smul,
        Finset.sum_const_zero, zero_add]
      rfl
    have hz := (Fintype.linearIndependent_iff.1 htu) _ hrest
    rintro ⟨i | k, j⟩
    · induction j using Fin.cases with
      | zero => exact ha i
      | succ j =>
        induction j using Fin.lastCases with
        | last => exact hz (Sum.inl i)
        | cast j => exact hc i j
    · induction j using Fin.cases with
      | zero => simpa using hz (Sum.inr k)
      | succ j => exact j.elim0
  · -- spanning
    have hle : span K (Set.range (fam N ℓ' v')) ≤ W := by
      rw [span_le]
      rintro _ ⟨⟨i | k, j⟩, rfl⟩
      · exact pow_mem hW _ (hvW i)
      · exact pow_mem hW _ (huK k).1
    refine le_antisymm hle fun x hx => ?_
    have hNx : N x ∈ span K (Set.range (fam N ℓ w)) := hspan ▸ mem_map_of_mem hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hNx
    let y := ∑ z : Σ i, Fin (ℓ i + 1), c z • fam N ℓ' v' ⟨Sum.inl z.1, z.2.castSucc⟩
    have hy : y ∈ span K (Set.range (fam N ℓ' v')) :=
      Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (subset_span ⟨_, rfl⟩)
    have hK0 : x - y ∈ K0 := by
      refine ⟨W.sub_mem hx (hle hy), ?_⟩
      show N (x - y) = 0
      simp only [y, map_sub, map_sum, map_smul, F4, hc, sub_self]
    have hK0le : K0 ≤ span K (Set.range (fam N ℓ' v')) := by
      rw [← hsup]
      refine sup_le ?_ fun z hz => ?_
      · rw [span_le]
        rintro _ ⟨i, rfl⟩
        exact subset_span ⟨⟨Sum.inl i, (Fin.last _).succ⟩, F1 i _⟩
      · rw [← hspanu] at hz
        refine (span_le.2 ?_) hz
        rintro _ ⟨k, rfl⟩
        exact subset_span ⟨⟨Sum.inr k, 0⟩, by simp [fam, v']⟩
    have := Submodule.add_mem _ hy (hK0le hK0)
    rwa [add_sub_cancel] at this
  · rintro (i | k)
    · show (N ^ (ℓ i + 1 + 1)) (v i) = 0
      rw [pow_succ, Module.End.mul_apply, hv, hnil]
    · show (N ^ (0 + 1)) (u k) = 0
      rw [zero_add, pow_one, hNu]

/-- Every N-stable W with Nᵏ(W) = 0 is spanned by independent chains. -/
theorem chains_of_pow (k : ℕ) : ∀ W : Submodule K V, (∀ x ∈ W, N x ∈ W) →
    W.map (N ^ k) = ⊥ → Chains N W := by
  induction k with
  | zero =>
    intro W _ h
    rw [pow_zero, Module.End.one_eq_id, Submodule.map_id] at h
    subst h
    exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, linearIndependent_empty_type,
      by simp, fun i => i.elim⟩
  | succ k ih =>
    intro W hW h
    apply chains_step W hW
    refine ih _ ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩; exact mem_map_of_mem (hW y hy)
    · rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ]; exact h

/-- P78: every nilpotent operator has a Jordan basis. -/
theorem exists_jordan {n : ℕ} (hN : N ^ n = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ) (b : Basis (Σ i, Fin (len i)) K V),
      IsJordan len N b := by
  obtain ⟨ι, _, ℓ, v, hind, hspan, hnil⟩ :=
    chains_of_pow n ⊤ (fun _ _ => trivial) (by rw [hN]; simp)
  refine ⟨ι, inferInstance, fun i => ℓ i + 1, Basis.mk hind (by rw [hspan]), ?_⟩
  rintro ⟨i, j⟩
  rw [Basis.mk_apply]
  unfold step
  split_ifs with h
  · simp only [Basis.mk_apply, fam]
    rw [← Module.End.mul_apply, ← pow_succ']
  · have hj : (j : ℕ) = ℓ i := by simp at h; omega
    simp only [fam, hj]
    rw [← Module.End.mul_apply, ← pow_succ', hnil]

end MovingFrames.Jordan

open MovingFrames.Jordan
#print axioms chains_step
#print axioms exists_jordan
