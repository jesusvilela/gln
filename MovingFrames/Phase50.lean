import MovingFrames.Phase39
import MovingFrames.Phase49

/-! Phase 50. Kernel profiles classify nilpotent operators up to GL-conjugacy. -/

namespace MovingFrames.Jordan
open Module Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- P79a: ranks of powers from the shape of a Jordan basis. -/
theorem rank_pow_jordan {ι : Type} [Fintype ι] {len : ι → ℕ} {N : Module.End K V}
    {b : Basis (Σ i, Fin (len i)) K V} (h : IsJordan len N b) (m : ℕ) :
    finrank K (LinearMap.range (N ^ m)) = ∑ i, (len i - m) := by
  let g : (Σ i, Fin (len i - m)) → (Σ i, Fin (len i)) :=
    fun x => ⟨x.1, ⟨x.2.val + m, by have := x.2.isLt; omega⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    have := congrArg Fin.val (eq_of_heq e)
    simp only at this
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl
  have hr : LinearMap.range (N ^ m) = span K (Set.range (b ∘ g)) := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, span_le]
      rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      rw [pow_jordan len h]
      split_ifs with hj
      · exact subset_span ⟨⟨i, ⟨j.val, by omega⟩⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      have hj : j.val + m < len i := by have := j.isLt; omega
      refine ⟨b ⟨i, ⟨j.val, by omega⟩⟩, ?_⟩
      rw [pow_jordan len h]
      simp only [hj, ↓reduceDIte]
      rfl
  rw [hr, finrank_span_eq_card (b.linearIndependent.comp g hg), Fintype.card_sigma]
  simp

/-- The number of chains of length exactly m + 1, read from three tail sums. -/
theorem count_eq {ι : Type} [Fintype ι] (len : ι → ℕ) (m : ℕ) :
    Fintype.card {i // len i = m + 1} + 2 * ∑ i, (len i - (m + 1)) =
      ∑ i, (len i - m) + ∑ i, (len i - (m + 2)) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- P79b: tail sums determine the shape. -/
theorem shape_unique {ι ι' : Type} [Fintype ι] [Fintype ι'] (len : ι → ℕ) (len' : ι' → ℕ)
    (pos : ∀ i, 0 < len i) (pos' : ∀ i, 0 < len' i)
    (h : ∀ m, ∑ i, (len i - m) = ∑ i, (len' i - m)) :
    ∃ σ : ι ≃ ι', ∀ i, len' (σ i) = len i := by
  classical
  have hc : ∀ k, Nonempty ({i // len i = k} ≃ {i // len' i = k}) := by
    intro k
    rw [← Fintype.card_eq]
    cases k with
    | zero =>
      have : IsEmpty {i // len i = 0} := ⟨fun x => (pos x.1).ne' x.2⟩
      have : IsEmpty {i // len' i = 0} := ⟨fun x => (pos' x.1).ne' x.2⟩
      simp
    | succ m =>
      have e := count_eq len m
      have e' := count_eq len' m
      rw [h, h, h] at e
      omega
  exact ⟨Equiv.ofFiberEquiv fun k => (hc k).some, fun i => Equiv.ofFiberEquiv_map _ i⟩

/-- Relabelling the chains of a Jordan basis. -/
theorem jordan_relabel {ι ι' : Type} (σ : ι ≃ ι') {len' : ι' → ℕ} {N : Module.End K V}
    {b : Basis (Σ i, Fin (len' i)) K V} (h : IsJordan len' N b) :
    IsJordan (fun i => len' (σ i)) N
      (b.reindex (Equiv.sigmaCongrLeft (β := fun i => Fin (len' i)) σ).symm) := by
  rintro ⟨i, j⟩
  have hx : ∀ (i : ι) (j : Fin (len' (σ i))),
      (b.reindex (Equiv.sigmaCongrLeft (β := fun i => Fin (len' i)) σ).symm) ⟨i, j⟩ =
        b ⟨σ i, j⟩ := by
    intro i j; rw [Basis.reindex_apply]; rfl
  rw [hx, h]
  unfold step
  by_cases hj : j.val + 1 < len' (σ i)
  · simp only [hj, ↓reduceDIte, hx]
  · simp only [hj, ↓reduceDIte]

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- Existence with positive chain lengths. -/
theorem exists_jordan_pos {N : Module.End K V} {n : ℕ} (hN : N ^ n = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ) (b : Basis (Σ i, Fin (len i)) K V),
      (∀ i, 0 < len i) ∧ IsJordan len N b := by
  obtain ⟨ι, _, len, b, h⟩ := exists_jordan hN
  classical
  -- discard the empty chains
  let e : (Σ i : {i // 0 < len i}, Fin (len i.1)) ≃ Σ i, Fin (len i) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.pos⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨{i // 0 < len i}, inferInstance, fun i => len i.1, b.reindex e.symm, fun i => i.2, ?_⟩
  rintro ⟨i, j⟩
  have hx : ∀ (i : {i // 0 < len i}) (j : Fin (len i.1)),
      (b.reindex e.symm) ⟨i, j⟩ = b ⟨i.1, j⟩ := by
    intro i j; rw [Basis.reindex_apply]; rfl
  rw [hx, h]
  unfold step
  by_cases hj : j.val + 1 < len i.1
  · simp only [hj, ↓reduceDIte, hx]
  · simp only [hj, ↓reduceDIte]

/-- Equal ranks of all powers give a conjugating equivalence. -/
theorem conj_of_ranks {N : Module.End K V} {N' : Module.End K W} {n n' : ℕ}
    (hN : N ^ n = 0) (hN' : N' ^ n' = 0)
    (h : ∀ m, finrank K (LinearMap.range (N ^ m)) = finrank K (LinearMap.range (N' ^ m))) :
    ∃ e : V ≃ₗ[K] W, e.conj N = N' := by
  obtain ⟨ι, _, len, b, pos, hb⟩ := exists_jordan_pos hN
  obtain ⟨ι', _, len', b', pos', hb'⟩ := exists_jordan_pos hN'
  obtain ⟨σ, hσ⟩ := shape_unique len len' pos pos' fun m => by
    rw [← rank_pow_jordan hb, ← rank_pow_jordan hb', h]
  obtain rfl : (fun i => len' (σ i)) = len := funext hσ
  exact ⟨_, conj_of_jordan _ hb (jordan_relabel σ hb')⟩

/-- P79c: nilpotent operators are GL-conjugate iff their kernel profiles agree. -/
theorem nilpotent_classification {N N' : Module.End K V} {n n' : ℕ}
    (hN : N ^ n = 0) (hN' : N' ^ n' = 0) :
    (∃ e : V ≃ₗ[K] V, e.conj N = N') ↔
      ∀ m, finrank K (LinearMap.ker (N ^ m)) = finrank K (LinearMap.ker (N' ^ m)) := by
  constructor
  · rintro ⟨e, rfl⟩ m
    rw [Canon.conj_pow, Canon.ker_conj, LinearEquiv.finrank_map_eq]
  · intro h
    refine conj_of_ranks hN hN' fun m => ?_
    have a := LinearMap.finrank_range_add_finrank_ker (N ^ m)
    have a' := LinearMap.finrank_range_add_finrank_ker (N' ^ m)
    have := h m
    omega

end MovingFrames.Jordan

open MovingFrames.Jordan
#print axioms rank_pow_jordan
#print axioms shape_unique
#print axioms conj_of_ranks
#print axioms nilpotent_classification
