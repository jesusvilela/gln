import MovingFrames.Phase57

/-! Phase 58. Every Jordan type allowed by Phase 57 occurs, for a form built to fit it. -/

namespace MovingFrames.Parity
open Module MovingFrames.Jordan

variable {K : Type*} [Field K]

theorem exists_pairing (F : Type) [Fintype F] (h : Even (Fintype.card F)) :
    ∃ (t : F → F) (s : F → ℤˣ), (∀ x, t (t x) = x) ∧ ∀ x, s (t x) = -s x := by
  obtain ⟨k, hk⟩ := h
  have e : F ≃ Fin k ⊕ Fin k := Fintype.equivOfCardEq (by simp [hk])
  refine ⟨fun x => e.symm (e x).swap, fun x => Sum.elim (fun _ => 1) (fun _ => -1) (e x),
    fun x => by simp, fun x => ?_⟩
  simp only [Equiv.apply_symm_apply]
  rcases e x with a | a <;> simp

/-- An involution of the blocks preserving size, with signs of the required parity. -/
theorem exists_tau {ι : Type} [Fintype ι] (len : ι → ℕ) (ε : ℤˣ)
    (h : ∀ d, d ≠ 0 → ε * (-1) ^ (d + 1) = -1 → Even (Fintype.card {i // len i = d})) :
    ∃ (τ : ι → ι) (s : ι → ℤˣ), (∀ i, τ (τ i) = i) ∧ (∀ i, len (τ i) = len i) ∧
      ∀ i, len i ≠ 0 → s (τ i) = ε * (-1) ^ (len i + 1) * s i := by
  have fib : ∀ d, ∃ (t : {i // len i = d} → {i // len i = d}) (s : {i // len i = d} → ℤˣ),
      (∀ x, t (t x) = x) ∧ ∀ x, d ≠ 0 → s (t x) = ε * (-1) ^ (d + 1) * s x := by
    intro d
    by_cases hd : d ≠ 0 ∧ ε * (-1) ^ (d + 1) = -1
    · obtain ⟨t, s, h1, h2⟩ := exists_pairing _ (h d hd.1 hd.2)
      exact ⟨t, s, h1, fun x _ => by rw [h2, hd.2, neg_one_mul]⟩
    · refine ⟨id, fun _ => 1, fun _ => rfl, fun _ h0 => ?_⟩
      rcases Int.units_eq_one_or (ε * (-1) ^ (d + 1)) with e | e
      · rw [e, one_mul]
      · exact absurd ⟨h0, e⟩ hd
  choose t s h1 h2 using fib
  have ht : ∀ d i (e : len i = d), (t (len i) ⟨i, rfl⟩).1 = (t d ⟨i, e⟩).1 := by
    rintro _ i rfl; rfl
  have hs : ∀ d i (e : len i = d), s (len i) ⟨i, rfl⟩ = s d ⟨i, e⟩ := by
    rintro _ i rfl; rfl
  refine ⟨fun i => (t (len i) ⟨i, rfl⟩).1, fun i => s (len i) ⟨i, rfl⟩, fun i => ?_,
    fun i => (t (len i) ⟨i, rfl⟩).2, fun i h0 => ?_⟩
  · dsimp only
    rw [ht _ _ (t (len i) ⟨i, rfl⟩).2, Subtype.coe_eta, h1]
  · dsimp only
    rw [hs _ _ (t (len i) ⟨i, rfl⟩).2, Subtype.coe_eta, h2 _ _ h0]

section construction
variable {ι : Type} {len : ι → ℕ}

theorem sig_ext {x y : Σ i, Fin (len i)} (h : x.1 = y.1) (h' : x.2.val = y.2.val) : x = y := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  obtain rfl : i = j := h
  obtain rfl : a = b := Fin.ext h'
  rfl

open Classical in
/-- The form: block i is paired with block τ i, antidiagonally, with alternating signs. -/
noncomputable def pairForm (len : ι → ℕ) (τ : ι → ι) (s : ι → K) :
    Matrix (Σ i, Fin (len i)) (Σ i, Fin (len i)) K :=
  fun x y => if y.1 = τ x.1 ∧ x.2.val + y.2.val + 1 = len x.1 then s x.1 * (-1) ^ x.2.val else 0

open Classical in
/-- The matrix of one step along the chains. -/
noncomputable def shift (K : Type*) [Field K] (len : ι → ℕ) :
    Matrix (Σ i, Fin (len i)) (Σ i, Fin (len i)) K :=
  fun z x => if step len x = some z then 1 else 0

variable {τ : ι → ι} {s : ι → K} {ε : K}

theorem pairForm_transpose (h1 : ∀ i, τ (τ i) = i) (h2 : ∀ i, len (τ i) = len i)
    (h3 : ∀ i, len i ≠ 0 → s (τ i) = ε * (-1) ^ (len i + 1) * s i) :
    (pairForm len τ s).transpose = ε • pairForm len τ s := by
  ext x y
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, pairForm, pairForm]
  by_cases h : y.1 = τ x.1 ∧ x.2.val + y.2.val + 1 = len x.1
  · have h' : x.1 = τ y.1 ∧ y.2.val + x.2.val + 1 = len y.1 := by
      refine ⟨by rw [h.1, h1], ?_⟩
      have := h2 x.1
      rw [← h.1] at this
      omega
    have hsy : s y.1 = ε * (-1) ^ (x.2.val + y.2.val + 1 + 1) * s x.1 := by
      rw [h.2, ← h3 _ (by omega), ← h.1]
    rw [ite_eq_left h, ite_eq_left h', hsy]
    have e : ((-1 : K) ^ y.2.val) * (-1) ^ y.2.val = 1 := by
      rw [← mul_pow]; simp
    rw [pow_add, pow_add, pow_add]
    linear_combination (ε * (-1) ^ x.2.val * s x.1) * e
  · have h' : ¬ (x.1 = τ y.1 ∧ y.2.val + x.2.val + 1 = len y.1) := by
      rintro ⟨a, b⟩
      refine h ⟨by rw [a, h1], ?_⟩
      have := h2 y.1
      rw [← a] at this
      omega
    rw [ite_eq_right h, ite_eq_right h', mul_zero]

variable [Fintype ι]

theorem pairForm_mul_transpose (h1 : ∀ i, τ (τ i) = i) (h2 : ∀ i, len (τ i) = len i)
    (hs : ∀ i, s i * s i = 1) [DecidableEq (Σ i, Fin (len i))] :
    pairForm len τ s * (pairForm len τ s).transpose = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, pairForm]
  split_ifs with hxz
  · subst hxz
    have hx := x.2.isLt
    rw [Finset.sum_eq_single (⟨τ x.1, ⟨len x.1 - 1 - x.2.val, by rw [h2]; omega⟩⟩ :
      Σ i, Fin (len i))]
    · rw [ite_eq_left ⟨rfl, by simp only; omega⟩]
      have e : ((-1 : K) ^ x.2.val) * (-1) ^ x.2.val = 1 := by
        rw [← mul_pow]; simp
      linear_combination ((-1 : K) ^ x.2.val * (-1) ^ x.2.val) * hs x.1 + e
    · intro y _ hy
      rw [ite_eq_right, zero_mul]
      rintro ⟨a, b⟩
      exact hy (sig_ext a (by simp only; omega))
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h : y.1 = τ x.1 ∧ x.2.val + y.2.val + 1 = len x.1
    · rw [ite_eq_right (c := y.1 = τ z.1 ∧ _), mul_zero]
      rintro ⟨a, b⟩
      have e : x.1 = z.1 := by rw [← h1 x.1, ← h.1, a, h1]
      refine hxz (sig_ext e ?_)
      have := h.2
      have := congrArg len e
      omega
    · rw [ite_eq_right h, zero_mul]

theorem shift_skew (h2 : ∀ i, len (τ i) = len i) :
    (shift K len).transpose * pairForm len τ s + pairForm len τ s * shift K len = 0 := by
  classical
  ext x y
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  have hL : ∑ z, (shift K len).transpose x z * pairForm len τ s z y =
      if y.1 = τ x.1 ∧ x.2.val + y.2.val + 2 = len x.1 then -(s x.1 * (-1) ^ x.2.val) else 0 := by
    simp only [Matrix.transpose_apply, shift, ite_mul, one_mul, zero_mul]
    by_cases hx : x.2.val + 1 < len x.1
    · have e : step len x = some ⟨x.1, ⟨x.2.val + 1, hx⟩⟩ := by
        simp only [step, hx, ↓reduceDIte]
      simp only [e, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, pairForm]
      have c : (x.2.val + 1 + y.2.val + 1 = len x.1) = (x.2.val + y.2.val + 2 = len x.1) := by
        rw [show x.2.val + 1 + y.2.val + 1 = x.2.val + y.2.val + 2 by omega]
      simp only [c]
      congr 1
      ring
    · have e : step len x = none := by simp only [step, hx, ↓reduceDIte]
      rw [ite_eq_right (by rintro ⟨_, b⟩; omega)]
      simp only [e, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
  have hR : ∑ z, pairForm len τ s x z * shift K len z y =
      if y.1 = τ x.1 ∧ x.2.val + y.2.val + 2 = len x.1 then s x.1 * (-1) ^ x.2.val else 0 := by
    simp only [shift, mul_ite, mul_one, mul_zero]
    by_cases hy : y.2.val + 1 < len y.1
    · have e : step len y = some ⟨y.1, ⟨y.2.val + 1, hy⟩⟩ := by
        simp only [step, hy, ↓reduceDIte]
      simp only [e, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, pairForm]
      have c : (x.2.val + (y.2.val + 1) + 1 = len x.1) = (x.2.val + y.2.val + 2 = len x.1) := by
        rw [show x.2.val + (y.2.val + 1) + 1 = x.2.val + y.2.val + 2 by omega]
      simp only [c]
    · have e : step len y = none := by simp only [step, hy, ↓reduceDIte]
      rw [ite_eq_right (by
        rintro ⟨a, b⟩
        have := h2 x.1
        rw [← a] at this
        omega)]
      simp only [e, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
  rw [hL, hR]
  split_ifs <;> simp

end construction

/-- The construction in coordinates Fin n. -/
theorem exists_form {ι : Type} [Fintype ι] (len : ι → ℕ) {n : ℕ} (hn : ∑ i, len i = n) (ε : ℤˣ)
    (h : ∀ d, d ≠ 0 → ε * (-1) ^ (d + 1) = -1 → Even (Fintype.card {i // len i = d})) :
    ∃ G N : Matrix (Fin n) (Fin n) K, G.transpose = ((ε : ℤ) : K) • G ∧ IsUnit G ∧
      N.transpose * G + G * N = 0 ∧
        ∃ b : Basis (Σ i, Fin (len i)) K (Fin n → K), IsJordan len (Matrix.toLin' N) b := by
  classical
  obtain ⟨τ, s, h1, h2, h3⟩ := exists_tau len ε h
  have e : (Σ i, Fin (len i)) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hn])
  let s' : ι → K := fun i => ((s i : ℤ) : K)
  have h3' : ∀ i, len i ≠ 0 → s' (τ i) = ((ε : ℤ) : K) * (-1) ^ (len i + 1) * s' i := by
    intro i hi
    simp only [s', h3 i hi]
    push_cast
    ring
  have hs : ∀ i, s' i * s' i = 1 := by
    intro i
    rcases Int.units_eq_one_or (s i) with a | a <;> simp [s', a]
  have hG := pairForm_transpose h1 h2 h3'
  have hu := pairForm_mul_transpose h1 h2 hs
  have hN := shift_skew (s := s') h2
  refine ⟨(pairForm len τ s').submatrix e.symm e.symm, (shift K len).submatrix e.symm e.symm,
    ?_, ?_, ?_, (Pi.basisFun K (Fin n)).reindex e.symm, ?_⟩
  · rw [Matrix.transpose_submatrix, hG]; rfl
  · refine IsUnit.of_mul_eq_one ((pairForm len τ s').transpose.submatrix e.symm e.symm) ?_
    rw [Matrix.submatrix_mul_equiv, hu, Matrix.submatrix_one_equiv]
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      show (((shift K len).transpose * pairForm len τ s').submatrix e.symm e.symm +
        (pairForm len τ s' * shift K len).submatrix e.symm e.symm) =
        ((shift K len).transpose * pairForm len τ s' +
          pairForm len τ s' * shift K len).submatrix e.symm e.symm from rfl, hN]; rfl
  · intro x
    have col : Matrix.toLin' ((shift K len).submatrix e.symm e.symm)
        ((Pi.basisFun K (Fin n)).reindex e.symm x) =
          fun j => if step len x = some (e.symm j) then 1 else 0 := by
      rw [Basis.reindex_apply, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
      funext j
      simp [Matrix.col, shift]
    rw [col]
    rcases step len x with _ | y
    · funext j; simp
    · funext j
      simp [Pi.single_apply, Equiv.eq_symm_apply, eq_comm]

/-- P97: the Jordan types of orthogonal nilpotents, over all nondegenerate symmetric forms. -/
theorem orthogonal_type_iff (two : (2 : K) ≠ 0) {ι : Type} [Fintype ι] (len : ι → ℕ) {n : ℕ}
    (hn : ∑ i, len i = n) :
    (∃ G N : Matrix (Fin n) (Fin n) K, G.transpose = G ∧ IsUnit G ∧
      N.transpose * G + G * N = 0 ∧
        ∃ b : Basis (Σ i, Fin (len i)) K (Fin n → K), IsJordan len (Matrix.toLin' N) b) ↔
      ∀ d, Even d → d ≠ 0 → Even (Fintype.card {i // len i = d}) := by
  constructor
  · rintro ⟨G, N, hG, uG, hN, b, hb⟩ d hd h0
    exact orthogonal_multiplicity two hG uG hN hb hd h0
  · intro h
    obtain ⟨G, N, hG, r⟩ := exists_form (K := K) len hn 1 fun d h0 hd => by
      refine h d ?_ h0
      by_contra ho
      rw [one_mul, (Nat.not_even_iff_odd.1 ho).add_one.neg_one_pow] at hd
      exact absurd hd (by decide)
    exact ⟨G, N, by simpa using hG, r⟩

/-- P98: the Jordan types of symplectic nilpotents. -/
theorem symplectic_type_iff (two : (2 : K) ≠ 0) {ι : Type} [Fintype ι] (len : ι → ℕ) {n : ℕ}
    (hn : ∑ i, len i = n) :
    (∃ G N : Matrix (Fin n) (Fin n) K, G.transpose = -G ∧ IsUnit G ∧
      N.transpose * G + G * N = 0 ∧
        ∃ b : Basis (Σ i, Fin (len i)) K (Fin n → K), IsJordan len (Matrix.toLin' N) b) ↔
      ∀ d, Odd d → Even (Fintype.card {i // len i = d}) := by
  constructor
  · rintro ⟨G, N, hG, uG, hN, b, hb⟩ d hd
    exact symplectic_multiplicity two hG uG hN hb hd
  · intro h
    obtain ⟨G, N, hG, r⟩ := exists_form (K := K) len hn (-1) fun d _ hd => by
      refine h d ?_
      by_contra ho
      rw [(Nat.not_odd_iff_even.1 ho).add_one.neg_one_pow] at hd
      exact absurd hd (by decide)
    exact ⟨G, N, by simpa using hG, r⟩

end MovingFrames.Parity

open MovingFrames.Parity
#print axioms exists_form
#print axioms orthogonal_type_iff
#print axioms symplectic_type_iff
