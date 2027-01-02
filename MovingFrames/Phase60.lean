import MovingFrames.Phase54
import MovingFrames.Phase55
import MovingFrames.Phase59

/-! Phase 60. Nilpotent orbits of O(G) and Sp(G) and partitions, stated with Mathlib's
vocabulary only. The type of N is the partition p with dim ker Nᵐ = Σ min(m, q) over its parts. -/

namespace MovingFrames.Parity
open Module MovingFrames.Jordan MovingFrames.Isometry

variable {K : Type*} [Field K] {n : ℕ}

theorem count_parts (s : Multiset ℕ) (m : ℕ) :
    s.count (m + 1) + ((s.map (min m)).sum + (s.map (min (m + 2))).sum) =
      2 * (s.map (min (m + 1))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
    split_ifs <;> omega

theorem partition_unique {p p' : n.Partition}
    (h : ∀ m, (p.parts.map (min m)).sum = (p'.parts.map (min m)).sum) : p = p' := by
  refine Nat.Partition.ext (Multiset.ext.2 fun d => ?_)
  cases d with
  | zero =>
    rw [Multiset.count_eq_zero.2 fun h => (p.parts_pos h).false,
      Multiset.count_eq_zero.2 fun h => (p'.parts_pos h).false]
  | succ m =>
    have a := count_parts p.parts m
    have b := count_parts p'.parts m
    rw [h, h, h] at a
    omega

/-- The kernel dimensions of an operator with a Jordan basis. -/
theorem type_of_jordan {N : Matrix (Fin n) (Fin n) K} {ι : Type} [Fintype ι] {len : ι → ℕ}
    {b : Basis (Σ i, Fin (len i)) K (Fin n → K)} (hb : IsJordan len (Matrix.toLin' N) b) (m : ℕ) :
    finrank K (LinearMap.ker (N ^ m).mulVecLin) =
      (((Finset.univ : Finset ι).val.map len).map (min m)).sum := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' N ^ m)
  rw [rank_pow_jordan hb, Compound.toLin'_pow, Matrix.toLin'_apply', finrank_fin_fun] at h
  have hn : ∑ i, len i = n := by
    have := finrank_eq_card_basis b
    rw [finrank_fin_fun] at this
    simpa using this.symm
  have e : ∑ i, min m (len i) + ∑ i, (len i - m) = ∑ i, len i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  rw [Multiset.map_map]
  change _ = ∑ i, min m (len i)
  omega

/-- Every nilpotent has a type, realized by a Jordan basis. -/
theorem exists_type {N : Matrix (Fin n) (Fin n) K} (nil : IsNilpotent N) :
    ∃ p : n.Partition, (∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) =
      (p.parts.map (min m)).sum) ∧ ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ)
        (b : Basis (Σ i, Fin (len i)) K (Fin n → K)), IsJordan len (Matrix.toLin' N) b ∧
          ∀ d, p.parts.count d = Fintype.card {i // len i = d} := by
  classical
  obtain ⟨k, hk⟩ := nil
  obtain ⟨ι, _, len, b, pos, hb⟩ := exists_jordan_pos (N := Matrix.toLin' N) (n := k)
    (by rw [Compound.toLin'_pow, hk, map_zero])
  have hn : ∑ i, len i = n := by
    have := finrank_eq_card_basis b
    rw [finrank_fin_fun] at this
    simpa using this.symm
  refine ⟨⟨(Finset.univ : Finset ι).val.map len, fun {i} hi => ?_, hn⟩, type_of_jordan hb,
    ι, inferInstance, len, b, hb, fun d => ?_⟩
  · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hi
    exact pos j
  · rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm

/-- A matrix with the kernel dimensions of a partition is nilpotent. -/
theorem nilpotent_of_type {N : Matrix (Fin n) (Fin n) K} {p : n.Partition}
    (h : ∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) :
    IsNilpotent N := by
  refine ⟨n, ?_⟩
  have e : (p.parts.map (min n)).sum = n := by
    have e' : p.parts.map (min n) = p.parts.map id := Multiset.map_congr rfl fun q hq => by
      have := Multiset.le_sum_of_mem hq
      rw [p.parts_sum] at this
      exact min_eq_right this
    rw [e', Multiset.map_id, p.parts_sum]
  have t : LinearMap.ker (N ^ n).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h, e, finrank_fin_fun]
  exact Matrix.toLin'.injective (by rw [Matrix.toLin'_apply', LinearMap.ker_eq_top.1 t, map_zero])

/-- A partition as a family of block sizes. -/
theorem exists_len (p : n.Partition) : ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ),
    (Finset.univ : Finset ι).val.map len = p.parts ∧ ∑ i, len i = n ∧
      ∀ d, Fintype.card {i // len i = d} = p.parts.count d := by
  classical
  have e : (Finset.univ : Finset (Fin p.parts.toList.length)).val.map p.parts.toList.get =
      p.parts := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  refine ⟨Fin p.parts.toList.length, inferInstance, p.parts.toList.get, e, ?_, fun d => ?_⟩
  · change ((Finset.univ : Finset (Fin p.parts.toList.length)).val.map p.parts.toList.get).sum = n
    rw [e, p.parts_sum]
  · conv_rhs => rw [← e]
    rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm

/-- P101, orthogonal case. Over an algebraically closed field with 2 ≠ 0, nilpotent orbits of
O(G) on its Lie algebra correspond to partitions of n whose even parts have even multiplicity. -/
theorem orthogonal_orbits [IsAlgClosed K] (two : (2 : K) ≠ 0) {G : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = G) (uG : IsUnit G) :
    (∀ N : Matrix (Fin n) (Fin n) K, N.transpose * G + G * N = 0 → IsNilpotent N →
      ∃! p : n.Partition, (∀ d, Even d → Even (p.parts.count d)) ∧
        ∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) ∧
    (∀ p : n.Partition, (∀ d, Even d → Even (p.parts.count d)) →
      ∃ N : Matrix (Fin n) (Fin n) K, N.transpose * G + G * N = 0 ∧ IsNilpotent N ∧
        ∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) ∧
    (∀ (N N' : Matrix (Fin n) (Fin n) K) (p p' : n.Partition),
      N.transpose * G + G * N = 0 → N'.transpose * G + G * N' = 0 →
      (∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) →
      (∀ m, finrank K (LinearMap.ker (N' ^ m).mulVecLin) = (p'.parts.map (min m)).sum) →
      ((∃ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G ∧ X * N = N' * X) ↔ p = p')) := by
  refine ⟨fun N hN nil => ?_, fun p hp => ?_, fun N N' p p' hN hN' h h' => ?_⟩
  · obtain ⟨p, h, ι, _, len, b, hb, hc⟩ := exists_type nil
    refine ⟨p, ⟨fun d hd => ?_, h⟩, fun p' h' => partition_unique fun m => by rw [← h, ← h'.2]⟩
    rcases eq_or_ne d 0 with rfl | h0
    · rw [Multiset.count_eq_zero.2 fun h => (p.parts_pos h).false]; exact Even.zero
    · rw [hc]; exact orthogonal_multiplicity two hG uG hN hb hd h0
  · obtain ⟨ι, _, len, e, hn, hc⟩ := exists_len p
    obtain ⟨N, hN, b, hb⟩ := (orthogonal_types two hG uG len hn).2
      fun d hd _ => by rw [hc]; exact hp d hd
    have t := type_of_jordan hb
    rw [e] at t
    exact ⟨N, hN, nilpotent_of_type t, t⟩
  · obtain ⟨k, hk⟩ := nilpotent_of_type h
    obtain ⟨k', hk'⟩ := nilpotent_of_type h'
    rw [isometry_classification two hG uG hN hN' hk hk']
    have a : ∀ m, finrank K (LinearMap.ker (N.mulVecLin ^ m)) = (p.parts.map (min m)).sum :=
      fun m => by rw [← Compound.mulVecLin_pow, h]
    have a' : ∀ m, finrank K (LinearMap.ker (N'.mulVecLin ^ m)) = (p'.parts.map (min m)).sum :=
      fun m => by rw [← Compound.mulVecLin_pow, h']
    simp only [a, a']
    exact ⟨partition_unique, fun e m => by rw [e]⟩

/-- P101, symplectic case: partitions whose odd parts have even multiplicity. -/
theorem symplectic_orbits [IsAlgClosed K] (two : (2 : K) ≠ 0) {G : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = -G) (uG : IsUnit G) :
    (∀ N : Matrix (Fin n) (Fin n) K, N.transpose * G + G * N = 0 → IsNilpotent N →
      ∃! p : n.Partition, (∀ d, Odd d → Even (p.parts.count d)) ∧
        ∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) ∧
    (∀ p : n.Partition, (∀ d, Odd d → Even (p.parts.count d)) →
      ∃ N : Matrix (Fin n) (Fin n) K, N.transpose * G + G * N = 0 ∧ IsNilpotent N ∧
        ∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) ∧
    (∀ (N N' : Matrix (Fin n) (Fin n) K) (p p' : n.Partition),
      N.transpose * G + G * N = 0 → N'.transpose * G + G * N' = 0 →
      (∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) →
      (∀ m, finrank K (LinearMap.ker (N' ^ m).mulVecLin) = (p'.parts.map (min m)).sum) →
      ((∃ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G ∧ X * N = N' * X) ↔ p = p')) := by
  refine ⟨fun N hN nil => ?_, fun p hp => ?_, fun N N' p p' hN hN' h h' => ?_⟩
  · obtain ⟨p, h, ι, _, len, b, hb, hc⟩ := exists_type nil
    refine ⟨p, ⟨fun d hd => ?_, h⟩, fun p' h' => partition_unique fun m => by rw [← h, ← h'.2]⟩
    rw [hc]; exact symplectic_multiplicity two hG uG hN hb hd
  · obtain ⟨ι, _, len, e, hn, hc⟩ := exists_len p
    obtain ⟨N, hN, b, hb⟩ := (symplectic_types two hG uG len hn).2
      fun d hd => by rw [hc]; exact hp d hd
    have t := type_of_jordan hb
    rw [e] at t
    exact ⟨N, hN, nilpotent_of_type t, t⟩
  · obtain ⟨k, hk⟩ := nilpotent_of_type h
    obtain ⟨k', hk'⟩ := nilpotent_of_type h'
    rw [symplectic_classification two hG uG hN hN' hk hk']
    have a : ∀ m, finrank K (LinearMap.ker (N.mulVecLin ^ m)) = (p.parts.map (min m)).sum :=
      fun m => by rw [← Compound.mulVecLin_pow, h]
    have a' : ∀ m, finrank K (LinearMap.ker (N'.mulVecLin ^ m)) = (p'.parts.map (min m)).sum :=
      fun m => by rw [← Compound.mulVecLin_pow, h']
    simp only [a, a']
    exact ⟨partition_unique, fun e m => by rw [e]⟩

/-- P102: over any field with 2 ≠ 0, every isometry commuting with N has determinant 1 iff all
parts of its type are even. -/
theorem det_one_iff_even_parts (two : (2 : K) ≠ 0) {G N : Matrix (Fin n) (Fin n) K}
    (hG : G.transpose = G) (uG : IsUnit G) (hN : N.transpose * G + G * N = 0) {p : n.Partition}
    (h : ∀ m, finrank K (LinearMap.ker (N ^ m).mulVecLin) = (p.parts.map (min m)).sum) :
    (∀ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G → X * N = N * X → X.det = 1) ↔
      ∀ q ∈ p.parts, Even q := by
  rw [centralizer_det_one_iff two hG uG hN (nilpotent_of_type h)]
  simp only [h]
  constructor
  · intro e q hq
    by_contra ho
    obtain ⟨c, rfl⟩ := Nat.not_even_iff_odd.1 ho
    have := count_parts p.parts (2 * c)
    have := e c
    have := Multiset.count_pos.2 hq
    omega
  · intro e c
    have := count_parts p.parts (2 * c)
    have h0 : p.parts.count (2 * c + 1) = 0 :=
      Multiset.count_eq_zero.2 fun hq => Nat.not_even_iff_odd.2 ⟨c, rfl⟩ (e _ hq)
    omega

end MovingFrames.Parity

open MovingFrames.Parity
#print axioms orthogonal_orbits
#print axioms symplectic_orbits
#print axioms det_one_iff_even_parts
