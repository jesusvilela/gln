import MovingFrames.Phase20
import MovingFrames.Phase21

/-! Phase 22. The fibre of ℤ[i] above 5, as Phase 11 requires it.
The ℤ-module structure comes from the coordinates (re, im). -/

namespace MovingFrames.Gauss
open MovingFrames.Split

/-- Coordinates of a Gaussian integer. -/
def coords : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.re, x.im]
  invFun f := ⟨f 0, f 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' n x := by ext i; fin_cases i <;> simp [zsmul_eq_mul]
  left_inv x := by simp
  right_inv f := by ext i; fin_cases i <;> simp

instance : Module.Free ℤ GaussianInt := Module.Free.of_equiv coords.symm
instance : Module.Finite ℤ GaussianInt := Module.Finite.equiv coords.symm
instance : Infinite GaussianInt :=
  Infinite.of_injective (Int.cast : ℤ → GaussianInt) fun a b h => by
    simpa using congrArg Zsqrtd.re h

theorem rank_two : Module.finrank ℤ GaussianInt = 2 := by
  rw [coords.finrank_eq, Module.finrank_fin_fun]

theorem irreducible_of_norm {x : GaussianInt} (h : x.norm = 5) : Irreducible x := by
  refine ⟨fun u => ?_, fun a b e => ?_⟩
  · have := (Zsqrtd.norm_eq_one_iff' (by norm_num) x).mpr u
    omega
  · have n := congrArg Zsqrtd.norm e
    rw [Zsqrtd.norm_mul, h] at n
    have ha := GaussianInt.norm_nonneg a
    have hb := GaussianInt.norm_nonneg b
    have : a.norm = 1 ∨ b.norm = 1 := by
      have hd : a.norm ∣ 5 := ⟨b.norm, n⟩
      have : a.norm ≤ 5 := Int.le_of_dvd (by norm_num) hd
      interval_cases h1 : a.norm <;> omega
    rcases this with h1 | h1
    · exact Or.inl ((Zsqrtd.norm_eq_one_iff' (by norm_num) a).mp h1)
    · exact Or.inr ((Zsqrtd.norm_eq_one_iff' (by norm_num) b).mp h1)

/-- The two places above 5. -/
def place : Fin 2 → Ideal GaussianInt
  | 0 => Ideal.span {v0}
  | 1 => Ideal.span {w0}

def gen : Fin 2 → GaussianInt
  | 0 => v0
  | 1 => w0

theorem place_eq (i : Fin 2) : place i = Ideal.span {gen i} := by
  fin_cases i <;> rfl

theorem gen_norm (i : Fin 2) : (gen i).norm = 5 := by
  fin_cases i <;> decide

theorem maximal (i : Fin 2) : (place i).IsMaximal := by
  rw [place_eq]
  exact PrincipalIdealRing.isMaximal_of_irreducible (irreducible_of_norm (gen_norm i))

theorem five_mem (i : Fin 2) : (5 : GaussianInt) ∈ place i := by
  rw [place_eq, Ideal.mem_span_singleton, ← product]
  fin_cases i
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

theorem places_distinct : place 0 ≠ place 1 := by
  intro e
  have : v0 ∈ place 1 := e ▸ Ideal.mem_span_singleton_self v0
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp this
  have := congrArg red hy
  rw [map_mul, red_v0, red_w0, zero_mul] at this
  exact absurd this (by decide)

theorem under_five {Q : Ideal GaussianInt} (hQ : Q.IsMaximal) (h5 : (5 : GaussianInt) ∈ Q) :
    Q.under ℤ = Ideal.span {(5 : ℤ)} := by
  have five : (Ideal.span {(5 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (show Nat.Prime (5 : ℤ).natAbs from Nat.prime_five)).irreducible
  symm
  apply five.eq_of_le (Ideal.IsPrime.under ℤ Q).ne_top
  rw [Ideal.span_le, Set.singleton_subset_iff]
  simpa using h5

/-- The complete fibre of ℤ[i] above 5. -/
def fibre : Split.Fibre GaussianInt (Fin 2) 5 where
  prime := Nat.prime_five
  P := place
  maxi := maximal
  inj := by
    intro a b e
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd e places_distinct
    · exact absurd e.symm places_distinct
    · rfl
  above i := under_five (maximal i) (five_mem i)
  full Q hQ hp := by
    have h5 : (5 : GaussianInt) ∈ Q := by
      have : (5 : ℤ) ∈ Q.under ℤ := hp ▸ Ideal.mem_span_singleton_self 5
      simpa using this
    rw [← product] at h5
    rcases hQ.isPrime.mem_or_mem h5 with h | h
    · exact ⟨0, (maximal 0).eq_of_le hQ.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr h)⟩
    · exact ⟨1, (maximal 1).eq_of_le hQ.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr h)⟩

/-- Both places have absolute norm 5. -/
theorem norm_place (i : Fin 2) : (place i).absNorm = 5 := by
  have prod : (place 0).absNorm * (place 1).absNorm = 25 := by
    rw [← map_mul, place_eq, place_eq, Ideal.span_singleton_mul_span_singleton]
    change (Ideal.span {v0 * w0}).absNorm = 25
    rw [product, Ideal.absNorm_span_singleton,
      show (5 : GaussianInt) = algebraMap ℤ GaussianInt 5 by simp,
      Algebra.norm_algebraMap, rank_two]
    rfl
  have big (j : Fin 2) : (place j).absNorm ≠ 1 := fun e =>
    (maximal j).ne_top (Ideal.absNorm_eq_one_iff.mp e)
  have d0 : (place 0).absNorm ∣ 25 := ⟨_, prod.symm⟩
  have d1 : (place 1).absNorm ∣ 25 := ⟨_, (mul_comm _ _).trans prod |>.symm⟩
  have l0 := Nat.le_of_dvd (by norm_num) d0
  have l1 := Nat.le_of_dvd (by norm_num) d1
  have b0 := big 0
  have b1 := big 1
  fin_cases i
  · interval_cases h : (place 0).absNorm <;> simp_all
  · interval_cases h : (place 1).absNorm <;> simp_all

theorem split (i : Fin 2) : (fibre.P i).absNorm = 5 := norm_place i

end MovingFrames.Gauss
