import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import MovingFrames.Phase16
import MovingFrames.Phase19

/-! Phase 21. Ray labels in the Gaussian integers at 5.
The class number of ℤ[i] is one, so ideal-class characters fail at the
first positive power (Phase 18). Labels in (ℤ[i]/M)ˣ modulo the units
separate (2+i)ᵏ from every competitor up to any prescribed depth B once
M² > 4·5ᴮ. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.FiniteTests

/-- The two places above 5, as generators. -/
def v0 : GaussianInt := ⟨2,1⟩
def w0 : GaussianInt := ⟨2,-1⟩

theorem product : v0 * w0 = 5 := by decide

theorem norm_v0 : v0.norm = 5 := by decide

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Reduction modulo the place w: i ↦ 2 in ZMod 5. -/
def red : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨2, by decide⟩

theorem red_v0 : red v0 = 4 := by decide
theorem red_w0 : red w0 = 0 := by decide

/-- A unit multiple of a power of one place never equals the same power of
the other place. -/
theorem distinct (ε : GaussianIntˣ) {s : ℕ} (hs : 0 < s) :
    (ε : GaussianInt) * v0 ^ s - w0 ^ s ≠ 0 := by
  intro h
  have := congrArg red (sub_eq_zero.mp h)
  rw [map_mul, map_pow, map_pow, red_w0, zero_pow hs.ne', red_v0] at this
  have u : red (ε : GaussianInt) ≠ 0 := (ε.isUnit.map red).ne_zero
  exact mul_ne_zero u (pow_ne_zero _ (by decide)) this

theorem parallelogram (a b : GaussianInt) :
    (a - b).norm + (a + b).norm = 2 * a.norm + 2 * b.norm := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
  ring

theorem norm_pow (x : GaussianInt) (n : ℕ) : (x ^ n).norm = x.norm ^ n :=
  map_pow (Zsqrtd.normMonoidHom (d := -1)) x n

theorem norm_unit (ε : GaussianIntˣ) : (ε : GaussianInt).norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr ε.isUnit

theorem norm_bound (ε : GaussianIntˣ) (s : ℕ) :
    ((ε : GaussianInt) * v0 ^ s - w0 ^ s).norm ≤ 4 * 5 ^ s := by
  have e := parallelogram ((ε : GaussianInt) * v0 ^ s) (w0 ^ s)
  have w : w0.norm = 5 := by decide
  rw [Zsqrtd.norm_mul, norm_pow, norm_pow, norm_unit, norm_v0, w] at e
  have := GaussianInt.norm_nonneg ((ε : GaussianInt) * v0 ^ s + w0 ^ s)
  linarith

/-- A nonzero multiple of an integer M has norm at least M². -/
theorem dvd_norm {M : ℤ} {z : GaussianInt} (hz : z ≠ 0) (h : (M : GaussianInt) ∣ z) :
    M * M ≤ z.norm := by
  obtain ⟨y,rfl⟩ := h
  have hy : y ≠ 0 := by rintro rfl; simp at hz
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast]
  have := GaussianInt.norm_pos.mpr hy
  nlinarith [mul_self_nonneg M]

/-- The arithmetic core: short unit-twisted collisions cannot be divisible by M. -/
theorem no_collision {M : ℤ} {B s : ℕ} (big : 4 * 5 ^ B < M * M) (hs : 0 < s) (hB : s ≤ B)
    (ε : GaussianIntˣ) : ¬ (M : GaussianInt) ∣ (ε : GaussianInt) * v0 ^ s - w0 ^ s := by
  intro h
  have := dvd_norm (distinct ε hs) h
  have := norm_bound ε s
  have : (5 : ℤ) ^ s ≤ 5 ^ B := pow_le_pow_right₀ (by norm_num) hB
  omega

/-! The finite label group. -/

variable (M : ℤ)

abbrev Q := GaussianInt ⧸ Ideal.span {(M : GaussianInt)}

abbrev mk : GaussianInt →+* Q M := Ideal.Quotient.mk _

/-- Units of ℤ[i]/M modulo the image of the global units {±1, ±i}. -/
abbrev Ray := (Q M)ˣ ⧸ (Units.map (mk M).toMonoidHom).range

theorem finite_quotient (hM : M ≠ 0) : Finite (Q M) := by
  let f : Fin M.natAbs × Fin M.natAbs → Q M := fun ab => mk M ⟨ab.1, ab.2⟩
  apply Finite.of_surjective f
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have lt (a : ℤ) : (a % M).toNat < M.natAbs := by
    have := Int.emod_lt a hM
    have := Int.emod_nonneg a hM
    omega
  refine ⟨(⟨_, lt x.re⟩, ⟨_, lt x.im⟩), ?_⟩
  simp only [f, mk]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨⟨-(x.re / M), -(x.im / M)⟩, ?_⟩
  have r := Int.emod_nonneg x.re hM
  have i := Int.emod_nonneg x.im hM
  have hr : (((x.re % M).toNat : ℕ) : ℤ) = x.re % M := Int.toNat_of_nonneg r
  have hi : (((x.im % M).toNat : ℕ) : ℤ) = x.im % M := Int.toNat_of_nonneg i
  ext <;> simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, hr, hi] <;> rw [Int.emod_def] <;> ring

theorem finite_ray (hM : M ≠ 0) : Finite (Ray M) := by
  have := finite_quotient M hM
  infer_instance

variable {M}

/-- Both places are invertible modulo M when M is prime to 5. -/
theorem unit_mod (h5 : IsCoprime M 5) (x y : GaussianInt) (hxy : x * y = 5) :
    IsUnit (mk M x) := by
  obtain ⟨a,b,e⟩ := h5
  apply IsUnit.of_mul_eq_one (mk M (y * b))
  rw [← map_mul, ← mul_assoc, hxy, show (5 : GaussianInt) * b = 1 - a * M by
    have := congrArg (Int.cast : ℤ → GaussianInt) e
    push_cast at this
    linear_combination this]
  have z : mk M (M : GaussianInt) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_sub, map_one, map_mul, z, mul_zero, sub_zero]

/-- The ray labels of the two places. -/
noncomputable def label (h5 : IsCoprime M 5) : Fin 2 → Ray M
  | 0 => QuotientGroup.mk (unit_mod h5 v0 w0 product).unit
  | 1 => QuotientGroup.mk (unit_mod h5 w0 v0 (by rw [mul_comm]; exact product)).unit

/-- No zero-sum word of the two ray labels has length between 1 and B. -/
theorem no_word (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M)
    (s : ℕ) (hs : 0 < s) (hB : s ≤ B) : ¬ Word (label h5) 0 s := by
  rintro ⟨b,hv,hsum,hprod⟩
  rw [Fintype.prod_eq_single 1 (fun x hx => by
    fin_cases x
    · simp [hv]
    · exact absurd rfl hx)] at hprod
  rw [Fin.sum_univ_two, hv, zero_add] at hsum
  rw [hsum] at hprod
  replace hprod : label h5 1 ^ s = label h5 0 ^ s := by
    have e := div_pow (label h5 1) (label h5 0) s
    rw [e] at hprod
    exact div_eq_one.mp hprod
  simp only [label, ← QuotientGroup.mk_pow] at hprod
  obtain ⟨ε, hε⟩ := QuotientGroup.eq.mp hprod.symm
  have h2 := congrArg Units.val (inv_mul_eq_iff_eq_mul.mp hε.symm)
  simp at h2
  apply no_collision big hs hB ε
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
    map_pow, map_pow]
  linear_combination -h2

/-- Every competitor of (2+i)ᵏ with k ≤ B carries a different ray label. -/
theorem ray_separated (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M)
    (k : ℕ) (hk : k ≤ B) : Separated (label h5) 0 k :=
  (separated_iff _ _ k).mpr fun s hs hsk => no_word h5 big s hs (hsk.trans hk)

theorem nonzero_modulus {B : ℕ} (big : 4 * 5 ^ B < M * M) : M ≠ 0 := by
  rintro rfl
  have := pow_pos (show (0 : ℤ) < 5 by norm_num) B
  omega

/-- The collision depth of the ray labels exceeds B: the order of the label
ratio of the two places is larger than B. -/
theorem ray_depth (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M) :
    B < orderOf (label h5 1 / label h5 0) := by
  have := finite_ray M (nonzero_modulus big)
  have h : ∃ s, 0 < s ∧ Word (label h5) 0 s :=
    ⟨_, single_word (c := label h5) (v := 0) (u := 1) (by decide)⟩
  rw [← two_places (by decide) (fun u => by fin_cases u <;> simp) h,
    ← separated_iff_lt h]
  exact ray_separated h5 big B le_rfl

/-- Some character of the finite ray group distinguishes each competitor. -/
theorem ray_character (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M)
    (k : ℕ) (hk : k ≤ B) (a : Fin 2 → ℕ) (hsum : ∑ u, a u = k) (ne : a ≠ Pi.single 0 k) :
    ∃ χ : Ray M →* ℂˣ, χ (mono (label h5) a) ≠ χ (label h5 0 ^ k) := by
  have := finite_ray M (nonzero_modulus big)
  obtain ⟨_,⟨χ,rfl⟩,h⟩ := (separates id _ _).mpr (ray_separated h5 big k hk a hsum ne)
  exact ⟨χ, fun e => h (congrArg Units.val e)⟩

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms no_collision
#print axioms finite_ray
#print axioms no_word
#print axioms ray_separated
#print axioms ray_depth
#print axioms ray_character
