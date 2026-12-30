import MovingFrames.Phase09
import MovingFrames.Phase11

namespace MovingFrames.Split.Fibre
variable {R ι C : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R] [Infinite R] {p : ℕ} (D : Fibre R ι p)

omit [Module.Free ℤ R] [Module.Finite ℤ R] [Infinite R] in
theorem selectors [Finite ι] : ∃ a : ι → R, ∀ v, Selects D.P v (a v) :=
  Classical.axiomOfChoice (selector D.P D.maxi D.inj)

omit [Infinite R] in
/-- The same selection works at every probe depth and every norm.
Different lifts on different charts agree even away from powers of p. -/
theorem independent {v : ι} {a b : R} (ha : Selects D.P v a) (hb : Selects D.P v b)
    (u : Ideal R → ℂ) : D.sieve a u = D.sieve b u := by
  have eq : D.keep a = D.keep b := by
    funext I
    exact propext ⟨fun h w hw => (hb w).mpr ((ha w).mp (h w hw)),
      fun h w hw => (ha w).mpr ((hb w).mp (h w hw))⟩
  funext n
  unfold sieve
  apply Finset.sum_congr rfl
  intro I _
  by_cases k : D.keep a I
  · simp [k, show D.keep b I from eq ▸ k]
  · simp [k, show ¬ D.keep b I from eq ▸ k]

omit [Infinite R] in
/-- At each chart position pick any CRT lift for its actual place.
The stalk is the complete array of coefficients indexed by depth and norm. -/
theorem compatible (A : Atlas C ι) (u : ℕ → Ideal R → ℂ)
    (a : C → ι → R) (ha : ∀ c i, Selects D.P (A.frame c i) (a c i)) :
    ∃! g : ι → ℕ → ℕ → ℂ, ∀ v c, v ∈ A.patch c →
      g v = fun m => D.sieve (a c ((A.frame c).symm v)) (u m) := by
  let s : ∀ c i, A.frame c i ∈ A.patch c → ℕ → ℕ → ℂ :=
    fun c i _ m => D.sieve (a c i) (u m)
  have pick (c : C) (v : ι) : Selects D.P v (a c ((A.frame c).symm v)) := by
    simpa using ha c ((A.frame c).symm v)
  have h := A.glue (V := fun _ => ℕ → ℕ → ℂ) s
  have eqRec_const {x y : ι} (h : x = y) (f : ℕ → ℕ → ℂ) :
      Eq.rec (motive := fun _ _ => ℕ → ℕ → ℂ) f h = f := by cases h; rfl
  simp only [s, eqRec_const] at h
  apply h
  intro v c d _ _
  funext m
  exact D.independent (pick c v) (pick d v) (u m)

/-- The remaining arithmetic input is a reciprocal polynomial at the single
ideal, together with its degree. No norm-indexed isolation axiom is needed. -/
structure LocalData (v : ι) (d : ℕ → ℕ) where
  weight : ℕ → Ideal R → ℂ
  poly : ℕ → Polynomial ℂ
  reciprocal : ∀ m, ∃ S : PowerSeries ℂ,
    (∀ k, PowerSeries.coeff k S = weight m (D.P v ^ k)) ∧ (poly m : PowerSeries ℂ) * S = 1
  degree : ∀ m, (poly m).natDegree = d m

noncomputable def family {v : ι} {a : R} {d : ℕ → ℕ}
    (hv : (D.P v).absNorm = p) (ha : Selects D.P v a)
    (L : D.LocalData v d) : Family p d where
  series m := D.sieve a (L.weight m)
  factor := L.poly
  isolate m := by
    obtain ⟨S,hs,he⟩ := L.reciprocal m
    exact ⟨S, fun k => (hs k).trans (D.isolate ha hv _ k).symm, he⟩
  degree := L.degree

theorem reconstruct {v : ι} {a : R} (hv : (D.P v).absNorm = p)
    (ha : Selects D.P v a) (s t : List ℕ) (B : ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ k ≤ B) (ht : ∀ k ∈ t, 0 < k ∧ k ≤ B)
    (L : D.LocalData v (profile s)) (M : D.LocalData v (profile t))
    (h : ∀ m ≤ B+1, SameTail (D.sieve a (L.weight m)) (D.sieve a (M.weight m))) :
    s.Perm t :=
  global_partition D.prime.ne_zero s t B hs ht (D.family hv ha L) (D.family hv ha M) h

/-- One selector per place works simultaneously for every input and depth.
The chart descriptions glue uniquely and reproduce the prime-power coefficients. -/
theorem global_probes [Finite ι] (A : Atlas C ι) :
    ∃ a : ι → R, (∀ v, Selects D.P v (a v)) ∧
      ∀ u : ℕ → Ideal R → ℂ, ∃! g : ι → ℕ → ℕ → ℂ,
        (∀ v c, v ∈ A.patch c →
          g v = fun m => D.sieve (a (A.frame c ((A.frame c).symm v))) (u m)) ∧
        ∀ v, (D.P v).absNorm = p → ∀ m k, g v m (p^k) = u m (D.P v ^ k) := by
  obtain ⟨a,ha⟩ := D.selectors
  refine ⟨a,ha,fun u => ?_⟩
  obtain ⟨g,hg,uniq⟩ := D.compatible A u (fun c i => a (A.frame c i))
    (fun c i => ha (A.frame c i))
  refine ⟨g, ⟨hg, ?_⟩, fun f hf => uniq f hf.1⟩
  intro v hv m k
  obtain ⟨c,hc⟩ := A.cover v
  rw [hg v c hc, Equiv.apply_symm_apply]
  exact D.isolate (ha v) hv (u m) k

/-- Canonical indexing avoids choosing or assuming an enumeration. -/
abbrev Above (S : Type*) [CommRing S] (q : ℕ) :=
  {Q : Ideal S // Q.IsMaximal ∧ Q.under ℤ = Ideal.span {(q : ℤ)}}

def canonical (S : Type*) [CommRing S] [IsDedekindDomain S] (hp : p.Prime) :
    Fibre S (Above S p) p where
  prime := hp
  P := Subtype.val
  maxi v := v.property.1
  inj := Subtype.val_injective
  above v := v.property.2
  full Q h e := ⟨⟨Q,h,e⟩,rfl⟩

theorem finite_split (h : ∀ v : Above R p, v.val.absNorm = p) :
    Finite (Above R p) := by
  let f : Above R p → {I : Ideal R | I.absNorm = p} := fun v => ⟨v.val,h v⟩
  let _ := (Ideal.finite_setOfPred_absNorm_eq (S := R) p).to_subtype
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun z : {I : Ideal R | I.absNorm = p} => z.val) e))

theorem split_probes (hp : p.Prime) (h : ∀ v : Above R p, v.val.absNorm = p)
    (A : Atlas C (Above R p)) :
    ∃ a : Above R p → R, (∀ v, Selects Subtype.val v (a v)) ∧
      ∀ u : ℕ → Ideal R → ℂ, ∃! g : Above R p → ℕ → ℕ → ℂ,
        (∀ v c, v ∈ A.patch c →
          g v = fun m => (canonical R hp).sieve (a (A.frame c ((A.frame c).symm v))) (u m)) ∧
        ∀ v m k, g v m (p^k) = u m (v.val ^ k) := by
  let _ := finite_split h
  obtain ⟨a,ha,H⟩ := (canonical R hp).global_probes A
  refine ⟨a,ha,fun u => ?_⟩
  obtain ⟨g,⟨hg,e⟩,uniq⟩ := H u
  exact ⟨g, ⟨hg, fun v => e v (h v)⟩, fun f hf => uniq f ⟨hf.1,fun v _ => hf.2 v⟩⟩

end MovingFrames.Split.Fibre
open MovingFrames.Split
#print axioms Atlas.cocycle
#print axioms Atlas.glue
#print axioms selector
#print axioms Fibre.keep_mul
#print axioms Fibre.powers
#print axioms Fibre.only_power
#print axioms Fibre.isolate
#print axioms Fibre.selectors
#print axioms Fibre.independent
#print axioms Fibre.compatible
#print axioms Fibre.family
#print axioms Fibre.reconstruct
#print axioms Fibre.global_probes
#print axioms Fibre.finite_split
#print axioms Fibre.split_probes
