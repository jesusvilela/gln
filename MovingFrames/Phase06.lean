import Init

/-! A local information-loss witness. Coordinates are ordered by Frobenius
weights 1,q,q²,q. The two middle-weight coordinates have different roles. -/
namespace MovingFrames.Witness
abbrev Vec (R : Type) := R × R × R × R
variable {R : Type} [Zero R] [Mul R]

def long (v : Vec R) : Vec R := (0, v.1, v.2.1, 0)
def paired (v : Vec R) : Vec R := (0, 0, v.2.1, v.1)
def fr (q : R) (v : Vec R) : Vec R :=
  (v.1, q*v.2.1, (q*q)*v.2.2.1, q*v.2.2.2)
def scale (q : R) (v : Vec R) : Vec R :=
  (q*v.1, q*v.2.1, q*v.2.2.1, q*v.2.2.2)
def zeroV : Vec R := (0,0,0,0)

theorem relation (q : R) (hz : q*0 = 0)
    (assoc : ∀ t, (q*q)*t = q*(q*t)) (v : Vec R) :
    fr q (long v) = scale q (long (fr q v)) ∧
    fr q (paired v) = scale q (paired (fr q v)) := by
  simp [fr, long, paired, scale, hz, assoc]

omit [Mul R] in
theorem nil (v : Vec R) :
    long (long (long v)) = zeroV ∧ paired (paired v) = zeroV := ⟨rfl,rfl⟩

omit [Mul R] in
/-- Both kernels have free coordinates c,d in exactly the same chart. -/
theorem kernels (a b c d : R) :
    (long (a,b,c,d) = zeroV ↔ a = 0 ∧ b = 0) ∧
    (paired (a,b,c,d) = zeroV ↔ a = 0 ∧ b = 0) := by
  simp [long, paired, zeroV, and_comm]

theorem same_restriction (q c d : R) (hz : q*0 = 0) :
    fr q (0,0,c,d) = (0,0,(q*q)*c,q*d) ∧
    long (0,0,c,d) = zeroV ∧ paired (0,0,c,d) = zeroV := by
  simp [fr, hz, long, paired, zeroV]

def depthTwo (N : Vec R → Vec R) (x : Vec R) : Prop :=
  N x = zeroV ∧ ∃ y, N (N y) = x

omit [Mul R] in
theorem different_history (t : R) (ht : t ≠ 0) :
    depthTwo long (0,0,t,0) ∧ ¬ depthTwo paired (0,0,t,0) := by
  refine ⟨⟨rfl, (t,0,0,0), rfl⟩, ?_⟩
  rintro ⟨_, y, h⟩
  exact ht (congrArg (fun z : Vec R => z.2.2.1) h).symm

#print axioms relation
#print axioms nil
#print axioms kernels
#print axioms same_restriction
#print axioms different_history
end MovingFrames.Witness

namespace MovingFrames.Probe
open MovingFrames.Witness
variable {R : Type} [Zero R] [Add R] [Neg R]

/-- In coordinates along the bottom and top of a length-two chain,
the total operator sends (x,y) to (Nx+y, Ny). -/
def test (N : Vec R → Vec R) (x y : Vec R) : Prop :=
  (N x).1 + y.1 = 0 ∧ (N x).2.1 + y.2.1 = 0 ∧
  (N x).2.2.1 + y.2.2.1 = 0 ∧ (N x).2.2.2 + y.2.2.2 = 0 ∧ N y = zeroV

theorem probe_kernel (cancel : ∀ a b : R, a+b = 0 ↔ b = -a)
    (unit : ∀ x : R, x + 0 = x) (nz : -(0:R) = 0) (a b c d : R) (y : Vec R) :
    (test long (a,b,c,d) y ↔ a = 0 ∧ y = (0,-a,-b,0)) ∧
    (test paired (a,b,c,d) y ↔ y = (0,0,-b,-a)) := by
  obtain ⟨i,j,k,l⟩ := y
  simp only [test, long, paired, zeroV, cancel, nz, Prod.mk.injEq]
  have neg_eq (x : R) : -x = 0 ↔ x = 0 := by
    constructor
    · intro h
      have hh := (cancel x 0).mpr h.symm
      exact (unit x).symm.trans hh
    · rintro rfl
      exact nz
  grind

#print axioms probe_kernel
end MovingFrames.Probe
