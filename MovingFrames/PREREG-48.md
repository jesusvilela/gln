# Pre-registration · phase 48: Jordan bases, the easy direction

Written 2027-01-01 at 64c693a51, under the open goal. This is the first
cycle of a multi-session programme toward nilpotent Jordan normal form,
which Mathlib lacks and which every remaining item needs: Finding 4, and
conjugacy of the whole very even class to the §46–47 witness.

## Definition

A Jordan basis of shape (ι, len) for N : End K V is a basis b indexed by
Σ i : ι, Fin (len i) such that N b⟨i, j⟩ = b⟨i, j+1⟩ when j + 1 < len i,
and 0 otherwise.

## Predictions (Lean, over a field)

* **P76:** if N and N′ have Jordan bases of the same shape, then
  N′ = e N e⁻¹ for the linear equivalence e carrying one basis to the
  other.
* **P77:** if N has a Jordan basis of shape len, then for every m,
  Nᵐ b⟨i, j⟩ = b⟨i, j+m⟩ when j + m < len i, and 0 otherwise.

## Programme, not in this cycle

* **P78 (existence, later):** every nilpotent N over a field has a Jordan
  basis. Induction on dim V through range N.
* **P79 (later):** the kernel profile determines the shape, so equal
  profiles imply conjugacy.

Fallback, if P78 stalls across two sessions: record the obstruction and
keep P76–P77 as the usable interface.

## Outcome (recorded after the run)

* **P76 held:** `conj_of_jordan`. The equivalence b.equiv b′ conjugates N to N′.
* **P77 held:** `pow_jordan`.
* Standard axioms only. One failed compile: the deprecated `dif_pos`.
* P78 and P79 remain open; they are the next cycles.
