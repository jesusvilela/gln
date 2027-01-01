# Pre-registration · phase 36: the [4,…,4] obstruction in every SO(8k)

Written 2027-01-01 at 2ada585a1, before any Lean proof, under the open
goal. **Disclosure:** a throwaway probe at 2n = 8 and 16 showed that the
construction below is in so(G), has Jordan type [4,4] and [4,4,4,4], and
has N² of the form N₁(a). It motivated this file and is not counted as
evidence.

## Idea

Conjugation commutes with polynomials: X N X⁻¹ = P N P implies
X N² X⁻¹ = P N² P. So if N² = N₁(a) with 2 det a ≠ 0, Phase 35 already
forbids N and P N P from being SO-conjugate.

## Predictions (Lean)

* **P43:** for any A with A² = 0 and any skew B, N = [[A, B], [0, −Aᵀ]]
  lies in so(G) and N² = N₁(AB − BAᵀ).
* **P44:** if N² = N₁(a) and 2 det a ≠ 0, then N and P N P are not
  SO-conjugate.
* **P45:** with A = [[0, I], [0, 0]] and B = [[0, 0], [0, J]] of size 2k,
  the block a = [[0, J], [−J, 0]] has unit determinant. So the obstruction
  holds in SO(8k) for every k whenever 2 ≠ 0.

Control after the proof: over 𝔽₁₀₇ with a fresh seed, check Jordan type
[4]^(2k) at 2n = 8 and 16, and the sign of the N² test on random
conjugates at 2n = 8.

## Kill and scope

If P45's determinant resists, stop at P44 with the failure recorded.
Jordan type [4,…,4] is not claimed in Lean, only measured. Very even
classes that mix part sizes, such as [4,4,2,2], are out of scope. They
need a different polynomial, or no single one may work.

## Outcome (recorded after the run)

* **P43 held:** `lie_Nb` for skew B, and `sq_Nb` giving
  N² = N₁(AB − BAᵀ) when A² = 0.
* **P44 held:** `not_SO_conjugate_of_sq`.
* **P45 held:** `aq_det` shows the determinant of [[0, J], [−J, 0]] is a
  unit. `very_even_four_obstruction` gives the split in SO(8k) for every k
  whenever 2 ≠ 0. Standard axioms only.
* Control: `square_control.py` over 𝔽₁₀₇ with a fresh seed. Jordan type
  [4,4] at 2n = 8 and [4,4,4,4] at 2n = 16. The N² sign is +1 on 100
  SO-conjugates and −1 on 100 determinant −1 conjugates.
* Not claimed in Lean: the Jordan type of the construction, which is
  measured. Mixed very even classes are not covered.
* Failed compiles: one unused simp argument, and a missing
  `fromBlocks_sub` lemma. The workaround was `sub_eq_add_neg`.
