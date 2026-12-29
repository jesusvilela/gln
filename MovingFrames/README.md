# How much history can an endpoint carry?

For a nilpotent operator N, follow a vector until its next step is zero.
Looking only at that final vector, can we recover how far back its chain extends?
The fork asks precisely this local question inside a much larger arithmetic statement.

$$K_j(N)=\ker N\cap\operatorname{im}N^j.$$

Membership means that some history of length j ends here. A longer history also
qualifies. We study this descending family from the challenge, distinct from
the full centered monodromy weight filtration.

## 01 · Locate the arithmetic dependency

[Source audit](phase01.py) checks the original Git blob and 15 selected declaration
anchors. Read the arrows it prints as “uses”. The optional index covers the whole
file, finding 4,803 declaration headers at this revision. It uses short names,
earlier line positions and the first paragraph of each declaration. Overloading,
comments, syntax and local binders can produce false matches or omissions.
It is a navigation aid. Only Lean elaboration can resolve actual dependencies.

| Source in the frozen challenge | Why it matters |
|---|---|
| [Weil–Deligne data and Iso](../Challenge.lean#L1191-L1205) | A change of basis must intertwine both N and the Weil action. Only the first condition enters the endpoint calculation. |
| [K, prim and par](../Challenge.lean#L1225-L1232) | Successive trace differences separate chains by length. The parameter then packages their characters with the depth and a shift. |
| [Tensor](../Challenge.lean#L24636-L24637) and [sum](../Challenge.lean#L34334-L34335) | The same two parts give different operators depending on how they are joined. |
| [IsPair and reciprocity operations](../Challenge.lean#L34253-L34275) | Local parameter comparison enters the arithmetic requirements. These include much more than the behavior of N. |

For a single chain of length three the endpoint appears at depths 0, 1 and 2,
then disappears at 3. Subtracting successive dimensions gives 0, 0, 1.
For characters the analogous subtraction needs invariant subspaces.
[trOn](../Challenge.lean#L1154-L1155) returns zero when stability fails.
[dec](../Challenge.lean#L1181-L1182) uses choice, so its definition alone
does not establish the requested character decomposition.

## 02 · Change the frame, carry the history

[Phase02](Phase02.lean) proves nesting and transport. When X is invertible
and XN = MX, the equation x = Nʲu becomes Xx = MʲXu. The same change
carries Nx = 0 to M(Xx) = 0. Surjectivity recovers a starting vector in
the original frame and injectivity recovers the equations.

Thus X sends each entire layer onto the corresponding layer. One can repeat
this argument through successive changes of frame. An arbitrary time-dependent
operator need not satisfy the intertwining hypothesis.

The matrix lemmas identify exactly the expression used at line 1225 and
accept the invertible matrix from the N clause of Iso.

## 03 · Join parts without coupling their steps

[Phase03](Phase03.lean) proves

$$K_j(N\oplus M)=K_j(N)\oplus K_j(M).$$

A pair has a j-step history precisely when its two coordinates each have one.
The starting vectors can be chosen independently and paired. A permutation
of the coordinates can hide this fact on the page. The theorem
`reindexed_sum` undoes any such numbering, including the challenge's
`finSumFinEquiv`. Iterating the binary theorem handles nested finite sums.

## 04 · Weave the two histories

[Phase04](Phase04.lean) uses the tensor operator
$D=N\otimes I+I\otimes M$. Each step has two wordlets, L and R.
They commute because they act on separate factors. Their order can be
forgotten only if we retain the number of ways to weave the word.

Take $N^i u=x$, $M^j v=y$ with $Nx=My=0$. In a word of length $i+j$,
more than i left steps kill the first factor. Fewer than i force too many
right steps. All surviving words contribute exactly the same endpoint.

$$D^{i+j}(u\otimes v)=\binom{i+j}{i}x\otimes y.$$

This identity holds over any field. In characteristic zero we can divide
by the multiplicity to obtain $x\otimes y\in K_{i+j}(D)$.
Also, if $N^a=M^b=0$ with positive a,b, then $D^{a+b-1}=0$ in every
characteristic. The matrix theorem checks this cutoff after the precise
Kronecker reindexing at line 24637.

### Where the simple picture breaks

Take two identical chains $e_1\mapsto e_0\mapsto0$ and write
$e_{ab}=e_a\otimes e_b$. The steps LR and RL both land at $e_{00}$,
so $D^2 e_{11}=2e_{00}$. Over the rationals the history starts at
$e_{11}/2$. Over the field with two elements the entire square vanishes.
The nonzero endpoint $e_{00}$ has lost its length-two history.

There is also a direction $e_{01}-e_{10}$ killed by D. It lies outside
the line spanned by the tensor of the two kernels. Thus even at depth zero,
the inclusion of pure endpoints cannot be promoted to equality of spaces.
[Exact controls](examples.py) check these identities and enumerate all
16 binary vectors. The two effects distinguish multiplicity from cancellation.

## Reproduce

From the repository root with the pinned Lean 4.34.1 and Mathlib dependencies
available, run

```sh
lake env bash MovingFrames/check.sh
python3 MovingFrames/phase01.py --index
```

The second command optionally writes challenge-index.tsv. The first uses
a temporary output directory and checks warnings as errors. [Audit](Audit.lean)
prints the axiom dependencies of ten results. The local run reported only
propext, Classical.choice and Quot.sound. These modules import Mathlib directly.
They leave Challenge.lean and all default build targets untouched.

**Scope.** These are local linear algebra theorems. No assertion here proves
Weil character decomposition, the full parameter identities, automorphy or
global reciprocity. The abstract tensor layer theorem and the reindexed matrix
cutoff are separate results. A coordinate identification for the full tensor
layer theorem remains to be formalized.
