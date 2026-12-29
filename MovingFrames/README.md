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

## 05 · How a change of frame travels up a tower

[Phase05](Phase05.lean) reads the block formula in
[IsInduced](../Challenge.lean#L23472-L23474) from the input coset outwards.
For $K\subset H\subset G$, write $g r_x=r_{x'}h$ and $h s_y=s_{y'}k$.
Then

$$g(r_xs_y)=(r_{x'}s_{y'})k.$$

The outer representative has absorbed part of the motion. Only h reaches the
inner frame. Lean checks the factorization, its cocycle law under successive
moves, uniqueness given unique coordinates, and agreement on a labelled block
with the nested action. The theorem uses compatible representatives.
Arbitrary independent choices of representatives require a change of basis.
The chart hypotheses do not construct the full induced Galois representation.

[Restriction](../Challenge.lean#L24641) keeps N fixed. When inertia acts
through a smaller group, any previously fixed endpoint stays fixed, and new
ones may appear. This inclusion holds separately at every depth. It does
not identify the Frobenius operators at two places.

## 06 · What would Euler need to ask twice?

[Phase06](Phase06.lean) starts at the [inverse local factor](../Challenge.lean#L1237-L1241).
With trivial inertia and variable T it reads $\det(1-TF\mid\ker N)$.
Can this factor, even together with F on the whole space, tell us how
the four coordinates are joined?

Take $F=\mathrm{diag}(1,q,q^2,q)$ over the complex numbers with q a prime
power. Use the convention $FN=qNF$ and the basis a,b,c,d.

| Operator | Nonzero steps | Chain lengths | Kernel | Image of the square |
|---|---|---|---|---|
| A | a → b → c | 3, 1 | span(c,d) | span(c) |
| B | a → d and b → c | 2, 2 | span(c,d) | zero |

Both inverse factors are $(1-q^2T)(1-qT)$. The endpoint c remembers
a two-step history only in A. The difference survives any change of frame
by Phase 02. This is a local example without a purity assumption.

### The second question uses Phase 04

Tensor each system with the same chain of length two, with bottom weight q
and top weight 1. In bottom and top coordinates the total operator is
$(x,y)\mapsto(Nx+y,Ny)$. Its kernel consists exactly of pairs
$(x,-Nx)$ with $N^2x=0$. Thus the second question sees one step further.

Lean checks the coordinate descriptions. For A the first coordinate of x
must vanish. For B all four are free. Frobenius on the graph acts by qF
on x, since $FN=qNF$. Reading the diagonal entries gives the following
inverse factors by hand.

$$P_A^{(2)}(T)=(1-q^2T)^2(1-q^3T),\qquad
P_B^{(2)}(T)=(1-qT)P_A^{(2)}(T).$$

### What can a family of questions recover?

For a single probe chain of length m, each successive coordinate satisfies
$x_{r+1}=-Nx_r$, ending with $Nx_{m-1}=0$. Hence the kernel is the graph
over $\ker N^m$. In characteristic zero the degree of the inverse factor
equals its dimension when inertia is trivial and Frobenius invertible.
Writing that degree as d(m), with d(0)=0, the difference d(m)−d(m−1)
counts chains of length at least m. Each chain of length s contributes
min(m,s). This recovers the Jordan lengths, without identifying a global
automorphic representation. This general argument and the determinant
computations are mathematical deductions outside the Lean proofs.

A global product made from identical local factors agrees wherever the
products converge. Analytic continuation alone cannot separate identical
germs. The example supplies no global pair. The open arithmetic question is
which local probes can actually be realized together by global data.

### Recheck the two additions

Both files use only Lean 4.34.1 Init. From the repository root run

```sh
lean -DwarningAsError=true MovingFrames/Phase05.lean
lean -DwarningAsError=true MovingFrames/Phase06.lean
```

The combined check.sh now covers phases 01–09, including these two files.

## 07 · From one endpoint to an entire history

[Phase07](Phase07.lean) generalizes the two-step calculation. Choose the
probe basis from bottom to top. For a chain with unit steps, the j-th
coordinate of the total operator is $Nx_j+x_{j+1}$, with boundary $x_m=0$.
Continue the coordinates by zero. Once the first coordinate is chosen,
every later one is forced.

$$x_j=(-N)^j x_0,\qquad N^m x_0=0.$$

Lean proves a linear equivalence between these sequences and the kernel of
$N^m$ for every m, including zero. The choice of chain coordinates is the
input model. Identifying an arbitrary arithmetic tensor representation with
these coordinates remains a separate step. This argument uses no division
by binomial coefficients. It works even where the Phase 04 pure endpoint
construction loses multiplicity in positive characteristic.

## 08 · Read the architecture from the increments

[Phase08](Phase08.lean) proves two complementary statements. Write d(m) for
the dimension calculated in Phase 07. Restrict N to its m-th image. Its
kernel is precisely the layer from Phase 02, and its image is the next
image. Rank-nullity gives

$$d(m+1)-d(m)=\dim K_m(N).$$

This calculation needs no basis and no nilpotence assumption. For a list of
Jordan lengths s, a chain of length r contributes min(m,r) to d(m).
Lean proves that the difference of consecutive increments of this sum
counts the chains of length exactly m+1. The list theorem assumes the
profile formula. It does not construct a Jordan basis from a matrix.

| Lengths | d(0) | d(1) | d(2) | d(3) | d(4) | Successive increments |
|---|---:|---:|---:|---:|---:|---|
| 3, 1 | 0 | 2 | 3 | 4 | 4 | 2, 1, 1, 0 |
| 2, 2 | 0 | 2 | 4 | 4 | 4 | 2, 2, 0, 0 |

At depth one both answers are two. The first row loses one chain immediately.
The second loses both together one step later. This explains the separation
observed in Phase 06.

## 09 · From Riemann's series back to Euler's factors

[Phase09](Phase09.lean) asks how little of the analytic comparison suffices.
Suppose at each required depth the two ordinary Dirichlet series converge
absolutely sufficiently far right and agree for all sufficiently large real
arguments. The threshold may vary with depth. Mathlib's L-series uniqueness
theorem then identifies every positive-index coefficient.

Fix a rational prime p. The exact local hypothesis at depth m is

$$P_m(T)\sum_{k\ge 0} a_m(p^k) T^k=1$$

as a formal power series. The same condition must hold on the other side.
Equality of the coefficients forces equality of the inverse polynomials by
uniqueness of the reciprocal. No analytic continuation is used. Lean only
needs p nonzero for this implication. Primality enters the arithmetic
interpretation of the coefficient identity.

The second hypothesis identifies the degree of each polynomial with the
chosen dimension profile. The spectral degree lemma verifies this for a
product of one linear factor per coordinate with nonzero eigenvalues.
Nontrivial inertia may leave fewer visible coordinates. A degree computed
on inertia invariants cannot silently be assigned to the whole kernel.

| Verified implication | Data needed |
|---|---|
| Equal layer dimensions at depth m | Calibrated probe comparisons at m and m+1 |
| Equal counts of length m+1 | Calibrated chain profiles at m, m+1 and m+2 |
| Same positive lengths up to permutation | Common upper bound B and comparisons at depths 0 through B+1 |

The last bound is sufficient. Depth zero can be supplied by the trivial
factor 1. No optimality claim is made.

### Where a rational prime loses the name of a place

For two degree-one places above p, exchanging distinct factors P and Q
preserves their product. Lean checks the ordered pairs differ. Even perfect
knowledge of the product leaves this ambiguity. More generally the rational
prime can see a product of factors with variables raised to residue degrees.
The isolation assumption needs an arithmetic proof or additional observations
that separate the places.

The formal implication runs from global equality to local recovery. To go
back up, one must construct global probe families with the desired local
types, prove the coefficient and degree identities, and obtain the analytic
comparisons. These are open here. The proofs do not import Challenge.lean
or establish its reciprocity assertions.
