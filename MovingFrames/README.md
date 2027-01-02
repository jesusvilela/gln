# How much history can an endpoint carry?

New here? The [reading guide](GUIDE.md) lists the results and the shortest
path through the files.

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

The combined check.sh now covers phases 01–190, including these two files.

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

## 10 · A place can move between charts without losing its name

[Phase10](Phase10.lean) treats the finite fibre above a prime as a discrete
space. Each chart covers a subset and uses its own permutation of the
indices. Moving from c to d means reading a label in c and finding the
same ideal in d. Lean proves that a detour through a third frame gives the
same answer. The frames can vary independently. This is the discrete
change-of-coordinates part of the moving moving frame.

The sheaf here is the sheaf of functions with a specified value type at
each point. Lean proves existence and uniqueness of a glued function from
agreement on overlaps, including the transport of dependent values. This
is a direct proof of the gluing law for this sheaf.

What should a chart measure? For a target v the Chinese remainder theorem
gives a single integral element a whose residue is 1 at v and 0 at each
other place above p. The rest of the proof only uses the zero pattern.
Distinct target places give distinct survival patterns.

## 11 · Ask Euler before collecting equal norms

[Phase11](Phase11.lean) takes an ideal I and keeps it if every place above
p dividing I has nonzero residue of a. This test is multiplicative because
a prime divides a product exactly when it divides at least one factor.
Ideals supported away from p always pass. Only the finite fibre is tested,
so accidental divisors of a elsewhere cause no damage.

For a complex weight b on integral ideals form a global sequence

$$g_v(n)=\sum_{\mathrm N I=n,\ I\text{ passes at }v} b(I).$$

Lean proves that if $\mathrm N v=p$, then for every $k\ge 0$,

$$g_v(p^k)=b(v^k).$$

The induction starts at the unit ideal. For positive k a maximal ideal above
p divides I. The test forces this divisor to be v. Remove it, divide the norm
by p and repeat. This also excludes mixed products. No multiplicativity of
b is required.

### A hand calculation at 5

In the Gaussian integers, the two places are given by i mapping to 2 or
−2 modulo 5. The element 3+4i evaluates to 11 and −5, hence to 1 and 0.
Call the places v and w in that order. At norm 25 the ordinary coefficient
adds the weights on v², vw and w². The first selector keeps only v².
Its conjugate keeps only w². Even if the two weights happen to be equal,
the tests select different ideals. This illustration is separate from the
general Lean proofs.

## 12 · One family of observations in every frame

[Phase12](Phase12.lean) indexes places canonically by maximal ideals over
p. For an infinite Dedekind domain finite free over the integers, assume
every such place has norm p, as at a completely split prime. Finiteness of
the fibre follows from finiteness of the norm-p set. No enumeration is
required. The single-place result also works in a mixed fibre when its
full finite list is supplied and the target has norm p.

* **split_probes** chooses selectors for all places simultaneously, before
  choosing the weights. Every chart reads a unique global array indexed by
  place, probe depth and integer norm. The construction uses classical choice.
* **compatible** allows independent choices of integral lifts in each frame.
  The entire sequences agree on overlaps because the selection predicates
  agree. Equality holds at all norms.
* **family** derives the Phase 09 isolation condition from the local reciprocal
  polynomial at powers of one ideal. **reconstruct** then proves equality of
  the two chain partitions up to permutation, assuming degree calibration,
  bounded positive chain lengths and SameTail for these filtered series at
  depths zero through B+1.

Euler's local multiplication and Riemann's uniqueness question meet at the
order of operations. Filtering the ideal coefficients first preserves the
place label. Analytic comparison can then recover that labelled answer.
Exchanging two factors in a previously aggregated series remains invisible.

**Boundary.** These are global coefficient probes. They require access to
ideal-indexed data. Equality of the original unsieved series does not imply
equality of the filtered series. The proofs do not construct automorphic
representations or Hecke characters realizing the probes, prove convergence
or comparison for the challenge's families, or identify local monodromy
degrees at ramified places. All one hundred and ninety phases can be checked together with
`lake env bash MovingFrames/check.sh`.

## 13 · Which character did we actually construct?

[Phase13](Phase13.lean) identifies the modulus hidden in the CRT selector.
Fix v over p and multiply the other prime ideals over p to form M.
An integral ideal I survives exactly when it is coprime to M. Indeed,
coprimality with each other maximal ideal says that none divides I.

$$\epsilon_M(I)=\mathbf{1}_{I+M=\mathcal O}.$$

Lean packages this function as a multiplicative map into the complex numbers.
It is the principal character on ideals coprime to M, extended by zero.
[Phase15](Phase15.lean) proves that weighting the ideal coefficients by
this map reproduces the Phase 11 sieve at **every** integer norm.

There is an important distinction at the excluded primes. The trivial
idele-class character takes value one everywhere. The zeros here come from
the convention of omitting Euler factors at the modulus. The mask itself
cannot take values in complex units when a competing place is excluded.
The [challenge's Hecke structure](../Challenge.lean#L580-L583) requires
a continuous unit-valued map trivial on principal ideles. We have established
the ideal-side formula. We have not constructed a new primitive character.

## 14 · Let the frame change with the competitor

[Phase14](Phase14.lean) asks how to isolate one ideal without assuming a
single test already isolates it. Fix a norm and a target I. For each
other ideal J of that norm choose a test f with f(I) different from f(J).
The choice may vary with J. Suppose the available tests contain 1 and
are closed under pointwise multiplication.

If b is the difference of the two systems of coefficients, our observations
say that the sum of b times each test is zero on this finite fibre.
Replace b by the function

$$b'(K)=b(K)(f(K)-f(J)).$$

Every new observation against g still vanishes. It is the observation
against fg minus f(J) times the observation against g. The competitor J
has disappeared. Every earlier zero survives, and the target has acquired
a nonzero multiplier. Induction leaves only the target.

For two places with coefficients x and y, the two readings x+y and
αx+βy recover x by subtracting β times the first reading and dividing by
α−β. The induction is this same operation on a larger fibre. Linear
combinations occur in the proof. Only the original tests and their
products need analytic comparisons.

## 15 · From twisted series to the length of one chain

[Phase15](Phase15.lean) combines the finite argument with uniqueness of
Dirichlet series. For each test f the coefficient at n is the sum of
b(I)f(I) over ideals of norm n. Absolute convergence sufficiently far
right and equality on a real tail give equality of these coefficients
for positive n. Thresholds may vary between comparisons.

At a place v of norm p, apply Phase 14 to the target vᵏ for each k.
The test family may change with k and probe depth. Recovering all these
coefficients identifies the reciprocal power series, hence its inverse
polynomial. With the local degree calibration from Phase 12, comparisons
at depths m, m+1 and m+2 recover the number of chains of length m+1.

**Negative control.** If every test factors through the absolute norm,
two distinct places of norm p give identical readings on the individual
ideals. Even infinitely many such tests cannot meet the required separation
condition. This is a failure of the observations before analytic continuation
enters the argument.

**Scope.** The deletion mask is a proved separator. The more general
theorem also accepts nonvanishing tests if a product-closed separating
family and the twisted comparisons are supplied. It does not derive those
comparisons from the original untwisted equality. A construction of suitable
idele-class twists with the analytic identities for the challenge remains
open. Three depths still involve all prime-power exponents in this proof.

Run `lake env bash MovingFrames/check.sh` to check phases 01–190 together.

## 16 · Which changes of frame really distinguish two ideals?

[Phase16](Phase16.lean) starts with a map q into a finite abelian group G.
Take all complex characters of G and compose them with q. Mathlib's duality
theorem gives the precise limit of these observations. Some character
distinguishes x and y exactly when q(x) and q(y) differ. The resulting tests
are finite, closed under multiplication, everywhere nonzero and include 1.

For nonzero integral ideals take q to be the actual ideal class map.
It is multiplicative, and the characters are trivial on principal ideals.
The value assigned at the zero ideal merely makes the functions total.
The positive norm fibres used in the proof never contain that ideal.
These are unramified characters on the ideal side. We do not construct
the continuous idelic maps required by Challenge.lean.

There is an unavoidable loss of information. Raise any two classes to
the exponent of the group and they both become the identity. Even all
characters together can no longer separate them. Phase 15 asked for
comparisons at every power. Do we need that much?

## 17 · How far must Euler's expansion be read?

[Phase17](Phase17.lean) answers this for local inverse polynomials of
degree at most B. Suppose PS = QT = 1 as formal power series. Then

$$Q-P=(S-T)PQ.$$

Agreement of S and T through degree B forces the same agreement of Q
and P. There are no higher polynomial coefficients left to compare.
Lean proves this using truncation of formal series. No convergence or
evaluation at a complex point enters the argument.

The bound is sharp for arbitrary normalized polynomials. For B positive,
1 and 1−Xᴮ have reciprocal series that first differ at degree B.
This last example is a hand check.

## 18 · The first collision of two places

[Phase18](Phase18.lean) combines the preceding results with uniqueness
of Dirichlet series from Phase 15. The exponent cutoff B here bounds
the **polynomial degrees**. The earlier cutoff on chain lengths plays
a different role.

Suppose exactly two maximal ideals v and w lie over p and both have
norm p. Put

$$r=\operatorname{ord}([w][v]^{-1}).$$

Every ideal of norm pᵏ is vⁱwʲ with i+j=k. Relative to the target vᵏ
its ideal class differs by the j-th power of the displayed ratio.
Two consequences are verified in Lean.

* For k below r, every competitor differs from the target in the class
  group. Some character detects the difference.
* At k=r, the distinct ideals wʳ and vʳ have equal norm and identical
  readings under every ideal-class character.

For example, if the ratio has order three, the successive competing
ratios at depth two are g and g². At depth three the competitor w³
contributes g³=1. This is a calculation in a cyclic subgroup, without
an assertion about a particular number field.

**The exact separation test for this two-place case is B < r.** Failure
at r concerns individual coefficient identification by these characters.
It does not prove that no other arithmetic constraint can determine the
polynomial. In a class-number-one field r=1, so ordinary class characters
already fail at the first positive power. The Gaussian example of Phase 11
still works with the deletion mask.

### What the bridge now requires

For a fixed depth, finite_factor permits a different finite abelian
label space at each exponent through B. An arbitrary labelling gives
tests on a set. Multiplicative arithmetic twists require multiplicative
labels on the relevant ideals. The ideal class specialization class_count
uses the same finite family at all these exponents and three consecutive
depths to compare one chain multiplicity. For the two-place case,
order_test supplies its separation premise when B < r.

The local reciprocal identities, degree calibration and equality on a real
tail of the absolutely convergent twisted series are still inputs. The
number of required series is finite. Equality on a real tail is an analytic
hypothesis, not a finite numerical check. No untwisted comparison alone
is promoted to a family of twisted equalities.

## 19 · When do many places first collide?

[Phase19](Phase19.lean) drops the restriction to two places. It was
[pre-registered](PREREG-19-21.md) before any proof. Give every place u a
label c(u) in a commutative group and fix the target v. A competitor of
norm pᵏ is an exponent vector a of total degree k other than k at v.

Remove the target from a competitor and keep what is left, a vector b
vanishing at v. The competitor collides exactly when

$$\prod_u \bigl(c(u)/c(v)\bigr)^{b(u)}=1 .$$

Call such a b a zero-sum word. Its length |b| can be anything from 1
to k. Lean proves that every competitor of depth k is separated from vᵏ
exactly when no zero-sum word has length between 1 and k.

The first collision depth r is therefore the least length of a zero-sum
word. It cannot exceed the order of any single ratio c(u)/c(v). It can be
much smaller. With two competing ratios g and g⁻¹ the word of length two
collides, whatever the order of g. With exactly two places Lean recovers
the Phase 18 order. A brute-force search over 1,996 labellings of small
groups, run before the proof, found no counterexample.

**Refinement.** If the labels factor through a homomorphism to a coarser
group, every zero-sum word of the finer labels maps to one of the coarser
labels. A finer label group never separates less deeply.

## 20 · The same test on actual ideals

[Phase20](Phase20.lean) assumes every place above p has norm p. Each
ideal of norm pᵏ is then a monomial in the places with total degree k.
Its ideal class is the same monomial in the classes. Two consequences
follow in Lean.

* **word_test** turns the absence of short zero-sum words into the
  separation premise of Phase 18. **word_count** then compares one chain
  multiplicity with any number of places.
* **word_collision** turns a zero-sum word of length s into a distinct
  ideal of norm pˢ with the same reading under every class character.

The collision ideal lies below one of the competing places, while the
target power does not. This gives the inequality. The two-place theorem
of Phase 18 is the special case with one ratio.

## 21 · Breaking the class-group barrier at 5

In ℤ[i] every ideal is principal. Class characters are trivial, so they
already fail at the first positive power. Can unit-valued finite-order
labels reach any prescribed depth?

[Phase21](Phase21.lean) labels x prime to an integer M by its residue
in (ℤ[i]/M)ˣ, modulo the images of ±1 and ±i. Quotienting by the units
makes the label independent of the chosen generator. The two places
above 5 are generated by 2+i and 2−i.

A collision at length s means that M divides

$$z=\varepsilon(2+i)^s-(2-i)^s$$

for a unit ε. Reduce modulo 2−i, where i becomes 2 in ℤ/5. The
first term becomes a nonzero multiple of 4ˢ and the second vanishes, so z
is nonzero. The parallelogram law bounds its norm by 4·5ˢ. A nonzero
multiple of M has norm at least M². Lean proves:

$$M \text{ prime to } 5,\quad 4\cdot5^B<M^2 \implies B<\operatorname{ord}\bigl([2-i]/[2+i]\bigr).$$

The label group is finite. Phase 19 then separates every competitor up
to depth B. Phase 16 supplies a character for each competitor. These
labels are the finite-order characters of ray class groups of modulus M.
The Lean statements concern the finite group and its characters.

### Exact control

[ray_control.py](ray_control.py) computes the true collision depth r(M)
for every M ≤ 400 prime to 5, by direct iteration. The pre-registered
prediction was that the bound never fails. It held in all 319 cases. The
bound is attained for M = 3, 4, 6, 7, 8, 11, 13 and 22, among others.
For most larger M it is loose: r(101) = 25 where the proof guarantees 5,
and r(363) = 132 where it guarantees 7.

*Correction (§63).* An earlier version said the bound is attained only for
small moduli. That rested on a list the script truncated to its first
eight entries. §63 proves the bound is attained for moduli of every size.

| M | proved lower bound | computed r(M) |
|---:|---:|---:|
| 7 | 2 | 2 |
| 13 | 3 | 3 |
| 31 | 4 | 4 |
| 101 | 5 | 25 |
| 363 | 7 | 132 |

**What is now settled.** For this fibre, the separating families that
Phase 15 needs exist among unit-valued finite-order labels, at any depth.
The obstruction of Phase 18 belongs to the class group, not to characters
in general.

**What remains open.** Each ray character still needs its own twisted
comparison, SameTail for the twisted series at three depths. Nothing
here derives these from the untwisted equality. The labels are defined on
generators, not yet as a map on `Ideal ℤ[i]`. We have no `Fibre`
instance for ℤ[i], so the wiring into `finite_factor` is not formalized.
The argument uses the finiteness of the units of ℤ[i]. In a field with
infinitely many units, the statement that each fixed pair of places is
separated by some modulus needs a different argument. It is not claimed.

## 22 · The Gaussian fibre, as Phase 11 requires it

This cycle was [pre-registered](PREREG-22-24.md). Phase 21 labelled
generators. [Phase22](Phase22.lean) builds the structure the earlier
phases actually consume. The coordinates (re, im) give a ℤ-linear
equivalence with ℤ², so ℤ[i] is free and finite of rank 2 over ℤ.

The ideals (2+i) and (2−i) are maximal because their generators have
prime norm 5. They are distinct, since reduction modulo 2−i kills one
generator and not the other. Every maximal ideal containing 5 contains
one of the two factors of 5, so the list is complete. This gives a term
`fibre : Fibre GaussianInt (Fin 2) 5`.

Both places have absolute norm 5. The product of the two norms is the
norm of (5), which is 5² because ℤ[i] has rank 2. Neither factor is 1.

## 23 · A label for every ideal

[Phase23](Phase23.lean) defines the ray label of an ideal as the label of
its chosen generator, when that generator is invertible modulo M. Any
other generator differs by a unit, and the ray group is taken modulo
the units. Lean proves that the label of span{x} is the label of x,
whichever generator was chosen. On the monomials of the fibre it is the
monomial in the two place labels.

**Convention.** Ideals not prime to M receive the label 1. *Corrected
after review (Phase 32):* this is worse than a change of Euler factors at
primes dividing M. The label is not multiplicative on mixed products.
At M = 11, (11) and (11)(2+i) get 1 while (2+i) does not. So the twisted
series are not Euler products and are not Hecke L-series. Phase 24 uses
only fibre ideals above 5 with M prime to 5, where multiplicativity holds
(`idealLabel_mono`, and in general `idealLabel_mul` for ideals coprime
to M). The right arithmetic object is the character extended by zero,
built in §53.

## 24 · Recovery at 2+i

[Phase24](Phase24.lean) proves that these labels satisfy the separation
premise of Phase 18's `finite_factor` at every exponent k ≤ B, when M is
prime to 5 and 4·5ᴮ < M². The proof goes through Phase 20's monomials
and Phase 21's depth bound. Two consequences follow.

* **ray_factor.** Equal ray-twisted tails at one depth identify the local
  inverse polynomial at 2+i, if its degree is at most B.
* **ray_count.** Equal ray-twisted tails at depths m, m+1 and m+2 give
  the number of chains of length m+1, with profiles bounded by B.

The label group is the same finite group at every exponent. For B = 2
the smallest admissible modulus prime to 5 is 11.

[fibre_control.py](fibre_control.py) lists the ideals of norm 5ᵏ directly
from a²+b² = 5ᵏ, without Phase 20's monomial description. It finds k+1
ideals for each k ≤ 6. For M = 11, 13, 26 and 101 it confirms that the
label does not depend on the generator and that every competitor up to
the proved depth has a different label. At M = 11 the first actual
collision occurs at depth 3, just past the guaranteed 2. So the bound
is exact there.

**Boundary.** The ray-twisted SameTail hypotheses remain inputs. No
result derives them from the untwisted comparison. Continuity of the
corresponding idele-class characters is not formalized. Nothing here
treats fields with infinitely many units.

## 25 · Beyond GLₙ: two histories that agree

For GLₙ, Phases 07–08 recover the Jordan partition of N from its kernel
profile. That the partition determines the conjugacy class is classical
Jordan theory, formalized later in §50. For another reductive dual group, probes through its standard
representation see N only up to GL-conjugacy. Where does this first lose
information? The cycle was [pre-registered](PREREG-25-27.md).

[Phase25](Phase25.lean) uses R⁴ with the split form G pairing e₁ with e₃
and e₂ with e₄. Two elements N₁, N₂ of so(G) have square zero and rank 2,
so Jordan type [2,2]. The image of N₁ is span(e₁, e₂), the image of
N₂ is span(e₁, e₄). The swap P of e₂ and e₄ preserves G, has
determinant −1 and satisfies P N₁ = N₂ P. By Phase 02 it carries every
layer of N₁ onto the corresponding layer of N₂. At every depth the
standard representation sees the same history.

## 26 · The second question separates them

[Phase26](Phase26.lean) lets X act on Λ²R⁴ through its 2×2 minors C(X).
Lean proves the Cauchy–Binet law C(AB) = C(A)C(B) and the Laplace identity
C(X)ᵀ H C(X) = det X · H for the wedge pairing H. The Hodge star of G is
S = C(G)H, and S² = 1. For **every** X with XᵀGX = G,

$$C(X)\,S=\det X\cdot S\,C(X).$$

Orthogonal maps of determinant 1 commute with S and reflections
anticommute. The test is whether C(1+N) fixes the image of 1 + S. When 2
is a unit this image is the self-dual half Λ²₊, and the test reads "fixes
every self-dual vector" (Phase 32). Over ℤ/4 it is strictly weaker:
diag(3,1,3,1) passes it yet moves e₁∧e₂, as the external review showed. It is invariant under conjugation by SO(G).
It holds for N₂ and fails for N₁. Hence:

> `not_SO_conjugate`: no X with XᵀGX = G and det X = 1 satisfies
> X N₁ = N₂ X, over any commutative ring in which 2 ≠ 0.

The hypothesis on 2 is needed. The entries that detect the failure for N₁
are ±2, so over a ring with 2 = 0 this test is blind. The identity for S
is proved for all orthogonal X, not only for generators. No fallback was
used.

This is the Phase 18 pattern at the level of groups. One family of probes,
here the standard representation, merges two classes. A frame change
fixing every invariant that family can see, here the reflection P, is
responsible. A finer probe, the action on Λ²₊, separates them.

## 27 · The census over finite fields

[so4_census.py](so4_census.py) generates O(G) over 𝔽₃ and 𝔽₅ from all
reflections. Its orders 1,152 and 28,800 agree with 2q²(q²−1)². It then
enumerates all of so(G) and all square-zero elements of rank 2.

| q | |SO(G)| | rank-2 square-zero nilpotents | SO-orbits | O-orbits |
|---:|---:|---:|---:|---:|
| 3 | 576 | 16 | 2 of size 8 | 1 |
| 5 | 14,400 | 48 | 2 of size 24 | 1 |

The Phase 26 test is constant on each SO-orbit and takes both values,
while each O-orbit contains both. This is exactly the pre-registered
prediction. Not pre-registered: no square-zero element of rank 1 exists,
matching the rule that even parts of an orthogonal partition have even
multiplicity.

**Boundary.** This is the first very even case, SO(4) and partition
[2,2]. The general statements are classical. Very even partitions of 2n
split into two SO(2n)-orbits, the standard profile cannot separate them,
and half-spin representations can. They are not formalized here. Nor are
exceptional groups, Bala–Carter theory, or any transfer of a global
parameter.

## 28 · Blindness in every dimension

Does the SO(4) phenomenon persist in higher rank? This cycle was
[pre-registered](PREREG-28-30.md), including a prediction that failed.

[Phase28](Phase28.lean) proves two statements for every n. For any form G,
any invertible X with XᵀGX = G carries the Lie algebra of G to itself,
and it carries every layer of N onto the corresponding layer of XNX⁻¹.
For the split form of dimension 2(n+1), the swap of the first coordinate
pair is such an X with determinant −1. So `blind` holds: for every N in
split so(2n+2) there is an orthogonal reflection giving an element with
identical history. The standard representation never sees the difference
between the two components of O(2n).

## 29 · Where the blindness can bite

Whether XNX⁻¹ is also an SO-conjugate of N depends on the class. Very even
partitions have all parts even, each with even multiplicity. Lean proves
they have size divisible by 4. So the phenomenon can only appear in
SO(4k). The census below confirms that very even partitions of 4k are
counted by p(k) for k ≤ 6, as they should be, since each is a doubled
partition of k, with parts doubled.

## 30 · The census in SO(8), and a prediction that failed

[very_even_census.py](very_even_census.py) works over 𝔽₁₀₁. There −1 is a
square, so every block form it builds is split. For each orthogonal
partition it builds a standard nilpotent from Jordan blocks and checks
the partition by Phase 08's rank formula.

* **Classes with an odd part.** This covers all 10 orthogonal partitions
  of 8 except two, and all 5 of 6. The map −1 on one odd block and 1
  elsewhere is orthogonal, of determinant −1, and commutes with N. So the
  O-orbit is a single SO-orbit. The very even classes in SO(8) are exactly
  [4,4] and [2,2,2,2].
* **The star on Λ⁴.** This space has dimension 70. S² = 1 and
  C(X) S = det X · S C(X) held for 200 random orthogonal X, built from
  reflections. This is measured, not proved. The Lean proof covers only
  dimension 4.
* **The failed prediction.** Phase 26's test, whether C(1+N) fixes all of
  Λ²₊, was predicted to separate at 2n = 8. It does not: it is false for
  both components, for [4,4] and for [2,2,2,2]. At 2n = 4 it is true for
  one component, which is why it worked there.

### The repaired invariant, tested on fresh data

The failed run showed a difference in the rank r₊ of
(C(1+N) − 1)(1 + S). This is the dimension of the image of C(1+N) − 1
on the self-dual half. It was then pre-registered separately and tested
by [rank_invariant.py](rank_invariant.py), with a new prime 109 and a
new seed.

| class | r₊ on 100 SO-conjugates | r₊ on 100 det −1 conjugates |
|---|---:|---:|
| [4,4] | 25 | 29 |
| [2,2,2,2] | 14 | 20 |

All eight non-very-even classes take one value on both components.
Rank is preserved by conjugation with an invertible matrix commuting with
S, so this is an SO-invariant wherever the star identity holds.

**Status.** For every n, the standard representation's blindness is
proved. The restriction of very even classes to dimensions 4k is proved.
The separation itself is proved for SO(4) only. At SO(8) it is measured
and independently replicated, but it rests on a sampled identity. A Lean
proof for all n would first need Cauchy–Binet, Laplace expansion and the
Hodge star on exterior powers. Mathlib does not yet provide them.

## 31 · Cauchy–Binet in every size

This is the first brick of the general-n proof. It was
[pre-registered](PREREG-31.md). [Phase31](Phase31.lean) defines the
compound C_n(X) as the matrix of `exteriorPower.map n X` in Mathlib's
subset basis of ⋀ⁿ R^m. Three results hold over any commutative ring,
for every m and n:

* `compound_mul`: C_n(AB) = C_n(A) C_n(B). This is functoriality.
* `compound_apply`: entry (s, t) is the minor det X[s, t].
* `cauchy_binet`: det (AB)[s, t] = Σ_u det A[s, u] · det B[u, t].

Mathlib had none of the three. [cauchy_binet_control.py](cauchy_binet_control.py)
checks 2725 instances against minors computed by permutation expansion.
Still missing for a general-n Phase 26: the Laplace identity, that the
wedge pairing scales by det, and the Hodge star identity that follows
from it.

## 32 · Corrections after external review

An external review of a5ee852 raised four findings. Each was reproduced
here before any change was made ([PREREG-32](PREREG-32.md)).

| Finding | Verdict | Action |
|---|---|---|
| The arithmetic bridge is conditional (`LocalData`, `SameTail`, Weil characters beyond the identity) | Agreed | No claim changed; already stated under "Not claimed" |
| `idealLabel` not multiplicative on mixed ideals | Confirmed | `idealLabel_mul` proves it on ideals coprime to M; §23 corrected |
| "Fixes every self-dual vector" overclaims over rings | Confirmed over ℤ/4 | `fixesSelfDual_iff` proves the reading when 2 is a unit; §26 and docstrings corrected |
| "Recover the GL conjugacy class" overclaims | Confirmed as wording | §25 corrected. The Lean proof followed in Phase 50 (`nilpotent_classification`) |

[review_control.py](review_control.py) keeps both counterexamples as
regressions. `not_SO_conjugate` and every earlier theorem are unchanged.
None used the overclaimed readings.

## 33 · Laplace and the star in every size

[Pre-registered](PREREG-33.md). [Phase33](Phase33.lean) builds on the
Phase 31 compounds. Every statement below is over any commutative ring
and for every n:

* `laplace`: (C_n X)ᵀ H C_k X = det X · H. Here H is the wedge pairing
  ⋀ⁿ × ⋀ᵏ → ⋀ⁿ⁺ᵏ in subset bases. It comes from Mathlib's
  `ιMulti_family_mul_of_disjoint`, and the top power is acted on by det.
* `star_commute`: for any G with G G = 1 and S = C_n(G) H on ⋀ⁿ R²ⁿ,
  every X with Xᵀ G X = G satisfies C_n(X) S = det X · S C_n(X).
  `star_split` specializes it to the split form.
* `rank_invariant`: the rank r₊ of (C_n(1+N) − 1)(1 + S) is unchanged
  by conjugating N with any X of determinant 1 preserving G.

So the star identity that Phase 30 sampled 200 times at SO(8) is now a
theorem in every dimension. The r₊ used to separate [4,4] and [2,2,2,2]
is a proved SO-invariant for the very block forms the census used.
[laplace_control.py](laplace_control.py) checks B B = 1 for all 18 of
them. **What remains measured** is that r₊ takes different values on the
two SO-orbits at 2n = 8: 25 against 29, and 14 against 20. A proof of
separation in general would need to compute r₊ on both orbits for every
very even partition.

## 34 · The star is an involution

[Phase34](Phase34.lean) proves the stretch prediction P38: `star_sq`
gives S² = 1 for the split form of dimension 2n, for every n. Laplace at
X = G gives C(G) H C(G) = det G · H. Each n-subset pairs only with its
complement, so H Hᵀ = 1. Anticommutation in the exterior algebra gives
Hᵀ = (−1)^(n·n) H. Swapping the two blocks of the top wedge gives
det G = (−1)^(n·n). The signs cancel. So ⋀ⁿ R²ⁿ splits into the ±1
eigenspaces of S wherever 2 is a unit, in every dimension. That is the
setting in which Phase 32's reading of the test applies.

## 35 · The [2,…,2] obstruction in every SO(4m)

[Pre-registered](PREREG-35.md). Phase 26 proved the obstruction for SO(4)
only. [Phase35](Phase35.lean) proves it for every SO(4m), over any
commutative ring with 2 ≠ 0. The invariant is new to this programme and
classical in substance: it distinguishes the two families of Lagrangian
subspaces.

* **The invariant** (`eigen_conj`). If S C_n(N) = c C_n(N), then
  conjugating N by an orthogonal X gives eigenvalue det X · c.
* **The witness** (`compound_N₁`, `star_N₁`). Let N₁ = [[0, a], [0, 0]]
  for a skew n×n block a. Its image is the Lagrangian span{e₀, …, e₍ₙ₋₁₎}.
  C_n(N₁) has a single nonzero entry det a, and S C_n(N₁) = ε C_n(N₁)
  with ε = (−1)^(n·n).
* **The theorem** (`not_SO_conjugate_general`, `very_even_obstruction`).
  With P the reflection swapping e_(i₀) and e_(n+i₀), the nilpotents N₁
  and P N₁ P lie in so(G) and have the same layers (Phase 28). If
  2 det a ≠ 0, no X with Xᵀ G X = G and det X = 1 conjugates one to
  the other. For a = J, the standard skew block of size 2m, det J is a
  unit, so the condition is exactly 2 ≠ 0.

The very even class [2,…,2] is therefore proved to split in every SO(4m).
[lagrangian_control.py](lagrangian_control.py) confirms the signs on
random conjugates at 2n = 4 and 8. Other very even classes, where
C_n(N) is no longer rank one, are treated in §36 or remain measured. That N₁ has rank n is also measured rather than stated in Lean.

## 36 · The [4,…,4] obstruction in every SO(8k)

[Pre-registered](PREREG-36.md). Polynomials in N conjugate with N: if
X N X⁻¹ = P N P, then X N² X⁻¹ = P N² P. So when N² has the Phase 35
form N₁(a), the Lagrangian sign of N² separates N from its reflection
(`not_SO_conjugate_of_sq`).

[Phase36](Phase36.lean) builds N = [[A, B], [0, −Aᵀ]]. `lie_Nb` puts it in
so(G) when B is skew. `sq_Nb` gives N² = N₁(AB − BAᵀ) when A² = 0.
The choice A = [[0, I], [0, 0]], B = [[0, 0], [0, J]] gives
AB − BAᵀ = [[0, J], [−J, 0]], whose determinant is a unit (`aq_det`).
`very_even_four_obstruction` then splits this class in SO(8k) for every k,
over any commutative ring with 2 ≠ 0. [square_control.py](square_control.py)
measures the Jordan type [4,4] at SO(8) and [4,4,4,4] at SO(16). The
Jordan type is not stated in Lean.

So both very even classes of SO(8), [4,4] and [2,2,2,2], now have proved
SO-splittings, for the representatives built here. The rank values
25/29 and 14/20 of §30 are no longer needed for the conclusion, though
they remain measured facts about the census representatives. Mixed
classes such as [4,4,2,2] in SO(12) are not covered.

## 37 · The Jordan types of the witnesses

[Pre-registered](PREREG-37.md). §35 and §36 measured the Jordan types of
their witnesses. [Phase37](Phase37.lean) proves them over any field, as
kernel profiles in the sense of Phase 08: dim ker Nᵐ = `profile sizes m`.

* `rank_N₁`: rank N₁(b) = rank b.
* `profile_N₁`: for det a ≠ 0, N₁(a) has profile [2,…,2].
* `profile_four`: the Phase 36 witness in dimension 8k has profile
  [4,…,4]. The ranks of N² and N³ are 4k and 2k, and N⁴ = 0. The value
  dim ker N = 2k is then forced by the Phase 08 increments with
  `layer_succ_le`, without computing rank N.

So over a field with 2 ≠ 0, Phases 35–37 together prove the following:
each of the classes [2,…,2] in SO(4m) and [4,…,4] in SO(8k) contains two
nilpotents with the same layers that are not SO-conjugate.

## 38 · A canonical Lagrangian for every very even class (measured)

[Pre-registered](PREREG-38.md). No polynomial in N has a Lagrangian image
when the part sizes differ: each chain loses the same number of
dimensions, not half of itself. The candidate replacement is
L(N) = Σᵢ (im Nⁱ ∩ ker Nⁱ), built from N by lattice operations alone, so
conjugation carries L(N) to L(X N X⁻¹).
[lagrangian_census.py](lagrangian_census.py) works over 𝔽₁₁₃:

* for all 11 very even classes of SO(8), SO(12) and SO(16), including
  [4,4,2,2] and [6,6,2,2], L(N) is Lagrangian;
* for 40 random orthogonal Y per class, the family of L(YNY⁻¹), read by
  intersection parity, tracks det Y exactly;
* for every orthogonal class with an odd part, or with an even part of
  odd multiplicity, in dimensions 8 and 12, dim L(N) < n (negative
  control).

This is the classical splitting of very even classes, measured for this
programme's construction. **Not proved in Lean:** the Lagrangian property
needs Jordan chains, and the parity criterion for the two families is also
missing from Mathlib.

## 39 · The formal half of the canonical Lagrangian

[Pre-registered](PREREG-39.md). [Phase39](Phase39.lean) proves two of the
three ingredients of §38 over any commutative ring, with no Jordan chains:

* `canon_conj`: L(e N e⁻¹) = e(L(N)) for every linear equivalence e, so
  an orthogonal X conjugating N to N′ carries L(N) onto L(N′);
* `canon_isotropic`: if B(Nx, y) = −B(x, Ny), then L(N) is isotropic for
  B. For u ∈ im Nⁱ ∩ ker Nⁱ and w ∈ im Nʲ ∩ ker Nʲ, move the larger power
  across.

Still measured: dim L(N) = n for very even N, which makes L(N)
Lagrangian, and the intersection-parity criterion for the two families.

## 40 · At most half

[Pre-registered](PREREG-40.md). [Phase40](Phase40.lean), `canon_half`:
over a field, with B nondegenerate and N skew, 2 · dim L(N) ≤ dim V. The
isotropy of §39 gives L ≤ L^⊥, and the orthogonal-complement dimension
formula does the rest. The measured Lagrangian property of §38 thus
reduces to the single lower bound dim L(N) ≥ n for very even N.

## 41 · Lagrangian for uniform classes

[Pre-registered](PREREG-41.md). [Phase41](Phase41.lean):

* `piece_dim`: dim(im Nⁱ ∩ ker Nⁱ) = rank Nⁱ − rank N²ⁱ, by rank–nullity;
* `canon_lagrangian_uniform`: if B is nondegenerate, N is skew,
  N^(2s) = 0 and 2 rank Nˢ = dim V, then L(N) is Lagrangian.

This covers every class [2s,…,2s] with no Jordan chains. For mixed very
even classes the pieces overlap and no single i suffices, so §38 remains
measured there.

## 42 · Direct sums

[Pre-registered](PREREG-42.md). [Phase42](Phase42.lean), `canon_prod`:
L(N₁ ⊕ N₂) = L(N₁) × L(N₂) over any commutative ring, so dimensions add
(`finrank_canon_prod`). With §41, L is Lagrangian for every orthogonal
sum of uniform classes, including mixed witnesses such as
[4,4,2,2] = [4,4] ⊕ [2,2]. That every very even nilpotent is conjugate to
such a sum is Jordan theory, not proved here. The family criterion is
also still open.

## 43 · The Lagrangian obstruction without the family criterion

[Pre-registered](PREREG-43.md). [Phase43](Phase43.lean):

* `no_SO_low`, over any commutative ring with 2 ≠ 0: no X with
  Xᵀ G X = G and det X = 1 carries the coordinate Lagrangian "low" into
  P·low. C_n(X·N₁(1)) would be a star eigenvector for both +ε and −ε.
* `not_SO_of_canon`, over a field with 2 ≠ 0: if L(N) = low, then N is not
  SO-conjugate to PNP. The bridge is `canon_conj` from §39.

So any very even class with a representative satisfying L(N) = low splits
under SO, and the family criterion is never used. The remaining step for
mixed classes is to place the §42 direct sums in split coordinates and
check L(N) = low there.

## 44 · A mixed very even class splits: [4^(2k), 2^(2j)]

[Pre-registered](PREREG-44.md). [Phase44](Phase44.lean) builds
N = [[A, B], [0, −Aᵀ]] with A = diag(Aq, 0) and B = diag(Bq, J) in split
coordinates, and proves, over any field with 2 ≠ 0:

* `lie_Nm`: N ∈ so(split);
* `canon_Nm`: L(N) = low. The first block of low lies in im N² ∩ ker N²,
  the J-block in im N ∩ ker N, and equality follows by dimension (§40);
* `mixed_obstruction`: N and PNP are not SO-conjugate (§43).

[mixed_control.py](mixed_control.py) measures Jordan types [4,4,2,2],
[4,4,2,2,2,2] and [4,4,4,4,2,2] for these witnesses. So the mixed classes
of SO(12) and SO(16) with two part sizes have proved SO-splittings for
these representatives. The Jordan type of the witness is measured, not
proved. Classes with three part sizes, and the general class, remain open.

## 45 · Gluing witnesses

[Pre-registered](PREREG-45.md). [Phase45](Phase45.lean) defines the
split-coordinate direct sum `glue N₁ N₂`, using a reindexing τ that sends
low to low, and proves:

* `canon_glue`: L(N₁) = low₁ and L(N₂) = low₂ imply L(glue) = low;
* `glue_split` and `lie_glue`: glue preserves the split form and so(split);
* `glue_obstruction`: every glue of such witnesses splits under SO.

Phase 44 already covers every very even class with parts in {2, 4}, so no
new class follows yet. Gluing is the assembly step for when uniform
witnesses [2s, 2s] with s ≥ 3 exist.

## 46 · Uniform witnesses [2s, 2s] for every s

[Pre-registered](PREREG-46.md). [Phase46](Phase46.lean) takes the standard
pair of 2s-chains and orders the coordinates so that low = im Nˢ. That is,
N = [[A, B], [0, −Aᵀ]] with A = diag(S, −Sᵀ), S the shift, and
B = [[0, X], [−Xᵀ, 0]] with X = E₀,ₛ₋₁. Over any field:

* `pow_Nu` and `T_apply`: a closed form for every power. Nˢ = N₁(Q) with
  Q = [[0, 1], [(−1)ˢ, 0]]; the lower block comes from `lie_pow` by
  symmetry;
* `canon_Nu`: L(N) = low;
* `uniform_obstruction`: N and PNP are not SO-conjugate, for every s,
  when 2 ≠ 0.

Every very even partition is a union of pairs [2s, 2s], so iterating
`glue` (§45) over these witnesses gives each very even class an explicit
representative with a proved SO-splitting, one glue at a time.
[uniform_control.py](uniform_control.py) measures the Jordan types,
including a glued [6,6,2,2]. **Still not proved:** the Jordan type of
the witnesses, and that every nilpotent of the class is conjugate to
such a representative. The first is proved in §47, the
second in §51 over algebraically closed fields with 2 ≠ 0.

## 47 · The Jordan types, proved

[Pre-registered](PREREG-47.md). [Phase47](Phase47.lean):

* `profile_Nu`: the §46 witness has kernel profile [2s, 2s]. The Phase 08
  increments are antitone. The first s sum to dim ker Nˢ = 2s and the
  next s to 2s more, so every one equals 2 (`all_two`). No Jordan chains.
* `profile_glue`: kernel profiles add under glue.

So for every very even partition λ, the glued witness has proved Jordan
type λ (as a kernel profile), proved L(N) = low, and a proved SO-splitting.
Each glue step is a separate theorem application. The remaining
classical gap is that every nilpotent of type λ is O-conjugate to this
witness. §51 proves it over algebraically closed fields with 2 ≠ 0.

## 48 · Jordan bases, the easy direction

[Pre-registered](PREREG-48.md). This is the first cycle toward nilpotent
Jordan normal form, which Mathlib lacks. [Phase48](Phase48.lean) defines
a Jordan basis: a basis indexed by Σ i, Fin (len i), with N stepping along
each chain. It proves that operators with Jordan bases of the same shape
are conjugate (`conj_of_jordan`) and gives the action of powers
(`pow_jordan`). **Left to §49 and §50:** existence of a Jordan basis for every nilpotent
(P78), and that the kernel profile determines the shape (P79).

## 49 · Every nilpotent has a Jordan basis

[Pre-registered](PREREG-49.md). [Phase49](Phase49.lean): `exists_jordan`.
For N nilpotent on a finite-dimensional space over any field, there is a
basis of chains vᵢ, Nvᵢ, …, N^(ℓᵢ)vᵢ with N^(ℓᵢ+1)vᵢ = 0. The proof
(`chains_step`) lifts the chains of N(W) by one preimage each and
completes with a complement of the chain tails inside W ∩ ker N.
[jordan_control.py](jordan_control.py) runs the same construction on 60
random conjugated Jordan matrices over 𝔽₁₃₇ (a construction check, not an
independent witness). **Left to §50:** that the kernel profile determines the
chain lengths (P79), which with §48 gives conjugacy from equal profiles.

## 50 · Kernel profiles classify nilpotents

[Pre-registered](PREREG-50.md). [Phase50](Phase50.lean) proves
`nilpotent_classification`. For nilpotent N, N′ on a finite-dimensional
space over any field, N′ = e N e⁻¹ for some e ∈ GL(V) if and only if
dim ker Nᵐ = dim ker N′ᵐ for every m. This closes Finding 4 of the
review: a probe that recovers the kernel profile recovers the nilpotent
GL-conjugacy class. The steps:

* `rank_pow_jordan`: rank Nᵐ = Σᵢ (len i − m), truncated;
* `shape_unique`: those sums determine the chain lengths up to
  relabelling;
* `exists_jordan` (§49) and `conj_of_jordan` (§48) finish.

[orbit_control.py](orbit_control.py) uses neither Jordan bases nor the
proof. It enumerates all nilpotents for (n, q) = (3, 2), (3, 3), (4, 2)
and closes them into GL-orbits: 3, 3 and 5 orbits, equal to the profile
classes.

**What this does not give.** The very even statement concerns O(V), and
e here need not preserve the form. That every nilpotent of so(V) with
very even type is O-conjugate to the §46 witness is proved in §51, over
algebraically closed fields with 2 ≠ 0.

## 51 · Every very even nilpotent splits

[Pre-registered](PREREG-51.md). [Phase51](Phase51.lean) closes the gap
left by §46–50, over an algebraically closed field with 2 ≠ 0:

* `isometry_of_conj`: for an invertible symmetric G, two G-skew matrices
  that are GL-conjugate are conjugate by an isometry of G. If gN = N′g,
  then a = G⁻¹gᵀGg commutes with N and is self-adjoint. It has a square
  root h that is a polynomial in a (`sqrt_poly`: interpolation, then
  Newton), and gh⁻¹ is the isometry. No form-adapted chains are needed;
* `isometry_classification`: with §50, G-skew nilpotents are O-conjugate
  iff their kernel profiles agree;
* `exists_witness`: one statement over all very even partitions, by
  induction on the list of pairs, replacing the glue-by-glue reading of
  §46–47. It holds over any field;
* `very_even_splits`: every nilpotent N of 𝔰𝔬(2n) with very even Jordan
  type fails to be SO-conjugate to its reflection PNP.

[so4_control.py](so4_control.py) enumerates all of 𝔰𝔬(4) over 𝔽₃. Type
[2,2] is one O-orbit and two SO-orbits. Type [3,1] is one GL-class but two
O-orbits, so `isometry_of_conj` does fail without algebraic closure.

**Left to §52:** the converse, that types which are not very even do not
split, and the splitting over general fields.

## 52 · A nilpotent splits iff all its parts are even

[Pre-registered](PREREG-52.md). [Phase52](Phase52.lean) proves
`splits_iff`. Over any field with 2 ≠ 0, let N ∈ 𝔰𝔬(2n) have a Jordan
basis with chain lengths len (every nilpotent has one, §49). Then N is not
SO-conjugate to its reflection PNP if and only if every len i is even.
This contains §35, §36, §44–46 and `very_even_splits` of §51 as cases, and
needs no algebraic closure. The two directions:

* **All parts even.** L(N) = Σᵢ(im Nⁱ ∩ ker Nⁱ) has dimension n
  (`canon_large`, with §40), and anything commuting with N preserves it.
  An isometry preserving a Lagrangian has determinant 1
  (`det_of_lagrangian`), so no isometry of determinant −1 commutes with N.
* **An odd part d.** Some x has Nᵈx = 0 and B(x, Nᵈ⁻¹x) ≠ 0
  (`exists_anisotropic`). With X = (x, Nx, …, Nᵈ⁻¹x) and g = XᵀGX, the
  matrix Y = 1 − 2Xg⁻¹XᵀG is an isometry commuting with N, and
  det Y = (−1)ᵈ = −1 (`exists_det_neg`).

[centralizer_control.py](centralizer_control.py) enumerates 𝔰𝔬(4) and O(4)
over 𝔽₅ and searches each centralizer directly. Determinant −1 is missing
exactly for [2,2].

**Scope.** The form is the split one, and the statement is about N and its
reflection. The classical fact that even parts occur with even
multiplicity in 𝔰𝔬(V), which is why such types are called very even, is
neither used nor proved.

## 53 · Ray characters extended by zero

[Pre-registered](PREREG-53.md). §32 answered the review's second finding
by restricting multiplicativity to ideals coprime to M.
[Phase53](Phase53.lean) builds the object that needs no restriction.

* `rayChar χ`: for a character χ of the ray label group, the value is
  χ(label I) when I is coprime to (M), and 0 otherwise. It is a monoid
  homomorphism Ideal ℤ[i] →* ℂ, so it is multiplicative on all ideals.
  `rayChar_zero` gives value 0 at the zero ideal when M is not a unit.
* `isUnit_generator_iff`: the coprimality condition does not mention a
  generator.
* `rayChar_factor`, `rayChar_count`: Phase 24's recovery at 2+i, with its
  hypotheses on twists by these characters. The two families agree on
  ideals of norm 5ᵏ, the only coefficients the proof reads.

[hecke_control.py](hecke_control.py) checks M = 3, 7 and 11 exactly. The
extended characters are multiplicative on all pairs of ideals tested, and
so are their coefficient sums a_n in n. The earlier convention fails both
for every nontrivial χ.

**Scope.** This corrects the object in the hypothesis. The comparison
itself, SameTail for each twisted series, is still an input that nothing
here derives. No idele-class character or Hecke L-function result is
proved.

## 54 · The symplectic case

[Pre-registered](PREREG-54.md). [Phase54](Phase54.lean): the square-root
argument of §51 uses only Gᵀ = εG with ε² = 1 (`isometry_of_conj_eps`).
Taking ε = −1 gives `symplectic_classification`: over an algebraically
closed field with 2 ≠ 0, nilpotents of 𝔰𝔭(G) are Sp-conjugate iff their
kernel profiles agree.

[sp4_control.py](sp4_control.py) enumerates 𝔰𝔭(4) over 𝔽₃: 6561
nilpotents in four profile classes, which split into 1, 2, 2 and 2 orbits.
So closure is needed here too. The two [2,2] classes fuse over 𝔽₉.

## 55 · The splitting theorem without our definitions

[Pre-registered](PREREG-55.md). `splits_iff` is stated with `split`, `Pm`
and `IsJordan`. [Phase55](Phase55.lean) removes all three.

* `centralizer_det_one_iff`: let 2 ≠ 0, G symmetric and invertible, and N
  nilpotent with NᵀG + GN = 0. Every X with XᵀGX = G and XN = NX has
  det X = 1 if and only if
  2·dim ker N^(2c+1) = dim ker N^(2c) + dim ker N^(2c+2) for every c. The
  identity says N has no Jordan block of odd size. The form need not be
  split and n need not be even.
* `split_eq_JD`: the split form of this programme is Mathlib's
  `LieAlgebra.Orthogonal.JD`, reindexed.

[forms_control.py](forms_control.py) tests every nilpotent over 𝔽₃ against
all of O(G) for G = I₃, I₄ and diag(1,1,1,−1), the last not split. The two
sides agree on all 171.

## 56 · Testing the arithmetic hypotheses

[Pre-registered](PREREG-56.md). `rayChar_count` assumes local data and
twisted comparisons. [Phase56](Phase56.lean) asks whether those
assumptions are consistent and whether the twists are needed.

* `hypotheses_satisfiable`: for every list s of chain lengths and every
  M ≠ 0 there is local data at 2+i with profile s whose twisted series, for
  every depth and ray character, satisfy SameTail with themselves. The
  content is that the data exists and the series converge somewhere.
* `untwisted_insufficient`: for *any* two lists s and t there are local
  data with profiles s and t whose untwisted series agree at every depth.
  The second is the first with 2+i and 2−i exchanged. So no theorem can
  recover the chain counts from the untwisted comparison of such data.

[swap_control.py](swap_control.py) lists the ideals of norm 5ᵏ directly.
On 200 random pairs the untwisted sums always agree, and in all 170 cases
with different profiles of size at most 2 a character mod 11 separates them.

**Scope.** The weights are built by hand and are not automorphic. This
shows the hypotheses are consistent, not that interesting data satisfy
them. It says nothing about the global statement in `Challenge.lean`,
whose hypotheses carry more structure.

## 57 · Multiplicities of Jordan blocks

[Pre-registered](PREREG-57.md). Here 2 ≠ 0, G is invertible and N is a
nilpotent with NᵀG + GN = 0. [Phase57](Phase57.lean):

* `even_rank_of_skew`: a skew-symmetric matrix has even rank. The pinned
  Mathlib appears not to have this.
* `orthogonal_multiplicity`: if G is symmetric, N has an even number of
  Jordan blocks of each even size.
* `symplectic_multiplicity`: if G is alternating, the same for each odd
  size.

The proof is short. G Nᵐ is skew for odd m (symmetric G) or even m
(alternating G), so rank Nᵐ is even there, and the number of blocks of
size d is rank Nᵈ⁻¹ − 2 rank Nᵈ + rank Nᵈ⁺¹.

[types_control.py](types_control.py) lists every nilpotent of so(3), two
forms of so(4), so(5) and sp(4) over 𝔽₃. No forbidden type occurs, and
every allowed type does, except [2,2] for the non-split form.

**Scope.** The converse, that every allowed partition occurs for a
suitable form, is proved in §58.

## 58 · Every allowed partition occurs

[Pre-registered](PREREG-58.md). [Phase58](Phase58.lean) proves the
converse of §57. Let 2 ≠ 0 and let len be a list of block sizes with sum n.

* `orthogonal_type_iff`: some invertible symmetric n × n matrix G has a
  nilpotent N with NᵀG + GN = 0 and blocks len, if and only if each
  nonzero even size occurs an even number of times.
* `symplectic_type_iff`: the same for alternating G and odd sizes.

The construction (`exists_form`) holds over every field. Blocks are paired
by an involution τ preserving size, with signs s, and
G(e_{i,a}, e_{τi,b}) = s_i(−1)^a when a + b + 1 is the block size. Then
G Gᵀ = 1. Blocks of a restricted size are paired in twos, which is where
the parity is used.

[construct_control.py](construct_control.py) checks these formulas for all
74 allowed cases with n ≤ 9. It follows the proof, so it is not
independent evidence. §57's enumeration is, for n ≤ 5.

**Scope.** G is chosen to fit len. Over a field that is not algebraically
closed a given G may miss some allowed types: the non-split so(4) over 𝔽₃
has no [2,2]. Transferring the result to every G over an algebraically
closed field needs that all such forms are equivalent, which is §59.

## 59 · Jordan types for a fixed form

[Pre-registered](PREREG-59.md). Here K is algebraically closed and 2 ≠ 0.
[Phase59](Phase59.lean):

* `forms_congruent`: invertible G and G′ with Gᵀ = εG, G′ᵀ = εG′ and
  ε² = 1 are congruent, XᵀGX = G′. One argument covers symmetric and
  alternating forms: A = G⁻¹G′ satisfies AᵀG = GA, and a polynomial square
  root a of A gives aᵀGa = Ga² = G′.
* `orthogonal_types`, `symplectic_types`: for *every* invertible symmetric
  (alternating) G, the types that occur are those of §58.

With §51 and §54 this describes the nilpotent orbits of O(G) and Sp(G)
over such a field: they correspond to the partitions of n in which even
sizes (odd sizes for Sp) have even multiplicity. §52 and §55 say which
O-orbits split under SO. §60 states the correspondence in Lean.

[congruence_control.py](congruence_control.py) checks the formula over
𝔽₁₀₁ on 540 random pairs, and that diag(1,1) and diag(1,−1) are not
congruent over 𝔽₃.

## 60 · The orbit theorem in one statement

[Pre-registered](PREREG-60.md). [Phase60](Phase60.lean) collects §51 to §59
using Mathlib's `Nat.Partition` and none of this programme's definitions.
N has type p when dim ker Nᵐ = Σ min(m, q) over the parts q of p, for all m.

* `orthogonal_orbits`: K algebraically closed, 2 ≠ 0, G invertible and
  symmetric. Every nilpotent N with NᵀG + GN = 0 has exactly one type, and
  its even parts have even multiplicity. Every such partition is the type
  of some N. Two such N are O(G)-conjugate iff their types are equal.
* `symplectic_orbits`: the same for alternating G, with odd parts.
* `det_one_iff_even_parts`: over any field with 2 ≠ 0 and for symmetric G,
  every isometry commuting with N has determinant 1 iff all parts of its
  type are even. This is when the O-orbit splits under SO.

The last sentence, that the determinant condition is the splitting, is
proved in §61.

[partition_control.py](partition_control.py) checks that all 272
partitions of n ≤ 12 are told apart by these kernel dimensions.

## 61 · Orbit splitting for every form

[Pre-registered](PREREG-61.md). [Phase61](Phase61.lean),
`orbit_splits_iff`: let 2 ≠ 0, n ≥ 1, G invertible and symmetric, and N a
nilpotent of type p with NᵀG + GN = 0. Some O(G)-conjugate of N is not
SO(G)-conjugate to N iff all parts of p are even. The field need not be
closed and the form need not be split, so this generalizes `splits_iff`.

[split_control.py](split_control.py) computes every O- and SO-orbit for
three forms over 𝔽₃. Only the orbit of type [2,2] for I₄ splits, into 8 + 8.

## 62 · Alternating matrices

[Pre-registered](PREREG-62.md). Call A alternating when Aᵀ = −A and its
diagonal is zero. [Phase62](Phase62.lean) imports only Mathlib:

* `det_eq_zero_of_odd`: over any commutative ring, an alternating matrix
  of odd size has determinant 0. The terms of σ and σ⁻¹ cancel, and a
  self-inverse σ has a fixed point, where the diagonal is zero.
* `even_rank`: over any field, characteristic 2 included, an alternating
  matrix has even rank. This extends `even_rank_of_skew` of §57.

A text search of the pinned Mathlib did not find either. The file is
written so that it could be offered upstream; that has not been done.

[alternating_control.py](alternating_control.py) lists 1859 alternating
matrices over 𝔽₂ and 𝔽₃, all of even rank. Over 𝔽₂ the matrix [1] is skew
with rank 1, so the diagonal condition is needed.

## 63 · The ray depth bound is sharp infinitely often

[Pre-registered](PREREG-63.md). §21 and §24 prove that for M prime to 5
with 4·5^B < M², the ray labels mod M separate (2+i)^k from every other
ideal of norm 5^k when k ≤ B. [Phase63](Phase63.lean) shows this cannot be
improved in general.

Write (2+i)^j = a + bi, and let M be 2a or 2b, whichever is larger in
absolute value.

* `bound_sharp`: M is prime to 5, the bound allows depth j − 1 but not j,
  and the labels of (2+i)^j and (2−i)^j mod M are equal. The reason is
  that (2+i)^j + (2−i)^j = 2a and (2+i)^j − (2−i)^j = 2bi, so M divides
  one of them, and a² + b² = 5^j makes M² > 4·5^(j−1).
* `depth_exact`: with Phase 24, the collision depth of this M is exactly j.
* `sharp_unbounded`: such moduli exist of every size.

The first ones are 4, 8, 22, 48, 82, 234, 556, 1054, 2398, 6232, 12938,
23506 (j = 1 … 12).

[sharp_control.py](sharp_control.py) recomputes r(M) for these twelve
moduli and finds r = j each time. Among the 1599 moduli up to 2000 prime to
5, 25 are tight (1.6%), eight of them from this family. §64 explains the
other seventeen.

**What this means.** The proved bound is logarithmic in M, while typical
collision depths measured here are far larger. No better bound can hold
for all M, since this family attains it. A better bound for typical M would
need different input, such as the order of (2−i)/(2+i) modulo M.

## 64 · Exactly which moduli attain the ray depth bound

[Pre-registered](PREREG-64.md). [Phase64](Phase64.lean) replaces the family
of §63 by a complete criterion. Write (2+i)^j = a + bi, and let M be prime
to 5.

* `collide_iff`: (2+i)^j and (2−i)^j have the same ray label mod M if and
  only if M divides one of 2a, 2b, a + b, a − b. These four numbers are
  the contents of u(2+i)^j − (2−i)^j for the four units u = −1, 1, i, −i.
* `tight_iff`: if 4·5^B < M², then some ideal of norm 5^(B+1) other than
  (2+i)^(B+1) shares its label exactly when M divides one of the four
  numbers at j = B + 1. Only (2−i)^(B+1) can do it: a mixed monomial would
  give a collision at a depth the bound already excludes.

So the moduli attaining the bound are exactly the divisors of 2a, 2b,
a + b or a − b, at the depth that the size of M selects. For example,
(2+i)^4 = −7 + 24i gives 48 = 2b and 24 | 2b, as well as 31 = |a − b|.
(17 = a + b is too small for depth 4.)

[tight_control.py](tight_control.py) does not use the criterion. It
compares labels of every ideal of norm 5^(B+1) by brute force for all 3998
moduli from 3 to 5000 prime to 5, and matches the criterion on every one.
It finds 29 tight moduli. The criterion had been checked informally before
pre-registration, which the pre-registration records.

## 65 · An upper bound on the ray depth at primes

[Pre-registered](PREREG-65.md). Phases 21–64 bound the collision depth
r(M) from below by about log₅ M. [Phase65](Phase65.lean) bounds it from
above at primes p ≡ 3 mod 4.

* `prime_collision`: the ray labels of (2+i)^m and (2−i)^m mod p agree at
  m = (p+1)/4. So r(p) ≤ (p+1)/4.
* `prime_divides`: equivalently, by §64, p divides 2a, 2b, a+b or a−b,
  where (2+i)^((p+1)/4) = a + bi.

The proof uses only Frobenius. ℤ[i]/p is a domain of characteristic p
(Mathlib: p stays prime in ℤ[i]), and there (2+i)^p = 2−i. So
t = (2+i)^((p−1)(p+1)/4) has t⁴ = (2+i)^(p²−1) = 1, and in a domain
containing i the only fourth roots of 1 are ±1, ±i. This is a
rank-of-apparition statement of classical Lucas-sequence type; I expect it
is known and claim no novelty.

[prime_control.py](prime_control.py) computes r(p) by direct iteration, not
through the §64 criterion, for every prime below 20000 other than 2 and 5:

| primes | claim | result |
|---|---|---|
| 1136 with p ≡ 3 mod 4 | r(p) divides (p+1)/4 (proved: r(p) ≤ (p+1)/4) | all |
| 1124 with p ≡ 1 mod 4 | r(p) divides (p−1)/4 (measured here; proved in §67) | all |

r(p) equals the bound for 1304 of the 2260 primes. So for primes the depth
is usually linear in p, far above the logarithmic guarantee. The proof does
not cover p ≡ 1 mod 4; §67 does. §66 upgrades the inequality to
divisibility.

## 66 · The collision depth is a group order

[Pre-registered](PREREG-66.md). Let ρ = label(2+i) / label(2−i) in the
ray group mod M, with M prime to 5. [Phase66](Phase66.lean):

* `collide_order`: the labels of (2+i)^j and (2−i)^j agree iff
  orderOf ρ divides j. So the collision depths are exactly the multiples
  of r(M) = orderOf ρ.
* `order_pos`: r(M) > 0 for M ≠ 0, since the ray group is finite.
* `order_gt`: if 4·5^B < M², then B < r(M). This is §21's bound restated.
* `order_dvd_prime`: r(p) divides (p+1)/4 for primes p ≡ 3 mod 4, which
  is the divisibility §65's data showed.

Combined with §64: r(M) is the least j ≥ 1 at which M divides 2a, 2b,
a+b or a−b, and every later collision depth is a multiple of it.
[order_control.py](order_control.py) confirms, for the 479 moduli up to 600
prime to 5, that the collision depths up to 3·r(M) are exactly r(M),
2r(M), 3r(M).

## 67 · The prime upper bound for p ≡ 1 mod 4

[Pre-registered](PREREG-67.md). [Phase67](Phase67.lean) proves the case
§65 left measured only.

* `prime_collision_one`: for a prime p ≡ 1 mod 4 with p ≠ 5, the labels of
  (2+i)^m and (2−i)^m mod p agree at m = (p−1)/4.
* `order_dvd_prime_one`: with §66, r(p) divides (p−1)/4.

So for every prime p other than 2 and 5, r(p) divides (p − χ(p))/4, where
χ(p) = ±1 according as p ≡ ±1 mod 4.

The proof avoids ℤ[i]/p ≅ F_p × F_p.
1. Write p = a² + b² (Mathlib) and π = a + bi, which is prime because its
   norm is (`prime_of_norm_prime`).
2. In ℤ[i]/π, a domain of characteristic p, Frobenius fixes every element
   because i^p = i (`frob_fix`). So x^(p−1) = 1 for x ≠ 0.
3. This makes (2−i)^m ≡ u(2+i)^m mod π for a unit u (`cong_mod_pi`).
4. Conjugating and using u ū = 1 gives the same congruence mod π̄.
5. π and π̄ are not associate, because p is neither 2a² nor a square. So
   p = ππ̄ divides the difference.

§65's control already covers this statement (1124 primes below 20000), so
no new control was added.

## 68 · The depth across coprime moduli

[Pre-registered](PREREG-68.md). For M and N coprime to each other and to
5, let L = lcm(r(M), r(N)). [Phase68](Phase68.lean):

* `order_mul`: L | r(MN) | 4L.

The lower bound holds because a collision mod MN is also one mod M and mod
N. For the upper bound, the collisions at depth L mod M and mod N may use
different units of ℤ[i]. Every unit has fourth power 1 (`unit_pow_four`),
so (2+i)^(4L) ≡ (2−i)^(4L) exactly, both mod M and mod N
(`collides_four`). Coprimality then gives the same mod MN
(`collides_mul`).

So r is determined by its values at prime powers, up to a factor dividing
4. The factor really varies. [lcm_control.py](lcm_control.py) computes r by
direct iteration for the 3661 coprime pairs with MN < 3000. It finds
L | r(MN) | 4L every time, with r(MN)/L = 1 for 1819 pairs, 2 for 876 and 4
for 966 (*measured*). The pattern had been seen on pairs with MN < 400
before pre-registration.

## 69 · Prime powers, and the exceptional prime 463

[Pre-registered](PREREG-69.md). [Phase69](Phase69.lean):

* `order_prime_pow`: for a prime p ≠ 5 and k ≥ 0,
  r(p) | r(p^(k+1)) | p^k·r(p). A collision mod p at depth j lifts to one
  mod p^(k+1) at depth j·p^k, by Mathlib's `dvd_sub_pow_of_dvd_sub`.
* `exceptional_463`: r(463) = r(463²) = 116. This is certified by kernel
  computation (`decide +kernel`, no `native_decide`): 463² divides a − b,
  where (2+i)^116 = a + bi, while the criterion fails mod 463 at depths
  58 and 4.

So the upper divisibility is not always equality. *Measured:*
[power_control.py](power_control.py) tests every odd prime p ≤ 10⁶ other
than 5 (78496 primes). Only 463 has r(p²) = r(p); every other has
r(p²) = p·r(p). For p < 2000 the script recomputes both depths by plain
iteration. An earlier search found no other exception up to 3·10⁶.

*Exploratory extension, after pre-registration:*
[wss_search.c](wss_search.c) tests all 189,961,810 odd primes below 4·10⁹
other than 5, and again finds only 463. Given the proved results, one
modular power per prime decides the question exactly:
* r(p) | B = (p ∓ 1)/4 (§65, §67);
* r(p²) ∈ {r(p), p·r(p)} (this section);
* p·r(p) does not divide B, since B < p.

So p is exceptional iff the collision holds mod p² at depth B; §70 proves
this test. Only the C code itself is unverified. It reproduces the Python result below 10⁷.
Heuristically such primes up to x should number about log log x, so a
single one in this range is unsurprising.

Equivalently, 463² divides U₄₆₄ for the Lucas sequence U(4, 5), whose
roots are 2 ± i. This is a Wall–Sun–Sun-type condition for that sequence.
463 is not a Wieferich prime to base 5, nor to base 2+i in ℤ[i]. A web
search found the k-Wall–Sun–Sun literature (Q = −1) but nothing on U(4, 5)
or on 463. I claim no novelty; such searches over (P, Q) may exist.

## 70 · The exact test behind the 463 search

[Pre-registered](PREREG-70.md). [Phase70](Phase70.lean) turns §69's prose
argument into theorems.

* `exceptional_iff`: for a prime p ≠ 5 and 0 < B < p with r(p) | B,
  r(p²) = r(p) iff (2+i)^B and (2−i)^B collide mod p².
* `exceptional_iff_three` and `exceptional_iff_one`: at B = (p+1)/4 for
  p ≡ 3 mod 4, and at B = (p−1)/4 for p ≡ 1 mod 4 with p ≠ 5,
  r(p²) = r(p) iff p² divides 2a, 2b, a+b or a−b, where (2+i)^B = a + bi.

This is exactly what [wss_search.c](wss_search.c) computes. So the claim
that 463 is the only such prime below 4·10⁹ now rests on proved
mathematics plus one unverified C program.

## 71 · The step law at prime powers

[Pre-registered](PREREG-71.md). [Phase71](Phase71.lean):

* `order_step`: for a prime p ≠ 5 and k ≥ 1,
  r(p^k) | r(p^(k+1)) | p·r(p^k). So each step multiplies r by 1 or by p.

The proof uses `lift_step`. If p^k divides x − y with k ≥ 1, then p
divides x − y, so p divides the geometric sum Σ x^i y^(p−1−i) (Mathlib's
`dvd_geom_sum₂_self`). Hence p^(k+1) divides (x − y)·Σ = x^p − y^p.

[step_control.py](step_control.py) follows 123 steps for the odd primes
p < 200 other than 5, with p^(k+1) < 10⁷. The factor is p every time
(*measured*). Only the part below 20000, computed by plain iteration, is
independent of this theorem; above that the script uses the step law to
choose between r and p·r.

## 72 · After one factor p, every step is p

[Pre-registered](PREREG-72.md). [Phase72](Phase72.lean):

* `step_exact`: for an odd prime p ≠ 5 and k ≥ 1, if
  r(p^(k+1)) = p·r(p^k) then r(p^(k+2)) = p·r(p^(k+1)).
* `all_steps`: if r(p²) = p·r(p), then r(p^(k+1)) = p^k·r(p) for all k.
* `depth_463`: r(463^(k+2)) = 463^k·116 for all k. The base case
  r(463³) = 463·116 is a kernel computation.

So the whole tower r(p), r(p²), r(p³), … is fixed by its first step. With
§70 and the search, every odd prime p < 4·10⁹ other than 5 and 463 has
r(p^(k+1)) = p^k·r(p) for all k. That rests on the proofs plus the C
program. Only 463 stalls, and only once.

The proof does not use primality of p in ℤ[i], which fails for
p ≡ 1 mod 4. Two lemmas replace it.

* `not_dvd_lift` uses Mathlib's `odd_sq_dvd_geom_sum₂_sub`. If p^k
  divides x − y exactly, with y invertible mod p up to a factor 5^n, then
  p^(k+2) does not divide x^p − y^p.
* `units_eq_of_dvd`: two units of ℤ[i] that are congruent mod an odd
  p ≥ 3 are equal.

Before the proof, an exploratory exact run (exact given §71) checked the
9590 odd primes ≤ 10⁵ other than 5, up to p⁵. Its only factor-1 step was
463 → 463².

## 73 · How often the bound is attained: a square law (measured)

[Pre-registered](PREREG-73.md). No Lean; [bound_density.py](bound_density.py).

Modulo p, r(p) is the order of z = label(2+i)/label(2−i) in a cyclic group
of order B = (p ∓ 1)/4. The naive guess treats z as random, so the
expected number of primes with r(p) = B is Σ φ(B)/B.

* **The naive model undercounts.** The pre-registered range, primes below
  2·10⁵, gives +1.93% overall, +1.70% for p ≡ 3 mod 4, and +2.15% for
  p ≡ 1 mod 4. The last is past the 2% kill line. Up to 5·10⁶ the gap
  stays at +1.74%, about 12 standard deviations.
* **The cause is a square law** (*measured*, exploratory). When 2 | B,
  r(p) | B/2 exactly when p ≡ ±1 mod 5. It holds for all 174,166 such
  primes below 5·10⁶. So whether z is a square is fixed by a congruence;
  that is the only deviation found. Each prime q taken alone, and each
  pair of small primes other than (2, 5), matches the random model.
* **Corrected model.** Let the square law decide q = 2 and treat every
  other q as random. The gap is then +0.07%, −0.11% and −0.05% at
  2·10⁵, 2·10⁶ and 5·10⁶ (|z| ≤ 0.7).

Why, informally (*derived*; proved in §74). Since 5 = (2+i)(2−i),
z = (2+i)²/5, so √z = (2+i)/√5 lies in ℚ(i, √5). Take p ≡ 3 mod 4 and
j = B/2, so 8j = p + 1. Frobenius gives 2−i ≡ (2+i)^p. A collision at
depth j then says that (2+i)^((p²−1)/8) is a unit ±1 or ±i. That holds
iff 2+i is a square in F_{p²}. Since the norm map is onto F_p^×, it holds
iff 5 = N(2+i) is a square mod p, i.e. p ≡ ±1 mod 5. For p ≡ 1 mod 4 the
same argument works modulo a prime π above p.

This is the same kind of correction as Hooley's for Artin's conjecture,
when the base is related to a quadratic field inside a cyclotomic field.
It is probably classical for Lucas sequences. I did not search the
literature, and no novelty is claimed.

## 74 · The square law, proved

[Pre-registered](PREREG-74.md). [Phase74](Phase74.lean) proves §73's
measured law, for both residue classes in which 2 | B:

* `square_law_seven`, `square_law_seven'`: for a prime p ≡ 7 mod 8,
  r(p) | (p+1)/8 iff p ≡ ±1 mod 5.
* `square_law_one`, `square_law_one'`: for a prime p ≡ 1 mod 8,
  r(p) | (p−1)/8 iff p ≡ ±1 mod 5.

Route for p ≡ 7 mod 8. Work in the domain ℤ[i]/p with x = 2+i, y = 2−i
and j = (p+1)/8. A collision is y^(4j) = x^(4j). Multiplying by x^(4j)
and using x^p = y and xy = 5, this becomes 5^(p/2) = 1. Then Mathlib's
`ZMod.euler_criterion` and quadratic reciprocity with 5
(`ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`) finish, through
`five_square_iff`.

For p ≡ 1 mod 8 the same computation runs in ℤ[i]/π for a prime π above
p, where x^(p−1) = 1. `lift_pi`, the lifting step of Phase 67 now stated
as a lemma, moves the collision from π back to p.

With this, the corrected density model of §73 rests on a theorem for
q = 2. The random-element assumption for odd q is still only measured.

## 75 · The density constant (measured, conjectural)

[Pre-registered](PREREG-75.md). No Lean; [density_constant.py](density_constant.py).

Assume the square law (§74, proved) decides q = 2, and every odd q with
q | B independently has a 1/q chance of making z a q-th power. Then the
proportion of primes with r(p) = (p ∓ 1)/4 should tend to

  C = (29/19)·A ≈ 0.570775,

where A = Π_q (1 − 1/(q(q−1))) ≈ 0.3739558 is Artin's constant. The
factor 29/19 replaces A's q = 2 and q = 5 factors, 1/2 and 19/20, by
their joint average 0.725 over p mod 40. The 2-part and 5-part are
entangled, because both the square law and 5 | B depend on p mod 5.

* **P130 held:** below 5·10⁶ the observed proportion is 0.570866, which
  is +0.016% from C. Below 10⁶ it is +0.072%.
* **P131 held:** for q = 3, 7 and 11, the fraction of primes where z is a
  q-th power shows no dependence on p mod 20q (chi-square p-values 0.985,
  0.475 and 0.065). No odd-q entanglement is visible.

Caveats. C is a conjecture. Its existence as a density is of Artin/Hooley
type, and would need GRH-style input to prove. The observed proportion
0.5709 was known before C was computed (PREREG-75 says so), but nothing
was fitted. Constants of this shape are classical for Artin-type problems.

Literature note (web search, 2027-01-01; abstracts and snippets only, not
full papers). r(p) is the rank of apparition of the Lucas sequence U(4, 5),
whose discriminant is −4, taken modulo the units {±1, ±i}. "Primes of
maximal rank", where the rank equals p − (D/p), are an established
notion ([Ieronymou](https://cs.uwaterloo.ca/journals/JIS/VOL17/Ieronymou/ier5.pdf)).
Densities of primes with d | rank are proved, or conditional on GRH:
[Sanna](https://arxiv.org/pdf/2008.12506),
[index of appearance](https://arxiv.org/pdf/2212.06127) and
[Cera Da Conceição](https://arxiv.org/abs/2604.20014). See also
[Moree 1996](https://jtnb.centre-mersenne.org/item/JTNB_1996__8_2_449_0)
and [Moree–Stevenhagen 2001](https://jtnb.centre-mersenne.org/item/JTNB_2001__13_1_241_0.pdf).
Near-primitive-root densities have the form ρ·A with ρ rational
([near-primitive roots](https://arxiv.org/pdf/1112.5090)). None of these
sources, as far as the snippets show, states the square law for
(2+i)/(2−i) or the constant (29/19)·A. Both are special cases of that
machinery: the square law is the q = 2 Kummer entanglement, since
√z ∈ ℚ(ζ₂₀). They are recorded as likely known in principle and not
located, with no novelty claimed.

A later partial reading of Cera Da Conceição
([HTML v3](https://arxiv.org/html/2604.20014v3); about 40% read verbatim,
the rest summarised) found the general mechanism as its Lemma 4. For a
norm-1 element γ = u + v√Δ_K, γ is a square in K(ζ_n) iff Δ₁ | n or
Δ₂ | n, where K₁ = ℚ(√c), K₂ = ℚ(√(c/Δ_K)) and c = (u−1)/2. Here, with
z = (3 + 4i)/5, c = −1/5, so the two fields are ℚ(√−5) and ℚ(√5).
Their conductors 20 and 5 divide the relevant n exactly when p's class
mod 40 makes z a square. That is the square law, as a special case of a
known lemma. That paper's densities are for d | rank. The part that was
read says nothing about maximal rank or a constant like (29/19)·A.

## 76 · The exact factor for coprime moduli

[Pre-registered](PREREG-76.md). [Phase76](Phase76.lean):

* `order_mul_exact`: take M, N ≥ 3, prime to 5 and to each other, and let
  L = lcm(r(M), r(N)). Let u_M and u_N be units with (2+i)^L·u ≡ (2−i)^L
  modulo M and modulo N respectively. Then r(MN) = L · ord(u_M·u_N⁻¹).

So §68's unexplained factor 1, 2 or 4 is the order of the mismatch
between the two local units. A collision mod MN at depth L·k forces the
common unit to be u_M^k and u_N^k at once: units are distinct mod K ≥ 3
(`units_eq_of_dvd_int`), and 2+i can be cancelled (`cancel_v0`).

[factor_control.py](factor_control.py) recomputes r(MN) by plain
iteration for the 3062 coprime pairs 3 ≤ M < N with MN < 3000, both prime
to 5, and finds the formula exact. The factors come out
1 : 2 : 4 = 1418 : 678 : 966 (*measured*).

## 77 · Other split primes (measured)

[Pre-registered](PREREG-77.md). No Lean; [split_primes.py](split_primes.py).

Replace 5 by any prime ℓ ≡ 1 mod 4 with ℓ = a² + b², and 2+i by
g = a + bi. The §74 argument used only gḡ = 5 and Frobenius, so it
predicts the following (*measured* for ℓ = 5, 13, 17, 29 and 37; the
square law is proved for every ℓ in §78):

* **Square law:** if 2 | B, then r_ℓ(p) | B/2 iff (ℓ/p) = 1. It held
  with no exceptions at about 39,000 primes below 10⁶ for each ℓ.
* **Density:** the proportion of primes with r_ℓ(p) = B is close to
  C_ℓ = A·(1 + ℓ(ℓ−1)/(2(ℓ² − ℓ − 1))). Below 2·10⁶ the gaps are
  −0.05%, +0.06%, +0.33%, −0.06% and −0.06%. The +0.33% for ℓ = 17 is
  about 1.4 s.d.

C_ℓ decreases from 29/19·A ≈ 0.5708 at ℓ = 5 to 1.5·A ≈ 0.5609 as
ℓ → ∞. As ℓ grows, the entanglement between q = ℓ and the square law
fades, and only the square law's fixed contribution, the factor 3/2,
remains.

## 78 · The square law for every split prime

[Pre-registered](PREREG-78.md). [Phase78](Phase78.lean):

* `gen_square_law_seven`: take primes p ≡ 7 mod 8 and ℓ ≡ 1 mod 4 with
  p ≠ ℓ, and any g ∈ ℤ[i] with g·ḡ = ℓ. Then some unit u has
  p | g^j·u − ḡ^j at j = (p+1)/8 iff ℓ is a square mod p.
  `split_square_iff` restates this as p being a square mod ℓ.

The proof is §74's with 2+i → g. Frobenius on a general element uses
Fermat for its two integer coordinates. Cancellation of nonzero elements
replaces the unit lemmas specific to 5.

* `gen_square_law_one`: the same for p ≡ 1 mod 8 at j = (p−1)/8. It is
  proved modulo a prime π above p. `lift_pi_gen` is Phase 74's lifting
  step for any D with D = −u·D̄, and `conj_rel` supplies that relation
  for D = g^j·u − ḡ^j.

So the square law holds for every split prime ℓ in both residue classes
where 2 | B.

## 79 · The depth bound for every split prime

[Pre-registered](PREREG-79.md). [Phase79](Phase79.lean):

* `gen_bound_three`: for a prime p ≡ 3 mod 4 and **any** g ∈ ℤ[i], some
  unit u has p | g^B·u − ḡ^B at B = (p+1)/4.
* `gen_bound_one`: for a prime p ≡ 1 mod 4, with g·ḡ = ℓ a prime
  different from p, the same holds at B = (p−1)/4.

So r_ℓ(p) | (p ∓ 1)/4, which §77 only asserted, is proved for every split
ℓ. Both proofs go through `fourth_reach`: in a domain where I² = −1,
b⁴ = a⁴ forces b = a·u for a unit u. For p ≡ 3, `frob_three` gives
x^(p+1) = xy = y^(p+1). For p ≡ 1, Fermat modulo π gives
X^(p−1) = 1 = Y^(p−1), and `lift_pi_gen` lifts the result to p.

## 80 · 463-type primes for other split primes (measured)

[Pre-registered](PREREG-80.md). No Lean; [wss_split.py](wss_split.py).

Primes p < 10⁷ with r_ℓ(p²) = r_ℓ(p), found by the collision test mod p²
at depth (p ∓ 1)/4. The test was checked against a direct computation of
r_ℓ(p²) for every p < 3000.

| ℓ | g | exceptional primes p < 10⁷ |
|---|---|---|
| 5 | 1+2i | 463 |
| 13 | 2+3i | 73 |
| 17 | 1+4i | 313 |
| 29 | 2+5i | none |
| 37 | 1+6i | 41, 223919, 4242247 |
| 41 | 4+5i | 3, 7, 11, 31247 |

For ℓ ≠ 5 there are 9 in total, against λ = 12.49 expected from the 1/p
heuristic (99% Poisson interval [4, 22]). So 463 is not special to 5:
every ℓ tried except 29 has such primes, at about the rate the heuristic
predicts. Several are small (3, 7, 11 for ℓ = 41), where the chance 1/p
is large.

The criterion is proved for every ℓ in §81; it is also checked directly
below 3000. I have not checked whether these lists appear in
OEIS or the Wall–Sun–Sun literature for the Lucas sequences U(2a, ℓ).

## 81 · The exceptional-prime criterion for every split prime

[Pre-registered](PREREG-81.md). [Phase81](Phase81.lean) proves the
criterion §80's search uses, without orders or labels. Write `Coll g K j`
when some unit u has K | g^j·u − ḡ^j.

* `coll_add`, `coll_sub`, `coll_gcd`: the depths of collision mod K
  contain 0 and are closed under sums, under differences (when g cancels
  mod K) and under gcd.
* `gen_exceptional_iff`: take g·ḡ = ℓ prime, p a prime other than ℓ, and
  0 < B < p with a collision mod p at depth B. Then there is a collision
  mod p² at depth B iff the collision depths mod p and mod p² coincide,
  which is the order-free form of r_ℓ(p²) = r_ℓ(p).

Phase 79 supplies B = (p ∓ 1)/4. The proof: a collision at depth j mod p
lifts to depth p·j mod p² (Phase 71's `lift_step`). Since p ∤ B, the gcd
closure then gives gcd(B, p·j) = gcd(B, j), and hence j itself. So the
lists of §80 rest on proved mathematics plus the Python search.

## 82 · Held-out split primes (measured)

[Pre-registered](PREREG-82.md). No Lean. The same search as §80
(`wss_split.py 10000000 53,61,73,89,97,101`), run on six split primes ℓ
that had not been looked at:

| ℓ | g | exceptional primes p < 10⁷ |
|---|---|---|
| 53 | 2+7i | 3, 157 |
| 61 | 5+6i | 7, 101089 |
| 73 | 3+8i | 13, 19, 33119 |
| 89 | 5+8i | none |
| 97 | 4+9i | 3, 127, 947, 4049, 18553 |
| 101 | 1+10i | 3, 89, 1597 |

That is 15 against λ = 15.17 (99% interval [6, 26]). Pooled over the
eleven ℓ of §80 and §82: 24 against 27.66 (interval [15, 42];
P(X ≤ 24) = 0.28). The 1/p heuristic survives a held-out test. Most hits
are small primes, as it predicts, and none lies above 4.3·10⁶.

## 83 · These are Lucas–Wieferich primes (literature link, measured)

No pre-registration: a literature check after §82, not a prediction.
The exceptional primes of §80 and §82 are the **Lucas–Wieferich primes**
of the sequence U(2a, ℓ), whose roots are g = a+bi and ḡ. Such a prime is
an odd p ∤ D with U_{p−ε} ≡ 0 mod p², where D = −4b² and ε = (D/p).
[lucas_wieferich.py](lucas_wieferich.py) computes them directly by a 2×2
matrix power. Below 3·10⁵ they agree with the §80/§82 lists for all
twelve ℓ, except for one prime: p = 3 for ℓ = 97 (g = 4+9i), where
p | b. There g ≡ ḡ mod 9 outright, so the collision is at depth 1, and
the Lucas definition excludes p because p | D.

Why they agree, in outline (the first step is formalised in §84): U_n ≡ 0 mod m iff
g^n ≡ ḡ^n mod m when g − ḡ = 2bi is invertible mod m. So the rank of
apparition ρ is the order of z = g/ḡ, and r | ρ | 4r. For odd p the
p-parts of ρ and r coincide, so ρ(p²) = ρ(p) iff r(p²) = r(p).

So 463 is a Lucas–Wieferich prime for (P, Q) = (4, 5), and
the names in this programme map onto an existing term. The definition was
seen only in a search-result summary of the google-deepmind
formal-conjectures page `WallSunSunPrimes`, which returned 404 when
fetched. A targeted search after §85 ("Lucas–Wieferich" tables; small-P
Wall–Sun–Sun searches) found the term attributed to McIntosh and
Roettger (2007), per [arXiv 2101.04901](https://arxiv.org/pdf/2101.04901),
and searches for the Fibonacci case (none below 9.7·10¹⁴,
[Wikipedia](https://en.wikipedia.org/wiki/Wall%E2%80%93Sun%E2%80%93Sun_prime)).
It found no table for (P, Q) = (4, 5) or the other pairs here. These are
search-result summaries, not papers read in full. So the lists are
not known to be new or known; they are cheap to compute, and likely
appear in unpublished searches.

## 84 · The Lucas link in Lean

[Pre-registered](PREREG-84.md). [Phase84](Phase84.lean):

* `lucasU P Q`: U₀ = 0, U₁ = 1, U_{n+2} = P·U_{n+1} − Q·U_n.
* `lucas_identity`: (g − ḡ)·U_n(2a, a²+b²) = g^n − ḡ^n for g = a+bi.
* `lucas_dvd_iff`: for an odd prime p ∤ b, p^k | U_n iff
  p^k | g^n − ḡ^n in ℤ[i].
* `lucas_coll`: so p² | U_n gives a collision mod p² at depth n.
* `lucas_463`: 463² | U₄₆₄(4, 5), by kernel computation.

The converse, and the full equivalence, are §85.

## 85 · The Lucas–Wieferich equivalence

[Pre-registered](PREREG-85.md). [Phase85](Phase85.lean):

* `coll_four`: a collision at depth n, with any unit, gives
  K | g^(4n) − ḡ^(4n), because u⁴ = 1.
* `lucas_wieferich_iff`: take g·ḡ = ℓ prime, p an odd prime other than ℓ
  with p ∤ b, and p colliding at depth B. Then p² | U_{4B}(2a, ℓ) iff
  there is a collision mod p² at depth B.

With B = (p ∓ 1)/4 from Phase 79, 4B = p − ε. Combined with §81, this
proves what §83 only checked numerically: among primes p ∤ 2bℓ, the
exceptional primes (r_ℓ(p²) = r_ℓ(p)) are exactly the Lucas–Wieferich
primes of U(2a, ℓ). The proof of (⇒): 4B and p·B are both collision depths
mod p², and gcd(4B, pB) = B for any odd p. No bound on B is needed.

## 86 · Held-out test of the density formula (measured)

[Pre-registered](PREREG-86.md). No Lean.
`split_primes.py 2000000 53,61,73,89,97,101` ran on six split primes not
used in §77. Over the 148,931 primes below 2·10⁶, the proportion with
r_ℓ(p) = (p ∓ 1)/4, against C_ℓ:

| ℓ | observed | C_ℓ | gap |
|---|---|---|---|
| 53 | 0.561777 | 0.561002 | +0.138% |
| 61 | 0.561851 | 0.560985 | +0.154% |
| 73 | 0.562200 | 0.560969 | +0.219% |
| 89 | 0.561931 | 0.560958 | +0.174% |
| 97 | 0.561669 | 0.560954 | +0.128% |
| 101 | 0.560239 | 0.560952 | −0.127% |

All gaps are under 0.5%, and each is within about 1 sd (0.22%). No odd-q
entanglement shows up, including for ℓ ≡ 1 mod 3 (61, 73, 97) and
ℓ ≡ 1 mod 5 (61, 101). Five of the six gaps are positive, but the six
runs share the same primes, so this is not evidence of a bias. The
square law held at every p < 10⁶ tested.

## 87 · Lucas–Wieferich primes to 10⁹ for eleven ℓ (measured)

[Pre-registered](PREREG-87.md). [wss_search.c](wss_search.c) now takes
g = a+bi as optional arguments (`./wss lo hi a b`). As a control, it
reproduces every §80/§82 list below 10⁷, and 463 for the default 2+i.
Over [10⁷, 10⁹) (50,182,955 primes per ℓ) there are three new exceptional
primes:

| ℓ | g | new p in [10⁷, 10⁹) |
|---|---|---|
| 13 | 2+3i | 12021953 |
| 53 | 2+7i | 74284513 |
| 89 | 5+8i | 256205471 |

None for ℓ = 17, 29, 37, 41, 61, 73, 97 or 101. Three against
λ = 2.76 expected (99% interval [0, 8]). Each of the three was
rechecked independently: U_{p−ε}(2a, ℓ) ≡ 0 mod p², computed by the
matrix power in [lucas_wieferich.py](lucas_wieferich.py). ℓ = 89, which had
none below 10⁷, now has one. The 1/p heuristic keeps fitting: 27 found
across eleven ℓ up to these bounds, against 30.4 expected.

## 88 · The search to 4·10⁹ (measured)

[Pre-registered](PREREG-88.md). The same search over [10⁹, 4·10⁹)
(139,114,278 primes per ℓ) found two more: **1585544039** for ℓ = 41
(g = 4+5i) and **1760321471** for ℓ = 53 (g = 2+7i). Both were confirmed
by the Lucas-sequence computation. Two against λ = 0.71 (99% interval
[0, 4]; P(X ≥ 2) ≈ 0.16).

Totals for the eleven ℓ ≠ 5, all searched below 4·10⁹: 29 exceptional
primes against 31.1 expected. ℓ = 53 now has four (3, 157, 74284513,
1760321471). ℓ = 17, 29, 37, 61, 73, 97 and 101 have none above 10⁷.

## 89 · The index distribution: a failed prediction and a quartic law (measured)

[Pre-registered](PREREG-89.md). [index_dist.py](index_dist.py) computes
the exact index k = B/r(p) for g = 2+i and every prime below 2·10⁶.
It compares the counts with a random-element model that fixes only the
square-law bit.

**The prediction failed.** k = 1, 3, 5, 7, 9 and 11 fit (|z| < 1.4), but
the model is off at k = 2 (z = +9.4), 4 (−7.8), 8 (−5.9), 10 (−16.7)
and 12 (−4.5).

**Diagnosis (post hoc)**, in [quartic_diag.py](quartic_diag.py) and
[octic_diag.py](octic_diag.py). When 4 | B and p ≡ ±1 mod 5, so that z is a
square, whether z is a **fourth power is deterministic**:

| p mod 16 | p mod 5 | primes | z a fourth power |
|---|---|---|---|
| 1 | 1 | 4623 | all |
| 1 | 4 | 4652 | none |
| 15 | 1 | 4640 | none |
| 15 | 4 | 4640 | all |

That is, r(p) | B/4 iff p ≡ ±1 mod 80 (*observed*, not proved). The next
bit is not fixed: given a fourth power, z is an eighth power about half
the time (0.504, 0.504 below 4·10⁶), and likewise for sixteenth powers.
The 5-part of k fits the model (0.200 and 0.202 against 1/5).

With the fourth-power bit added (`index_dist.py 2000000 quartic`), every
k ≤ 12 fits, with |z| ≤ 2.3. That is a fit of one bit chosen after seeing
the data, so it is not yet a confirmed law. §90 tests it on held-out
data.

## 90 · The quartic law on held-out data (measured)

[Pre-registered](PREREG-90.md). Both held-out predictions held:

* **P154:** [quartic_law.py](quartic_law.py) finds no exception to
  "r(p) | B/4 iff p ≡ ±1 mod 80" among the 140,184 primes in
  [2·10⁶, 2·10⁷) with 4 | B and p ≡ ±1 mod 5.
* **P155:** on [2·10⁶, 6·10⁶] the two-bit index model fits every
  k ≤ 12, with |z| ≤ 2.3.

**Q1 (ℓ = 13, g = 2+3i):** the fourth-power bit is again a function of
(p mod 16, p mod 13). For p ≡ 1 mod 16, z is a fourth power iff
p mod 13 ∈ {1, 3, 9}, which are the fourth powers mod 13. For
p ≡ 15 mod 16, it is iff −p mod 13 is. For ℓ = 5 the only fourth power
mod 5 is 1, which gives the mod-80 law. This suggests, for every split ℓ:

> if 4 | B and (ℓ/p) = 1, then r_ℓ(p) | B/4 iff εp is a fourth power
> mod ℓ, where p ≡ ε mod 4.

This has the shape of a rational quartic reciprocity law
(Burde-type), since z = g²/ℓ. It is very likely classical in substance,
and no novelty is claimed. §91 tests it on held-out ℓ.

## 91 · The general quartic law on held-out ℓ (measured)

[Pre-registered](PREREG-91.md). `quartic_law.py 3 2000000 a b` was run
for ten split primes not used to find the law: ℓ = 17, 29, 37, 41, 53, 61,
73, 89, 97, 101. In every case with p < 2·10⁶, p ≠ ℓ, 4 | B and
(ℓ/p) = 1 (185,466 cases in all, about 18,500 per ℓ):

> r_ℓ(p) | B/4 iff εp is a fourth power mod ℓ, where p ≡ ε mod 4.

There were **no exceptions.** Together with §74/§78 (the square law,
proved), this makes two deterministic bits of the index. Eighth powers
looked random for ℓ = 5 (§89).

**Status:** measured on about 3.7·10⁵ cases across twelve ℓ (§90, §91);
not proved. A proof would need quartic reciprocity, which Mathlib does
not have. The shape matches Burde's rational quartic reciprocity law
(1969) and its generalisations; see Lemmermeyer,
[Rational Quartic Reciprocity](https://arxiv.org/pdf/1310.6591), and
[arXiv 2002.02236](https://arxiv.org/pdf/2002.02236), which states Burde's
law. I have not checked that the law above follows from those statements;
it very likely does, since z = g²/ℓ. No novelty is claimed.

## 92 · Reducing the quartic law to reciprocity (derived, checked)

[Pre-registered](PREREG-92.md). On the branch p ≡ 1 mod 16,
(ℓ/p) = 1, work modulo a prime π = a+bi above p. A collision at depth B/4
means z is a fourth power in F_p, and z = g²/ℓ. So it holds iff

> (g mod π / p)₂ = (ℓ/p)₄, where (ℓ/p)₄ = ℓ^{(p−1)/4} mod p.

[quartic_reduce.py](quartic_reduce.py) confirms this against the collision
test in all 111,140 cases with p < 2·10⁶, across the twelve ℓ, with no
disagreement. The step from π to p is taken as in §74/§78 and not
re-proved here.

On this branch, the measured law of §91 is therefore equivalent to

> (g mod π / p)₂ · (ℓ/p)₄ = (p/ℓ)₄,

a product of quartic symbols equal to a quadratic symbol. That is the form
of Burde's rational quartic reciprocity law. What remains is matching
the signs and symbols to Burde's statement, or to the Williams–Hardy–Friesen
generalisation in Lemmermeyer's paper. I have not done that. The branch
p ≡ 15 mod 16 (p inert) needs the analogous argument in F_{p²} and was not
attempted.

## 93 · A paper proof of the quartic law

[Pre-registered](PREREG-93.md). [QUARTIC_LAW.md](QUARTIC_LAW.md) derives
the §91 law from Gauss's quartic reciprocity. For both branches the
reciprocity sign is +1, because 16 | p ∓ 1.

* **Split, p ≡ 1 mod 16:** z is a fourth power mod π iff
  (π₀π̄₀/g₀)₄ = (p/g₀)₄ = 1.
* **Inert, p ≡ 15 mod 16:** z = g^{1−p} is a fourth power in the norm-one
  group iff g is a fourth power in F_{p²}. By reciprocity with the primary
  prime −p, that is iff (−p/g₀)₄ = 1.

The inert reduction (collision at B/4 iff g^{(p²−1)/4} = 1) was checked in
all 111,429 cases below 2·10⁶, with no disagreement
([quartic_reduce.py](quartic_reduce.py)). The proof also shows that the
hypothesis (ℓ/p) = 1 is unnecessary; 124,414 unfiltered cases below
5·10⁵ agree.

Status: proved on paper modulo classical quartic reciprocity, not
formalised. It is very likely known.

## 94 · The inert quartic reduction in Lean

[Pre-registered](PREREG-94.md). [Phase94](Phase94.lean):

* `coll_iff_pow_four`: in a domain quotient of ℤ[i] where i² = −1, a
  collision at depth j iff ḡ^{4j} = g^{4j}.
* `quartic_inert`: for a prime p ≡ 15 mod 16 and g·ḡ = ℓ prime with
  ℓ ≠ p, a collision mod p at depth (p+1)/16 iff g^{(p²−1)/4} ≡ 1 mod p.

This formalises the reciprocity-free half of the inert case of
[QUARTIC_LAW.md](QUARTIC_LAW.md). What remains for the quartic law is
quartic reciprocity itself, (g₀/−p)₄ = (−p/g₀)₄, which Mathlib lacks.

## 95 · The split quartic reduction in Lean

[Pre-registered](PREREG-95.md). [Phase95](Phase95.lean),
`quartic_split`: for a prime p ≡ 1 mod 16 with p = π·π̄ (the data of
`pi_setup`) and any g, a collision mod p at depth (p−1)/16 holds iff
g^{(p−1)/4} ≡ ḡ^{(p−1)/4} mod π.

With §94 this covers both halves of [QUARTIC_LAW.md](QUARTIC_LAW.md)
up to quartic reciprocity. The remaining input, on both branches, is
the classical law (α/β)₄ = (β/α)₄ for primary α, β, with sign +1
here.

## 96 · No congruence law for eighth powers (measured)

[Pre-registered](PREREG-96.md). [octic_classes.py](octic_classes.py),
for ℓ = 5 and p < 5·10⁷:

* **Control.** The fourth-power bit is deterministic in every class mod 80
  where it is defined (1, 31, 49, 79), as in §90.
* **Eighth powers.** Among the 93,559 primes with 8 | B and z a fourth
  power, the eighth-power bit shows no dependence on p mod 800 = 32·25.
  There are 10 admissible classes; max |z| = 1.36, and χ² = 5.0 on 10 df
  (p ≈ 0.89).

So the deterministic part of the 2-adic index stops at fourth powers, as
expected if ℚ(i, z^{1/8}) is non-abelian over ℚ. That non-abelian claim
is not checked here. Only classes mod 800 were tested; a congruence to a
larger modulus is not excluded.

## 97 · The Wieferich quotient is uniform (measured)

[Pre-registered](PREREG-97.md). The 1/p heuristic assumes that the
quotient v = ((g^B·u − ḡ^B)/p mod π) is uniform on F_p; p is exceptional
iff v = 0. [quotient_uniform.py](quotient_uniform.py) tests this on the
74,415 split primes below 2·10⁶:

* ℓ = 5: χ² = 16.6 on 19 df (p ≈ 0.61); v = 0 never. The exceptional
  prime 463 is inert.
* ℓ = 13: χ² = 22.4 on 19 df (p ≈ 0.27); v = 0 once, at p = 73, the
  known exceptional prime.

So the assumption behind the heuristic passes a direct test, not only
the count of hits. Inert primes are §98.

## 98 · The Wieferich quotient at inert primes (measured)

[Pre-registered](PREREG-98.md). At an inert p, D = −u·D̄ puts the
quotient on a line over F_p. That relation was asserted at every p, and
the coordinate is D.im if u = 1 and D.re otherwise
(`quotient_uniform.py N a b inert`). Over the 74,515 inert primes below
2·10⁶:

* ℓ = 5: χ² = 11.8 on 19 df (p ≈ 0.90); the only zero is at p = 463.
* ℓ = 13: χ² = 15.7 on 19 df (p ≈ 0.68); no zero.

With §97, the quotient behind the 1/p heuristic is uniform at both split
and inert primes, and its zeros are exactly the known exceptional primes.

## 99 · The unit order ρ(p)/r(p) (measured)

[Pre-registered](PREREG-99.md). ρ(p) is the order of z in (ℤ[i]/p)^×,
the Lucas rank of apparition; r(p) is its order modulo units. So ρ/r is the
order of the unit at depth r(p). [unit_order.py](unit_order.py)
tabulates it by (p mod 16, p mod 5) for ℓ = 5.

* **Q2, p < 10⁶:** 28 of the 32 classes are deterministic. Whenever
  p ≡ ±2 mod 5 (z not a square), ρ/r = 4. The other deterministic
  values, as (p mod 16, p mod 5) → ρ/r: (3,1), (5,4), (11,1), (13,4) → 1;
  (3,4), (5,1), (11,4), (13,1) → 2; (1,4), (7,1), (9,4), (15,1) → 4.
* **P167, held out on [10⁶, 5·10⁶):** the 28-class rule had no
  exception among 236,316 primes.
* **The four mixed classes** are (1,1) and (15,4), where z is a fourth
  power, with ρ/r = 1 : 2 : 4 in proportions ≈ 1/6 : 1/6 : 2/3; and (9,1)
  and (7,4), where 2 ∥ B and z is a square, with ρ/r = 1 or 2 about equally
  often. In each, the free choice is the next 2-adic bit (the random
  eighth-power bit of §96, or whether r(p) is even).

Reading, derived in §100: ρ/r is a function of the 2-adic
position of r(p) inside B. The square and quartic laws fix that position
except in these four classes. This also explains why the coprime factors
of §76 are far from uniform. The rule above is a measured table, not a
theorem.

## 100 · Why the unit order is what it is (derived, checked)

[Pre-registered](PREREG-100.md). z lies in a cyclic group of order 4B:
F_p^× when p splits, the norm-one group when p is inert. μ₄ is its unique
subgroup of order 4, and the least k with z^k ∈ μ₄ is ρ/gcd(ρ, 4). Hence

> ρ(p)/r(p) = gcd(ρ(p), 4), with v₂(ρ) = v₂(4B) − s,

where s is the number of times z can be square-rooted, up to v₂(4B). This
identity held in all 78,496 primes below 10⁶. It explains the §99 table:
ρ/r is 4 exactly when 4 | ρ. It is deterministic wherever the square and
quartic laws fix s, and mixed where s is free. One consequence was checked
directly: at p ≡ 9 mod 16, p ≡ 1 mod 5, z is always a fourth power in
F_p (2,447 of 2,447), which is why ρ/r is never 4 there. That case is
explained in §101.

## 101 · The quartic law for 8 | p ∓ 1 (derived, checked)

[Pre-registered](PREREG-101.md). The argument of
[QUARTIC_LAW.md](QUARTIC_LAW.md) only needs 8 | p − ε: the unit factors
and reciprocity signs are still +1. So, for p ≡ ε = ±1 mod 8:

> z is a fourth power in its cyclic group of order 4B iff εp is a
> fourth power mod ℓ.

[quartic_eight.py](quartic_eight.py) found no exception in 470,647 cases
(p < 10⁶, twelve ℓ), about 117,000 in each class p mod 16. When 16 | p − ε
this is the quartic law of §91. When p ≡ ±9 mod 16 (2 ∥ B) it is new
here, and it explains §100: at p ≡ 9 mod 16 with p ≡ 1 mod 5, p is a
fourth power mod 5, so z is too.

## 102 · The quartic bit when B is odd (derived, checked)

[Pre-registered](PREREG-102.md). For p ≡ ±3 mod 8, G has order 4B with
B odd. −1 is then not a fourth power, so the answer depends on which
prime g = a+bi is chosen (i·g negates z). The derivation tracks the unit
in g's primary associate, which gives a square −1 exactly when b is odd:

> if (ℓ/p) = 1 and p ≡ ε mod 4, then z is a fourth power in G iff
> (εp)^{(ℓ−1)/4} ≡ (−1)^b mod ℓ.

[quartic_odd.py](quartic_odd.py): there were no exceptions in 235,643
cases (p < 10⁶, twelve g). The sign is essential. With +1 in place of
(−1)^b the statement fails in *every* case for the six g with b odd, and in
none for the six with b even, exactly as predicted.

With §101, the fourth-power bit of z is now determined, on paper, for
every odd prime p ≠ ℓ at which z is a square.

## 103 · Predicting ρ(p)/r(p) for every ℓ (derived, checked)

[Pre-registered](PREREG-103.md). Three ingredients predict the unit order
ρ/r without computing it:
* ρ/r = min(4, 2^{v₂(4B)−s}) (§100);
* the square law (s = 0 iff (ℓ/p) = −1);
* the fourth-power laws of §101–§102.

This leaves ρ/r undetermined only when z is a fourth power and
8 | p ∓ 1. [unit_predict.py](unit_predict.py) compares the prediction with
a direct computation of ρ and r for twelve g and all p < 10⁶. There were
**825,099 determined cases and no exceptions**. The undetermined share is
12.5% per g, the expected ½ · ½ · ½. The §99 table was measured for
ℓ = 5 only; this tests the theory on the eleven other ℓ as well.

## 104 · The octic bit and p = c² + d² (measured, negative)

[Pre-registered](PREREG-104.md). For ℓ = 5 there are 5,447 split primes
p < 5·10⁶ with p ≡ 1 mod 32 and p ≡ 1 mod 5, where z is a fourth power
and 8 | B. Among them, the eighth-power bit showed no dependence on
(|c| mod 5, |d| mod 5, d mod 16) for p = c² + d²: all eight classes lie at
0.48–0.53 ([octic_cd.py](octic_cd.py)). A post hoc look at p = x² + 2y²,
by (|x| mod 5, |y| mod 5, y mod 8), was equally flat (0.47–0.54). The
representation-based rule that Q3 asked about was not found, so P174 is
vacuous. This does not exclude a rule in other variables.

## 105 · The undetermined unit orders follow the random model (measured)

[Pre-registered](PREREG-105.md). In the 117,253 cases that §103 left
undetermined (z a fourth power, v = v₂(4B) ≥ 3, twelve g, p < 10⁶), each
further square root of z was modelled as a fair coin. That predicts
ρ/r = 1 : 2 with probability ½ : ½ at v = 3, and P(1) = P(2) = 2^{−(v−2)}
for v ≥ 4. [unit_random.py](unit_random.py) gives χ² p-values of 0.97,
0.51, 0.97, 0.51 and 0.72 for v = 3, 4, 5, 6 and ≥ 7, and 0.95 pooled
(χ² = 3.39 on 9 dof). So the unit order is the deterministic 2-adic rule
of §100–§103 plus independent fair bits beyond the fourth power. This
explains, for example, the ≈ 1/6 : 1/6 : 2/3 split of §99. A fit is not a
proof that the bits are independent.

## 106 · ρ/r = gcd(ρ, 4), proved (Lean)

[Pre-registered](PREREG-106.md). [Phase106.lean](Phase106.lean) turns
the §100 identity from a checked derivation into a theorem:

* `pow_mul_eq_one_iff`: in any monoid, x^(m·k) = 1 iff
  orderOf x / gcd(orderOf x, m) ∣ k (for m > 0).
* `coll_iff_order`: for q : ℤ[i] →+* R into a field with q(i)² = −1 and
  q(g) ≠ 0, a collision at depth j exists iff ρ / gcd(ρ, 4) ∣ j, where
  ρ = orderOf(q(ḡ)/q(g)).
* `coll_least`: the least collision depth is ρ / gcd(ρ, 4). So the unit
  there has order gcd(ρ, 4).

Cyclicity is not needed. The four units are the fourth roots of unity in
a domain, which is Phase 94's `coll_iff_pow_four`. There were 2 failed
compiles, both on the arithmetic lemma. All three theorems use only the
standard axioms.

## 107 · How often the depth is maximal (prediction killed)

> **Correction (§118):** this question was already answered in §75, §77
> and §86. The "killed" prediction ignored the constant C_ℓ derived there.

[Pre-registered](PREREG-107.md). This is an Artin-type question (the
two-variable Artin problem of Moree–Stevenhagen is classical). From §106:
* when B is odd, the 2-part of r(p) is full;
* when B is even, it is full only if (ℓ/p) = −1;
* each odd prime q | B survives with probability 1 − 1/q.

That predicts a proportion ¾ · ∏_{q≥3}(1 − 1/(q(q−1))) = 0.56093 of
primes with r(p) = B. The exact part held: r(p) < B whenever B is even and
(ℓ/p) = 1 (P178, no exceptions). The density was **killed for ℓ = 5**:
0.57105 over 664,577 primes below 10⁷, +16.6 SE. The other eleven ℓ,
pooled below 10⁶, gave +1.67 SE.

## 108 · The correction: q = ℓ is entangled with the square law (held out)

> **Correction (§118):** the formula below is C_ℓ of §77, rediscovered. What
> is new here is only the additional held-out data.

Diagnosis (post hoc): the per-q rates were all 1/q. But ℓ | B forces
p ≡ ±1 mod ℓ, so (ℓ/p) = 1, which already rules out r = B when B is even.
So the q = ℓ factor must be removed from the B-even branch:

> D(ℓ) = A₃ · [½ + ¼ / (1 − 1/(ℓ(ℓ−1)))],  A₃ = 0.747912.

[Pre-registered](PREREG-108.md) on fresh data
([max_depth.py](max_depth.py)):

| sample | primes | observed | D(ℓ) | deviation | uncorrected |
|---|---|---|---|---|---|
| ℓ = 5, [10⁷, 3·10⁷) | 1,193,280 | 0.57120 | 0.57077 | +0.94 SE | +22.6 SE |
| ℓ = 13, p < 10⁷ | 664,577 | 0.56215 | 0.56214 | +0.01 SE | +1.99 SE |
| ℓ = 17, p < 10⁷ | 664,577 | 0.56150 | 0.56162 | −0.21 SE | +0.93 SE |

The corrected formula held in all three (P179). The discriminating
prediction P180, that ℓ = 13 would separate the formulas by more than
3 SE, **failed**: at ℓ = 13 the correction is 1/156 and the test was
underpowered. Only ℓ = 5 discriminates. The D(13) and D(17) values
written in the pre-registration were mis-computed by hand; the
pre-registered formula, which the script evaluates, was used for the test.
This remains a heuristic density, not a theorem; even the existence of
the density is unproved.

## 109 · The density branch by branch (held out)

[Pre-registered](PREREG-109.md). The §108 formula mixes two branches,
and a compensating entanglement could hide inside it. So each branch was
tested separately on fresh ranges ([max_depth.py](max_depth.py)):

| sample | B odd (pred. A₃ = 0.74791) | B even, (ℓ/p) = −1 | B even, (ℓ/p) = +1 |
|---|---|---|---|
| ℓ = 5, [3·10⁷, 6·10⁷) | 0.74780, −0.24 SE | 0.78715 vs 0.78728, −0.21 SE | 0 exceptions |
| ℓ = 13, [10⁷, 2·10⁷) | 0.74796, +0.07 SE | 0.75461 vs 0.75274, +1.69 SE | 0 exceptions |
| ℓ = 17, [10⁷, 2·10⁷) | 0.74791, +0.00 SE | 0.75210 vs 0.75067, +1.29 SE | 0 exceptions |

All branches are within 3 SE (P181, P182). The two small-ℓ B-even
branches are both high. That is not significant and not explained; it is
noted as a watch item (resolved as noise in §110). The total for ℓ = 5 over 1.70 million primes is
−0.07 SE from the corrected formula and +25.8 SE from the uncorrected one.

## 110 · The B-even excess was noise (held out)

[Pre-registered](PREREG-110.md). On [2·10⁷, 6·10⁷), with about 573,000
primes per branch, the B-even, (ℓ/p) = −1 branch is 0.75274 vs 0.75274
(+0.00 SE) for ℓ = 13 and 0.75120 vs 0.75067 (+0.92 SE) for ℓ = 17. So
§109's upward deviations do not persist. Not pre-registered here, but
noted: at this sample size (2.29 million primes per ℓ) the uncorrected
Artin-type constant is +3.72 SE (ℓ = 13) and +3.43 SE (ℓ = 17) off. The
corrected formula is −0.04… +1.32 SE off, so the separation that §108's
P180 failed to reach appears with more data.

## 111 · The average depth (prediction killed)

[Pre-registered](PREREG-111.md). This is a Stephens-type constant (the
average multiplicative order is classical). The model combines:
* the Artin local factors 1 − q/(q³ − 1) for odd q ≠ ℓ;
* the §108 entanglement for q = ℓ;
* the 2-adic rule of §106 with the random higher bits of §105, which have
  mean 3/7.

It predicted E[r/B] = 0.695992 for ℓ = 5. The observed mean was 0.697581
over 1,270,605 primes below 2·10⁷, **+4.89 SE**. ℓ = 13 held (+0.45 SE).

## 112 · The quartic bit is entangled with ℓ | B (held out)

Diagnosis (post hoc): ℓ | B means εp ≡ 1 mod ℓ, and 1 is a fourth power,
so by §101 z is a fourth power whenever ℓ | B and 8 | p − ε. The revised
model conditions the 2-adic bits on ℓ-divisibility: when ℓ ∤ B and
(ℓ/p) = 1, z is a fourth power with probability
((ℓ−1)/4 − 1)/((ℓ−1)/2 − 1), which is 0 for ℓ = 5.
[Pre-registered](PREREG-112.md) on data where no mean had been computed
([mean_depth.py](mean_depth.py)):

| sample | primes | mean r/B | §112 model | §111 model |
|---|---|---|---|---|
| ℓ = 5, [2·10⁷, 5·10⁷) | 1,730,527 | 0.697272 | 0.697202, +0.25 SE | 0.695992, +4.59 SE |
| ℓ = 17, p < 10⁷ | 664,577 | 0.691597 | 0.691652, −0.12 SE | 0.691552, +0.10 SE |
| ℓ = 29, p < 10⁷ | 664,577 | 0.691757 | 0.691323, +0.97 SE | 0.691289, +1.04 SE |

All three held (P185), and the ℓ = 5 sample rejects the §111 model
(P186). So the ray depth r(p) behaves like an Artin-type order with two
explicit entanglements: q = ℓ with the square law, and q = ℓ with the
quartic law. This is a heuristic fit, not a theorem.

## 113 · No cubic law (measured, negative)

> **Correction (§118):** this largely repeats the earlier finding that no
> congruence forces z to be a q-th power for q = 3, 7 or 11.

[Pre-registered](PREREG-113.md). At primes p < 2·10⁶ with 3 | B, the
rate at which z is a cube in G was tabulated by εp mod ℓ and by p mod 9
([cubic_bit.py](cubic_bit.py)). Every class for ℓ = 13 (about 6,200 primes
each) and ℓ = 5 (about 18,600 each) lies at 0.326–0.338. That includes
εp ≡ 1 mod 13, where 13 | B. There is no deterministic class, so P187 is
vacuous. A plausible reading, not tested: the quartic law exists because
ζ₄ = i lies in ℤ[i], and ζ₃ does not. So the odd-q bits carry no
entanglement of the §112 kind, consistent with the Artin factors fitting
there.

## 114 · The square law for every ℓ, proved (Lean)

> **Correction (§118):** this duplicates §78 (`gen_square_law_seven`,
> `gen_square_law_one`, with `split_square_iff`). Phase114.lean adds nothing
> beyond restating those theorems.

[Pre-registered](PREREG-114.md). Phase 74 proved the square law only for
g = 2+i. [Phase114.lean](Phase114.lean) proves it for every prime
ℓ ≡ 1 mod 4 and every g with gḡ = ℓ, with p ≠ ℓ:

* `square_law_inert` (p ≡ 7 mod 8): Coll g p ((p+1)/8) ↔ p is a square
  mod ℓ;
* `square_law_split` (p ≡ 1 mod 8): Coll g p ((p−1)/8) ↔ p is a square
  mod ℓ.

The inert case runs Phase 94's pattern with x^{p+1} = ℓ. The split case
works modulo π with Fermat, as in Phase 74. Both finish with Euler's
criterion and Mathlib's quadratic reciprocity. There were 2 failed
compiles (both in `square_law_inert`; the split case compiled first
time). Standard axioms only. The entanglements that §108 and §112 rely on
now rest on a proved square law for every ℓ. The quartic law still rests
on Gauss's reciprocity.

## 115 · The square law at every odd prime (Lean)

[Pre-registered](PREREG-115.md). §114 needed 8 | p ∓ 1 because it was
phrased as a collision at depth (p ∓ 1)/8. [Phase115.lean](Phase115.lean)
states squareness directly. For every prime ℓ ≡ 1 mod 4, every g with
gḡ = ℓ, and every odd prime p ≠ ℓ:

* `square_all_inert` (p ≡ 3 mod 4): ḡ^{(p+1)/2} ≡ g^{(p+1)/2} mod p iff p
  is a square mod ℓ;
* `square_all_split` (p ≡ 1 mod 4): ḡ^{(p−1)/2} ≡ g^{(p−1)/2} mod π iff p
  is a square mod ℓ.

So z is a square in its group exactly when (ℓ/p) = 1. This is the s = 0
rule that §103 and §107–§112 used at every p, including B odd. It compiled
first time, with 0 failed compiles and standard axioms only.

## 116 · Non-squares give unit order 4 (Lean)

[Pre-registered](PREREG-116.md). [Phase116.lean](Phase116.lean) joins
§106 and §115:

* `gcd_four_of_nonsquare`: in any monoid, if 4 ∣ n, zⁿ = 1 and
  z^{n/2} ≠ 1, then gcd(orderOf z, 4) = 4.
* `unit_four_inert` (p ≡ 3 mod 4, mod p) and `unit_four_split`
  (p ≡ 1 mod 4, mod π): if p is not a square mod ℓ, then z = ḡ·g⁻¹ has
  gcd(ρ, 4) = 4.

With `coll_least`, the first collision is at depth ρ/4 and the unit there
has order 4. This is the s = 0 row of the §99–§103 table, now a theorem
for every ℓ and g. The inverse is Mathlib's `Ring.inverse`, not a field
structure on ℤ[i]/p as the pre-registration said; this is a deviation in
method, not in content. There was 1 failed compile (a let-bound field
instance, and a gcd rewrite). Standard axioms only.

## 117 · The unit-order table, modulo the quartic bit (Lean)

[Pre-registered](PREREG-117.md). [Phase117.lean](Phase117.lean) proves,
for z in any monoid with z^{4B} = 1, the value of gcd(orderOf z, 4). By
§106 this is the order of the unit at the first collision.

| z | B odd | B even |
|---|---|---|
| not a square | 4 (§116) | 4 (§116) |
| square, not a fourth power | 2 (`gcd_two_of_square`) | 4 (`gcd_four_of_square_even`) |
| fourth power | 1 (`gcd_one_of_fourth`) | not determined |

With §115 (square ⟺ (ℓ/p) = 1), every deterministic rule of §103 is now a
theorem, except that "z is a fourth power" is a hypothesis. The quartic
law of §101–§102 supplies that bit on paper, via Gauss's quartic
reciprocity, which is not formalised. There were 2 failed compiles.
Standard axioms only.

## 118 · Correction: three recent phases duplicated earlier work

A reread of this README and of [RAY_DEPTH.md](RAY_DEPTH.md) found that
three of phases 99–117 repeat results already here. I designed them after
a context reset and did not search the earlier sections first.

* **§107–§108.** The maximal-depth density, with the q = ℓ / square-law
  entanglement, is §75's (29/19)·A and §77's
  C_ℓ = A·(1 + ℓ(ℓ−1)/(2(ℓ² − ℓ − 1))). This is algebraically the same
  as §108's A₃·[½ + ¼/(1 − 1/(ℓ(ℓ−1)))], since A₃ = 2A. So §107's
  "kill" was of a model the repository had already superseded, and §108
  is a rediscovery. §109–§110 stand as further held-out confirmations of
  C_ℓ, on ranges up to 6·10⁷.
* **§113.** The cube-bit test largely repeats the earlier finding that no
  congruence forces z to be a q-th power for q = 3, 7 or 11.
* **§114.** `square_law_inert` and `square_law_split` restate §78's
  `gen_square_law_seven` and `gen_square_law_one`; `split_square_iff`
  already converted between the two forms.

Checked against the archive and, as far as I can tell, not duplicated:
* §99–§106: the unit order, ρ/r = gcd(ρ, 4) and its Lean proof, the
  quartic law for 8 | p ∓ 1 and for B odd;
* §111–§112: the average depth and its quartic entanglement;
* §115–§117: the square law at every odd p, and the unit-order table in
  Lean.

Process change: before each new pre-registration, search README.md and
RAY_DEPTH.md for the quantity in question.

## 119 · Maximal depth for two ℓ at once (prediction held)

[Pre-registered](PREREG-119.md), after searching this README for any
earlier joint study (none). g₁ = 2+i and g₂ = 2+3i share B. Model:
* each odd q | B makes z₁ and z₂ q-th powers independently, costing
  (2q−1)/(q²(q−1));
* B even needs (5/p) = (13/p) = −1, which excludes 5 | B and 13 | B.

This gives D = ½F + ⅛F/(f(5)f(13)) = 0.37667. Below 2·10⁷, 479,001 of
1,270,604 primes have maximal depth for both: 0.37699, **+0.74 SE**
([joint_depth.py](joint_depth.py)). Treating the two ℓ as independent
(C₅·C₁₃ = 0.32086) is off by +130.6 SE. The shared B makes the two
depths strongly positively correlated, and the joint model accounts for
the correlation. This is multi-variable Artin-type territory, so no
novelty is claimed.

## 120 · The joint model on held-out pairs (held)

[Pre-registered](PREREG-120.md). The constants first written in the
pre-registration were mistyped. They were corrected in an amendment
committed before any run for these pairs.

| pair | primes < 2·10⁷ | both maximal | model | independence |
|---|---|---|---|---|
| 2+i, 1+4i (ℓ = 5, 17) | 1,270,604 | 0.37665 | 0.37624, +0.94 SE | 0.32056, +130 SE |
| 2+3i, 2+5i (ℓ = 13, 29) | 1,270,604 | 0.36986 | 0.36947, +0.91 SE | 0.31545, +127 SE |

Both held. All three joint runs (with §119) deviate upward, by +0.7 to
+0.9 SE. They share primes, so they are not independent tests, and this
is noted without interpretation.

Exploratory follow-up, not pre-registered: below 2·10⁷, primes with B odd
(p ≡ 3, 5 mod 8) make up 0.500124 rather than ½, a small class
imbalance of Chebyshev type. Using the observed class shares in place of
½ and ⅛ reduces the deviations to +0.51, +0.70 and +0.64 SE. The
imbalance accounts for about a quarter SE of each run; the rest is within
noise.

## 121 · The inert quartic reduction at every inert prime (Lean)

[Pre-registered](PREREG-121.md), after checking that only Phase 94's
p ≡ 15 mod 16 version existed. [Phase121.lean](Phase121.lean),
`quartic_inert_all`: for every prime p ≡ 3 mod 4 with p ≠ ℓ, and z = ḡ·g⁻¹
mod p,

> z^{(p+1)/4} = 1 ⟺ g^{(p²−1)/4} = 1 in ℤ[i]/p.

So at every inert prime, including p ≡ 7 mod 16 and B odd, the
fourth-power bit that §117 takes as a hypothesis is exactly the quartic
character of g in F_{p²}. Quartic reciprocity, which would evaluate that
character through p mod ℓ, remains the one unformalised step. There was 1
failed compile. Standard axioms only.

## 122 · The split quartic reduction at every split prime (Lean)

[Pre-registered](PREREG-122.md), after checking that only Phase 95's
p ≡ 1 mod 16 collision form existed. [Phase122.lean](Phase122.lean),
`quartic_split_all`: for every prime p = ππ̄ with p ≠ ℓ and B = (p−1)/4,
modulo π,

> z^B = 1 ⟺ g^{2B} = ℓ^B,

that is, (g mod π / p)₂ = (ℓ/p)₄. This is the §92 reduction, checked
numerically there, now proved for every split prime. With §121, the
fourth-power bit is reduced to a quadratic or quartic character at every
odd p ≠ ℓ. Evaluating those characters through p mod ℓ is quartic
reciprocity, still unformalised. It compiled first time, with standard
axioms only.

## 123 · A cubic law in ℤ[ω] (held)

[Pre-registered](PREREG-123.md). §113 found no cubic law for z = ḡ/g in
ℤ[i] and suggested, untested, that the reason is ζ₃ ∉ ℤ[i]. In the
Eisenstein integers ℤ[ω], which contain ζ₃, the analogue of the quartic
law appears. [eisenstein_cubic.py](eisenstein_cubic.py), five g with
ℓ = 7 to 37 and p < 2·10⁶:

* whenever 9 | p − ε, z is a cube iff εp is a cube mod ℓ: 0 exceptions in
  about 49,600 primes per g;
* control: the fourth-power bit (i ∉ ℤ[ω]) has every class rate of εp mod
  ℓ in [0.483, 0.513], so no law.

## 124 · The cubic unit law, held out (held)

[Pre-registered](PREREG-124.md). Reading §123's tables (post hoc) gave an
exact formula for the cube root of unity z^{(p−ε)/3} = ω^j, which was then
tested on new g and new primes. Write g = ω^m·g₀ with g₀ ≡ ±1 mod 3,
w ≡ ω mod g in F_ℓ, and (εp)^{(ℓ−1)/3} ≡ w^k. Then

> j ≡ m·(p−ε)/3 − ε·k mod 3.

[eisenstein_law.py](eisenstein_law.py), twelve new g (ℓ = 43 to 97, all
three values of m), 2·10⁶ < p < 10⁷: 6,187,752 cases, 0 exceptions.

This is the behaviour cubic reciprocity predicts for the character of ḡ/g,
so I claim no novelty. It confirms §113's explanation: the law appears
exactly when the root of unity lies in the ring.

## 125 · Maximal depth in ℤ[ω] (held)

[Pre-registered](PREREG-125.md). The Eisenstein analogue of C_ℓ: how often
z = ḡ/g generates G/μ₆ modulo p. The model
([eisenstein_model.py](eisenstein_model.py)) was derived before any ℤ[ω]
depth data. It has an obstruction at 2 from the square law, at 3 from the
cubic law (§123), at ℓ with probability 1/ℓ, and Artin factors at every
q ≥ 5, with the 2, 3 and ℓ events averaged exactly over p mod 36ℓ. The same
recipe reproduces the ℤ[i] constant C_ℓ to six digits.
[eisenstein_depth.py](eisenstein_depth.py), 1,270,603 primes below 2·10⁷:

| g | ℓ | maximal | model | unentangled |
|---|---|---|---|---|
| 3+ω | 7 | 0.605775 | 0.605626, +0.34 SE | 0.598329, +17.2 SE |
| 4+ω | 13 | 0.600399 | 0.600259, +0.32 SE | +4.8 SE |
| 5+2ω | 19 | 0.599506 | 0.599207, +0.69 SE | +2.7 SE |
| 7+3ω | 37 | 0.598535 | 0.598554, −0.04 SE | +0.5 SE |

So the cubic law enters the density just as the quartic law does in ℤ[i].
One deviation: a smoke test on p < 2·10⁵ for 3+ω ran before the full run.
It is inside the registered range and is reported in the pre-registration.
This is a heuristic Artin-type model fitted to nothing, not a theorem, and
such constants are classical in form, so no novelty is claimed.

## 126 · A third ring: ℤ[√−2] (held)

[Pre-registered](PREREG-126.md). ℤ[√−2] has units ±1 only, so the
principle of §123–§125 predicts a square law and nothing more. The a-priori
model ([eisenstein_model2.py](eisenstein_model2.py)) entangles only the
square law with ℓ. [sqrt2_depth.py](sqrt2_depth.py), about 1,270,604
primes below 2·10⁷:

| g | ℓ | maximal | model | unentangled |
|---|---|---|---|---|
| 1+√−2 | 3 | 0.598409 | 0.598329, +0.18 SE | +86.2 SE |
| 3+√−2 | 11 | 0.562956 | 0.562649, +0.70 SE | +4.6 SE |
| 3+2√−2 | 17 | 0.561893 | 0.561624, +0.61 SE | — |
| 1+3√−2 | 19 | 0.561425 | 0.561482, −0.13 SE | — |
| 3+4√−2 | 41 | 0.561295 | 0.561048, +0.56 SE | — |

Control: with no cube root of unity in the ring, the cube bit has rate
between 0.325 and 0.342 in every class of p mod 3ℓ, for ℓ = 11, 17, 19, 41.
So there is no cubic law. Across ℤ[i], ℤ[ω] and ℤ[√−2], a power law
appears exactly for the roots of unity the ring contains, and the density
follows once those laws are entangled. This is the pattern Chebotarev and
power reciprocity predict, not a new theorem.

## 127 · Lucas–Wieferich primes in ℤ[ω] and ℤ[√−2] (held)

[Pre-registered](PREREG-127.md). The ℤ[i] searches (§80–§98) fit the 1/p
heuristic. [lw_rings.c](lw_rings.c) tests z^{p−ε} ≡ 1 mod p² directly in
the other two rings. It was validated outside the registered range, against
Python and with a mod-p positive control. Twenty g, 5 ≤ p < 10⁸
(5,761,452 primes each):

| ring | found | λ | 99% interval |
|---|---|---|---|
| ℤ[ω], ten g (ℓ = 7 … 79) | 18 | 23.0 | [12, 36] |
| ℤ[√−2], ten g (ℓ = 3 … 83) | 20 | 23.11 | [12, 36] |
| total | 38 | 46.11 | [30, 65] |

All 38 were rechecked by an independent Python computation. The largest
are 48453023 (5+3√−2), 5963449 (6+ω) and 648841 (9+4ω); the full list is
[lw_rings_1e8.txt](lw_rings_1e8.txt). The count is somewhat low (38 against
46, about −1.2 σ), as in ℤ[i] (27 against 30.4). That is within noise, and
noted without interpretation. The heuristic predicts infinitely many in
each ring; nothing here proves it.

## 128 · Mean depth in ℤ[ω] and ℤ[√−2] (held)

[Pre-registered](PREREG-128.md). A parameter-free model
([ring_mean.py](ring_mean.py)) in place of §112's infinite products. For
each prime, z is taken uniform in G, conditioned only on the known laws
(the square law, plus the cubic law in ℤ[ω]). The expected r/m is computed
exactly from the factorisation of n and averaged over the actual primes.
1,270,603 primes below 2·10⁷:

| g | ℓ | observed | conditional | unconditional |
|---|---|---|---|---|
| 3+ω | 7 | 0.725916 | 0.725978, −0.19 SE | +14.7 SE |
| 4+ω | 13 | 0.722677 | 0.722731, −0.17 SE | +4.5 SE |
| 7+3ω | 37 | 0.721371 | 0.721540, −0.53 SE | +0.3 SE |
| 1+√−2 | 3 | 0.693782 | 0.693742, +0.12 SE | +49.5 SE |
| 3+√−2 | 11 | 0.678110 | 0.677898, +0.63 SE | +3.9 SE |
| 3+2√−2 | 17 | 0.677371 | 0.677311, +0.18 SE | +1.7 SE |

So once the power laws the ring's roots of unity allow are imposed, the
rest of z behaves as a uniform random element. That includes the
fourth-power bit in ℤ[√−2] and any ℓ-power bit, for which the model assumes
no law. This is a heuristic fit, not a proof of the mean's existence.

## 129 · The full index distribution (held)

[Pre-registered](PREREG-129.md). Under the §128 model (z uniform given
the laws) every prime has an exact distribution of the index m/r.
[ring_index.py](ring_index.py) sums these distributions and compares them
with the observed counts, 7 ≤ p < 2·10⁷:

| index | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9+ |
|---|---|---|---|---|---|---|---|---|---|
| 3+ω, model | 769815 | 187591 | 82445 | 46854 | 38895 | 18557 | 9078 | 11713 | 105656 |
| 3+ω, observed | 769700 | 187593 | 82513 | 46911 | 38751 | 18592 | 9158 | 11767 | 105618 |
| 1+√−2, model | 760386 | 94968 | 84498 | 71232 | 38428 | 42206 | 18183 | 17800 | 142902 |
| 1+√−2, observed | 760340 | 95234 | 84457 | 71071 | 38448 | 42303 | 18184 | 17685 | 142882 |

χ² (8 df): 1.72 (p = 0.988) and 2.11 (p = 0.978). The unconditional model
gives χ² = 5,445 and 50,072. Index 7 for 3+ω is halved (9,078 rather than
18,154) because 7 | n forces εp ≡ 1 mod 7, which makes z a square and a cube.
The model captures that without a fitted parameter. These are the same
primes as §125 and §128, so the test is not independent of them. The
ℤ[√−2] run was repeated once after a shell redirect overwrote its first
output; the analysis was unchanged.

## 130 · The inert square law in every ℤ[√d] (Lean)

[Pre-registered](PREREG-130.md). [Phase130.lean](Phase130.lean) works in
any commutative ring A of characteristic p, with any ring hom
φ : ℤ[√d] → A.

* `frob_star`: if (d mod p)^{(p−1)/2} = −1, then φ(x̄) = φ(x)^p. Frobenius
  is conjugation at every inert prime, for every d.
* `square_law_inert_sqrtd`: for g·ḡ = ℓ ∈ ℤ with φ(g) a unit,
  (φ(ḡ)/φ(g))^{(p+1)/2} = φ(ℓ)^{(p−1)/2}, the image of (ℓ/p).

So the square law used in §126–§129 for ℤ[√−2] is now proved at inert
primes, and the same holds for ℤ[√−5] and other rings of class number > 1
(for principal g). The split case and ℤ[ω], which is not of the form
ℤ[√d], are not covered. There were 3 failed compiles, and only the
standard axioms are used.

## 131 · The split square law in every ℤ[√d] (Lean)

[Pre-registered](PREREG-131.md). [Phase131.lean](Phase131.lean):

* `frob_trivial`: if (d mod p)^{(p−1)/2} = 1, every ring hom φ from ℤ[√d]
  to a ring of characteristic p satisfies φ(x)^p = φ(x).
* `square_law_split_sqrtd`: for g·ḡ = ℓ ∈ ℤ with φ(ℓ) a unit,
  (φ(ḡ)/φ(g))^{(p−1)/2} = φ(ℓ)^{(p−1)/2}.

With §130 the square law now holds in Lean at every odd prime p ∤ dℓ, for
every d and any target ring of characteristic p (ℤ[√d]/p itself, or a
residue field). The proof needs no factorisation of p and no class-number
assumption. ℤ[ω] is not covered. There were 2 failed compiles, and only the
standard axioms are used.

## 132 · The square law for ℤ[ω] via ℤ[√−3] (Lean)

[Pre-registered](PREREG-132.md). For g = a + bω, the element
h = 2g = (2a − b) + b√−3 lies in ℤ[√−3], with h̄/h = ḡ/g and h·h̄ = 4ℓ.
[Phase132.lean](Phase132.lean) proves `four_mul_pow` ((4ℓ)^{(p−1)/2} =
ℓ^{(p−1)/2} in characteristic p), then `square_law_eisenstein_split` and
`square_law_eisenstein_inert` from §130–§131 with d = −3. So the square law
used for ℤ[ω] in §123–§129 is proved, up to the identification
h = 2g. That identification is stated, not formalised, and was checked
numerically for all |a|, |b| ≤ 20. There was 1 failed compile, and only
the standard axioms are used.

## 133 · Depth modulo units in ℤ[√2] (held)

[Pre-registered](PREREG-133.md). This is a first look at a ring with
infinitely many units, which §20 and §24 left untreated. In ℤ[√2] the
depth of z = ḡ/g is taken modulo the image H_p = ⟨−1, ε²⟩ of the
norm-one units (ε = 1+√2). Because G is cyclic, |H_p| = lcm(2, ord ε²) is
computed exactly at each prime. The per-prime model of §128 carries over
unchanged: z is uniform given the square law (§131, d = 2), pushed to
G/H_p. [real_depth.py](real_depth.py), 664,577 primes below 10⁷:

| g | N(g) | mean r/m | vs model | maximal | vs model |
|---|---|---|---|---|---|
| 3+√2 | 7 | 0.883510 | +0.41 SE | 0.814437 | +0.02 SE |
| 5+2√2 | 17 | 0.883476 | +1.23 SE | 0.814297 | +0.81 SE |
| 5+√2 | 23 | 0.883361 | +0.35 SE | 0.814279 | +0.14 SE |
| 7+3√2 | 31 | 0.883062 | −0.53 SE | 0.813879 | −0.60 SE |
| 7+2√2 | 41 | 0.883406 | +0.54 SE | 0.814259 | +0.20 SE |

All ten comparisons are within 1.23 SE. As registered, this does not test
the square law: without it the model moves by at most about 1 SE. What it
does show is that z behaves independently of the unit group. Once H_p is
computed, nothing else about ε is needed. The maximal-depth share, about
0.814, is much higher than in the imaginary rings, because the unit image
absorbs most of G. Whether an averaged constant exists (it would couple
to Artin's problem for ε) is not addressed.

**Summary of §139–§190.** [EISENSTEIN.md](EISENSTEIN.md) collects the
Eisenstein-discriminant thread.

**Summary of §121–§136.** [RINGS.md](RINGS.md) collects the five-ring
picture in one place: the roots-of-unity principle, what is proved in Lean,
the per-prime model and its tests, and what remains open.

## 134 · A closed-form constant for ℤ[√2] (held)

[Pre-registered](PREREG-134.md). The derivation:

* **Inert p.** N(ε) = −1 forces ε² to be a non-square in G, so the unit
  image absorbs the 2-part.
* **Split p.** ε² is a square in G. The 2-part of G/H_p is nontrivial
  exactly when p ≡ 1 mod 8, and then the square law obstructs exactly when
  (N(g)/p) = 1.
* **Odd q.** Artin–Kummer factors 1 − 1/(q²(q−1)), entangled with the
  2-part at q = ℓ.

This gives C(N) in closed form ([real_constant.py](real_constant.py)).
Away from ℓ it is (7/8)·∏_{q odd}(1 − 1/(q²(q−1))) = 0.813752. Tested on
six new g over 10⁷ ≤ p < 4·10⁷ (1,769,075 primes each):

| g | N | maximal share | C(N) | deviation |
|---|---|---|---|---|
| 1+2√2 | −7 | 0.814350 | 0.814148 | +0.69 SE |
| 1+3√2 | −17 | 0.813868 | 0.813777 | +0.31 SE |
| 9+2√2 | 73 | 0.813768 | 0.813752 | +0.05 SE |
| 11+4√2 | 89 | 0.813916 | 0.813752 | +0.56 SE |
| 11+3√2 | 103 | 0.813712 | 0.813752 | −0.14 SE |
| 13+4√2 | 137 | 0.813721 | 0.813752 | −0.11 SE |

The exact step held with no exceptions: 2 | [G : H_p] iff p ≡ 1 mod 8, at
every one of the 1,769,075 primes, for each g. The ℓ-entanglement (about
1.4 SE at ℓ = 7) is too small to resolve here. The constant rests on
Artin-type independence, which is heuristic (unconditional results of this
kind need GRH). It is of a classical kind, so no novelty is claimed.

## 135 · The unit's square class in ℤ[√d] (Lean)

[Pre-registered](PREREG-135.md). [Phase135.lean](Phase135.lean):

* `pow_succ_norm_inert`: at an inert prime, φ(x)^{p+1} = φ(x·x̄).
* `unit_sq_inert`: if x·x̄ = −1, then (φ(x)²)^{(p+1)/2} = −1, so ε² is a
  non-square in the norm-one group.
* `unit_sq_split`: at a split prime, (φ(x)²)^{(p−1)/2} = 1 for φ(x) a unit.

This is the exact step of §134, the part that yields the factor 7/8, now
proved for every d and every unit of norm −1 (ε = 1+√2 in particular).
The rest of that step, that 2 | [G : H_p] exactly when p ≡ 1 mod 8, still
uses the 2-adic valuation of p − 1 and is not formalised. It compiled
first time, with standard axioms only.

## 136 · ℤ[√3]: a unit of norm +1 (held)

[Pre-registered](PREREG-136.md). In ℤ[√3], ε = 2+√3 = (1+√3)²/2 has norm
+1, so its square class in G depends on (2/p): ε is a square iff
(2/p) = −1 at inert p and (2/p) = +1 at split p. With 4 | n, the 2-part
of G/⟨−1, ε⟩ is nontrivial iff p ≡ 1 or 19 mod 24, not ℤ[√2]'s
p ≡ 1 mod 8. Both rules have density 1/4, and the 3-part averages out
across the two classes. So the predicted constant away from ℓ is again
0.813752 ([real_constant3.py](real_constant3.py),
[real_depth_d.py](real_depth_d.py)). Six new g, 10⁷ ≤ p < 4·10⁷
(1,769,075 primes each):

| g | N | maximal share | C(N) | deviation |
|---|---|---|---|---|
| 4+√3 | 13 | 0.813933 | 0.813809 | +0.42 SE |
| 7+2√3 | 37 | 0.813845 | 0.813754 | +0.31 SE |
| 1+2√3 | −11 | 0.813804 | 0.813746 | +0.20 SE |
| 2+3√3 | −23 | 0.813936 | 0.813751 | +0.63 SE |
| 8+√3 | 61 | 0.813928 | 0.813752 | +0.60 SE |
| 10+3√3 | 73 | 0.813712 | 0.813752 | −0.14 SE |

The exact rule, 2 | [G : H_p] iff p ≡ 1 or 19 mod 24, held at every prime
for all six g. So ℤ[√2] and ℤ[√3] reach the same constant by different
2-adic routes, and the cube bit of ε shows no bias even though
ζ₃ ∈ Q(√3, i). The constant is heuristic (Artin-type), so no novelty is
claimed.

## 137 · Is the 2-factor universal? (held)

[Pre-registered](PREREG-137.md). The factor 7/8 of §134 and §136 comes
from the density of primes with 2 | [G : ⟨−1, u⟩], where u is the norm-one
unit generator. This depends on units only. [unit_two_density.py](unit_two_density.py)
finds the fundamental unit of ℤ[√d] from Pell's equation and measures that
density for every squarefree 2 ≤ d ≤ 50 (30 rings, p < 10⁶). All 30 are
within 1.16 SE of 1/4, with both unit norms represented. So, conjecturally,
the 2-factor is 7/8 in every ℤ[√d] tested, reached by d-dependent congruence
rules (p ≡ 1 mod 8 for d = 2, p ≡ 1, 19 mod 24 for d = 3).

Exploratory, not pre-registered: all 30 deviations were negative. At
p < 10⁷ ([unit_two_density_1e7.txt](unit_two_density_1e7.txt)) the mean
density is 0.249717, with 28 of 30 below 1/4. That offset matches the
Chebyshev deficit of p ≡ 1 mod 8 below 10⁷ (share 0.24975), and it shrank
about 3-fold from 10⁶. So it reads as prime-race bias in the square classes,
not a departure from 1/4. Nothing here is proved, and d > 50 is untested.

## 138 · Why the 2-density is 1/4 (Lean, plus a paper argument)

[Pre-registered](PREREG-138.md). A norm-one unit is itself a ratio
ū = (1+ū)/(1+u) (Hilbert 90). So the square law, with g = 1+u and
ℓ = N(1+u) = 2 + tr u, decides its square class:

> ū^{(p∓1)/2} = ((2 + tr u)/p)

([Phase138.lean](Phase138.lean): `unit_sq_class_split`,
`unit_sq_class_inert`; it compiled first time, with standard axioms only).
Numerically, [unit_sq_class.py](unit_sq_class.py) finds 0 exceptions in
2,354,860 cases (squarefree d ≤ 50, p < 10⁶).

That makes the §137 event "(−d/p) = 1 and ((2 + tr u)/p) = 1", since
4 | p − (d/p) iff (−d/p) = 1. For the generator u, 2 + tr u is never a
square. If 2 + tr u = s², then η = (1+u)/s is an integral unit of norm 1
with η² = u. Either η ∈ ℤ[√d], contradicting minimality, or η has odd
half-integer coordinates, and then η² ∉ ℤ[√d]. The product −d(2 + tr u) is
negative. So the two characters are independent and nontrivial, and
Dirichlet's theorem gives density exactly 1/4 for every non-square d. This
settles the §137 conjecture. The density step and the minimality argument
are on paper, not in Lean. For ε = 2+√3 the formula gives (6/p), and for
ε² = 3+2√2 it gives (8/p) = (2/p), recovering the rules of §134 and §136.

## 139 · The unit at higher powers (one prediction failed)

[Pre-registered](PREREG-139.md). For the 30 rings of §137 (p < 2·10⁶,
[unit_higher.py](unit_higher.py), [unit_higher_2e6.txt](unit_higher_2e6.txt)):

* **Fourth-power bit held.** Given that u is a square and 4 | n, u is a
  fourth power with share 1/2 (all 30 d within 1.06 SE).
* **Cube bit failed for d = 5, 13, 21, 29.** There u is a cube at every prime
  with 3 | n (share 1.0000, +386 SE). The other 26 d are within 1.17 SE of
  1/3.

The explanation is classical. For these d, the maximal order has a unit
η = (a + b√d)/2 with a, b odd, and the unit of ℤ[√d] is ε = ±η³ (e.g.
((1+√5)/2)³ = 2+√5). Since p is odd, ℤ[√d]/p = O_K/p, so η lies in G and u
is a cube there. The unit index [O_K^× : ℤ[√d]^×] is 3. d = 37 ≡ 5 mod 8 is
not an exception: 6+√37 already has index 1. So the Artin–Kummer 3-factor
used in §134–§136 holds only for unit index 1. It was correct there, since
d = 2, 3 have index 1.

## 140 · The cube rule is the unit index (held, on new d)

[Pre-registered](PREREG-140.md) after §139, on d not yet examined.
[unit_index.py](unit_index.py) decides the index exactly from ε alone, by
checking ε = ±η³ in exact integer arithmetic. It reproduces {5, 13, 21, 29}
on d ≤ 50. For 51 ≤ d ≤ 200 it lists 13 index-3 d: 53, 61, 69, 77, 85, 93,
109, 133, 149, 157, 165, 173, 181. At p < 2·10⁵
([unit_higher_d51_200.txt](unit_higher_d51_200.txt)), all 13 have cube
share exactly 1. All 78 other squarefree d in [51, 200] are within 1.6 SE of
1/3, with none above 0.5. The rule is classical (the index of ℤ[√d]^× in
O_K^× for d ≡ 5 mod 8). What the test adds is that the Kummer factor at 3
depends on it, and nothing else showed up.

## 141 · The depth constant when the unit index is 3 (held)

[Pre-registered](PREREG-141.md). In ℤ[√5] the unit u = ε² = 9+4√5 is a
cube whenever 3 | n (§139–§140). So the q = 3 factor of the closed-form
constant is 1 − [3|n]/3 instead of 1 − [3|n]/9, and the constant drops from
about 0.815 to 0.719. The ramified prime 5 is correlated with the §138
2-rule, so all small parts are averaged exactly over p mod 120ℓ
([real_constant5.py](real_constant5.py)). Six new g, 10⁷ ≤ p < 4·10⁷
(1,769,075 primes each):

| g | N | maximal share | C (index 3) | deviation | generic C |
|---|---|---|---|---|---|
| 4+√5 | 11 | 0.719401 | 0.719136 | +0.78 SE | −283 SE |
| 6+√5 | 31 | 0.719301 | 0.719056 | +0.73 SE | −283 SE |
| 2+3√5 | −41 | 0.718979 | 0.719054 | −0.22 SE | −284 SE |
| 1+2√5 | −19 | 0.719313 | 0.719068 | +0.73 SE | −283 SE |
| 7+2√5 | 29 | 0.719428 | 0.719057 | +1.10 SE | −283 SE |
| 8+√5 | 59 | 0.719032 | 0.719053 | −0.06 SE | −284 SE |

Both exact rules held at every prime for all six g: 2 | m iff
(−5/p) = (20/p) = 1 (the §138 rule, now checked for any D in
[real_depth_d.py](real_depth_d.py)), and 3 | n ⇒ 3 | m. The unit index
enters the Artin constant as a factor of (1 − 1/6)/(1 − 1/18) ≈ 0.882. This
is the expected Kummer correction, so no novelty is claimed. The test is that
it is the only correction needed.

## 142 · Wieferich primes for real quadratic units (held)

[Pre-registered](PREREG-142.md). [lw_units.c](lw_units.c) searches primes
5 ≤ p < 4·10⁹ with u^{p−(d/p)} ≡ 1 mod p², for the norm-one unit u of each
of the 30 rings ℤ[√d], squarefree d ≤ 50 (189,961,809 primes per ring; all
hits are in [lw_units_4e9.txt](lw_units_4e9.txt)).

* **Controls held.** d = 2 gives exactly 13, 31, 1546463, the Pell–Wieferich
  primes ([OEIS A238736](https://oeis.org/A238736): none else below 10¹⁰).
  d = 5 gives none (Wall–Sun–Sun primes, none known). A mod-p run prints
  every prime.
* **Count held.** There are 64 hits against λ = Σ 1/p = 73.0 (99% interval
  52–96, P(X ≤ 64) = 0.16). Per-ring dispersion is χ²₂₉ = 27.6, p = 0.54.
* Examples: d = 3 gives 103 and 2297860813; d = 14 gives 6707879,
  93140353, 1498255181; d = 7 gives only 1347680707.

Exploratory, not registered: the four index-3 rings (d = 5, 13, 21, 29)
have 3 hits against λ = 9.64 (P(X ≤ 3) = 0.013). This is a post-hoc subset,
and the heuristic gives no mechanism, since O_K/p² = ℤ[√d]/p² for odd p.
Phase 143 tests it on the 13 new index-3 rings, and §144 retires it. The 1/p heuristic and these
searches are classical in kind, so no novelty is claimed for the method.
Lists for the other d were not checked against the literature.

## 143 · Index-3 rings and unit-Wieferich primes (inconclusive)

[Pre-registered](PREREG-143.md). The 13 index-3 rings with 51 ≤ d ≤ 200
have 20 hits below 4·10⁹ against λ = 31.69 (P(X ≤ 20) = 0.018). That falls
between the pre-registered thresholds of 0.01 and 0.05. The 13 index-1
controls (d ≡ 5 mod 8) also fell short: 24 against 32.54, P = 0.074. All
hits are in [lw_units143_4e9.txt](lw_units143_4e9.txt). Pooled over §142–§143
there are 108 against 137.3, concentrated below 10⁶. So the pattern looked
like a shortfall of the 1/p heuristic in general, not an index-3 effect.

## 144 · The 1/p heuristic holds (held; the §143 shortfall retired)

[Pre-registered](PREREG-144.md). 1,767 fresh rings (squarefree
51 ≤ d ≤ 3000, not used in §143), p < 10⁶
([unit_wieferich_many.py](unit_wieferich_many.py),
[unit_wieferich_1e6.txt](unit_wieferich_1e6.txt)): 3,415 hits against
λ = 3,486.7, ratio 0.979 (−1.22 SE). By band, not pre-registered: [5, 10²)
−0.55 SE, [10², 10⁴) −0.36 SE, [10⁴, 10⁶) −1.40 SE. Split p −0.64 SE, inert
p −1.07 SE. The shortfall in §142–§143 was chance, together with selecting a
subset after seeing the data. The index-3 observation of §142 is retired
with it.

## 145 · The index-3 cube rule in Lean (proof)

[Pre-registered](PREREG-145.md). Stated without half-integers: take x ∈ ℤ[√d]
with x·x̄ = 4σ, σ^k = 1 and x^{3k} = 8^k·u, so that u = η^{3k} for η = x/2.
If 3 | p ∓ 1, then φ(u)^{(p∓1)/3} = 1 ([Phase145.lean](Phase145.lean):
`cube_index_inert`, `cube_index_split`; standard axioms, 2 failed compiles
within a budget of 6). The inert case uses φ(x)^{p+1} = 4σ and
2^{p+1} = 4. The split case uses φ(x)^{p−1} = 1 and 2^{p−1} = 1.
[cube_witness.py](cube_witness.py) gives explicit witnesses (x, σ, k) for
all 17 index-3 d ≤ 200. For example, d = 5: x = 1+√5, σ = −1, k = 2; d = 21:
x = 5+√21, σ = 1, k = 1. So the exact rule used in §140–§141 is now a
theorem for each of those rings.

## 146 · Eisenstein discriminants: an independent check (held)

[Pre-registered](PREREG-146.md). For squarefree d ≡ 5 mod 8, unit index 1
holds exactly when d is an Eisenstein discriminant: ε_d ≡ 1 mod 2O_K, i.e.
x² − dy² = 4 has no odd solution. Stevenhagen conjectured the proportion is
1/3. Breuer and Punch ([arXiv:2507.06579](https://arxiv.org/abs/2507.06579);
source-reported, computed to 10¹¹) fit 1/3 − 0.201/d^{1/6}, a secondary term
of order x^{5/6}. [eisenstein_disc.py](eisenstein_disc.py) computes ε_d
exactly, checks its norm, and agrees with the §140 method on d ≤ 2000. On the
held-out range 10⁴ < d ≤ 3·10⁶ (302,943 d;
[eisenstein_disc_3e6.txt](eisenstein_disc_3e6.txt)):

| d | count | Eisenstein | share | vs 1/3 − 0.201/d^{1/6} | vs flat 1/3 |
|---|---|---|---|---|---|
| 5 digits | 9,118 | 2,674 | 0.2933 | −1.36 SE | −8.35 SE |
| 6 digits | 91,188 | 28,102 | 0.3082 | −1.49 SE | −16.42 SE |
| 7 digits (≤ 3·10⁶) | 202,637 | 63,597 | 0.3138 | −1.38 SE | −19 SE |

Both predictions held. The secondary term is visible at this scale, and
flat 1/3 is rejected by about 25 SE pooled. Exploratory: all bins fall
slightly below the formula (pooled −2.2 SE). Fitting the coefficient here
gives 0.220 ± 0.009 instead of 0.201, which is plausible from the
O(x^{2/3}) terms at small d. Of the three units ℤ[√d] can miss, this
confirms the 2/3 majority that gave §139 its surprise.

## 147 · Which coefficient, 0.201 or 0.220? (inconclusive)

[Pre-registered](PREREG-147.md). On the held-out range 3·10⁶ < d ≤ 2·10⁷
(1,722,467 squarefree d ≡ 5 mod 8, 549,406 Eisenstein; counts in
[eisenstein_disc_2e7.txt](eisenstein_disc_2e7.txt)), the pooled count is
−1.94 SE from 1/3 − 0.201/d^{1/6} (P245 held) and +1.70 SE from the §146
fit 0.220. Both are within 3 SE, so P246 is inconclusive, as registered. The
coefficient fitted on this range alone is 0.211 ± 0.005, between the two.
Together with §146 (0.220 ± 0.009 on smaller d), the effective coefficient
drifts toward Breuer–Punch's value as d grows. That is what a further
lower-order term would produce. No claim beyond that is made.

## 148 · The Eisenstein coefficient at d ≤ 2·10⁸ (the §146 drift retired)

[Pre-registered](PREREG-148.md). [eisenstein_fast.c](eisenstein_fast.c) uses
(2h − k)² − dk² = ±2·Q_{n+1}. The fundamental unit is reached when Q = 2
again, so only k mod 2 is needed (d is Eisenstein iff k is even). It agrees
per d with the exact script on d ≤ 2·10⁵ and reproduces every §146–§147
count. On the held-out 2·10⁷ < d ≤ 2·10⁸ (18,237,827 d, 5,901,042 Eisenstein;
[eisenstein_fast_2e8.txt](eisenstein_fast_2e8.txt)):

* −2.89 SE from 1/3 − 0.201/d^{1/6} (P247 held, narrowly) and +5.27 SE from
  0.220. So P248 retires the §146 coefficient as a small-d effect.
* Fitted coefficient 0.2077 ± 0.0023. Across the three ranges it has gone
  0.220 ± 0.009 (d ≤ 3·10⁶), 0.211 ± 0.005 (≤ 2·10⁷), 0.208 ± 0.002
  (≤ 2·10⁸), decreasing toward Breuer–Punch's 0.201 (fit to 10¹¹). The four
  sub-bins give 0.207, 0.205, 0.205, 0.215, each ± 0.005.

A single d^{−1/6} term is not the whole story at these sizes. This matches
the O(x^{2/3+ε}) error in the Bhargava–Shankar–Taniguchi–Thorner–Tsimmerman
count that Breuer–Punch cite (source-reported). No novelty is claimed.

## 149 · Eisenstein primes (held)

[Pre-registered](PREREG-149.md). Breuer–Punch fit primes p ≡ 5 mod 8
separately: 1/3 − 0.148/p^{1/6} (§3.2 eq. (6), source-reported). On the
held-out primes 10⁶ < p ≤ 2·10⁸ (2,750,174 primes, 896,262 Eisenstein,
share 0.3259; [eisenstein_primes_2e8.txt](eisenstein_primes_2e8.txt),
`eisenstein_fast.c --primes`):

* −0.27 SE from the prime formula (P249 held).
* The squarefree coefficient 0.201 is rejected by +9.1 SE (P250 held), and
  flat 1/3 by −26 SE.
* Fitted coefficient 0.1495 ± 0.0057. The four bins give 0.146, 0.150,
  0.147, 0.159.

Unlike §148, the single-term fit already holds at these sizes for primes.
The prime share is closer to 1/3 than the squarefree share. A heuristic
reading is that composite d carry larger 3-parts of the class group, but
that was not tested here. This is a replication, so no novelty is claimed.

## 150 · The Eisenstein share by number of prime factors (one prediction failed)

[Pre-registered](PREREG-150.md). Held-out squarefree d ≡ 5 mod 8,
10⁷ < d ≤ 5·10⁷ (4,052,856 d; [eisenstein_omega_5e7.txt](eisenstein_omega_5e7.txt)).
Here c_ω = (n/3 − E)/Σ d^{−1/6}:

| ω(d) | d | Eisenstein share | c_ω |
|---|---|---|---|
| 1 | 584,229 | 0.3247 | 0.150 ± 0.011 |
| 2 | 1,454,529 | 0.3234 | 0.172 ± 0.007 |
| 3 | 1,332,285 | 0.3203 | 0.227 ± 0.007 |
| 4 | 563,449 | 0.3172 | 0.281 ± 0.011 |
| 5 | 109,995 | 0.3137 | 0.342 ± 0.025 |
| 6 | 8,242 | 0.3119 | 0.38 ± 0.09 |

* **P251 held:** c_1 = 0.150, +0.14 SE from the prime value 0.148.
* **P252 failed as stated.** The registered rule needed each step to exceed
  2 SE. The step ω = 1 → 2 is +1.83 SE. The steps 2 → 3 (+5.6 SE), 3 → 4
  (+4.2 SE) and 4 → 5 (+2.3 SE) clear it.

By the registered rule the heuristic is not confirmed. The measured fact
stands: the share falls steadily with ω, and c_ω roughly gains 0.055 per
extra prime factor from ω = 2 on. No mechanism has been derived. Genus theory
governs the 2-part of the class group, and the Eisenstein condition is a
3-part question (the ring class group of conductor 2). So the link to ω is
unexplained here, and the single d^{−1/6} term of §146–§148 averages over
these strata.

## 151 · Is the ω effect carried by small prime factors? (no)

[Pre-registered](PREREG-151.md). Held-out 5·10⁷ < d ≤ 10⁸ (5,066,033 d;
[eisenstein_omega_1e8.txt](eisenstein_omega_1e8.txt)). The ω trend of §150
replicates: c_ω = 0.145, 0.171, 0.224, 0.276, 0.367 for ω = 1..5. Splitting
ω = 2 by its smallest prime factor:

| ω = 2, smallest factor | d | c |
|---|---|---|
| 3 | 244,983 | 0.158 ± 0.019 |
| 5–100 | 791,011 | 0.168 ± 0.011 |
| 100–1000 | 397,741 | 0.187 ± 0.015 |
| > 1000 | 329,060 | 0.169 ± 0.017 |

* **P253 held, weakly:** the class-4 value (both factors > 1000) is +1.2 SE
  from the primes. The test is underpowered: it is equally close to the
  ω = 2 average.
* **P254 failed:** d divisible by 3 is *not* higher than class 4 (−0.43 SE).
  The same holds in ω = 3 and 4, where class 1 ≤ class 2.

So the small-factor picture is not supported. The coefficient tracks the
number of prime factors, not their size. That points to something counted
by ω, such as the 2-rank of the class group (ω − 1 for the narrow group, by
genus theory), rather than to local factors at small primes. It is an open
question here, not tested.

## 152 · The coefficient and the unit's norm (no link at this power)

[Pre-registered](PREREG-152.md). Within fixed ω, the sign of N(ε_d)
separates two 2-ranks of the ordinary class group. Narrow and ordinary
groups agree iff N(ε_d) = −1. The sign is read from the parity of the
continued-fraction step count, which agrees per d with the exact script on
d ≤ 2·10⁵. Held-out 10⁸ < d ≤ 1.5·10⁸ (5,066,092 d;
[eisenstein_norm_1p5e8.txt](eisenstein_norm_1p5e8.txt)):

| ω | N(ε) = +1 | N(ε) = −1 | difference |
|---|---|---|---|
| 2 | 0.175 ± 0.009 (1,238,545 d) | 0.186 ± 0.015 (495,737 d) | −0.62 SE |
| 3 | 0.203 ± 0.009 (1,499,467 d) | 0.242 ± 0.024 (185,090 d) | −1.52 SE |
| 4 | 0.257 ± 0.012 | 0.262 ± 0.065 | −0.08 SE |

Both registered differences are within 2 SE, so the ordinary-class-group link
is not supported at this power. The ω trend replicates a third time (0.153,
0.18, 0.21, 0.26, 0.34). What carries it is still unknown. Neither the size of
the prime factors (§151) nor the 2-rank split (§152) shows an effect.

Literature check (after the run). Breuer–Punch (read in full through a
fetching subagent; the quotes were not checked by hand) do not discuss ω(d),
genus theory or the 2-part. Their only remark is that "primes p∈𝒟 are
slightly more likely to be Eisenstein than are composite d∈𝒟" (§3.2). Both
0.201 and 0.148 are empirical fits, and 0.148 = 4 × 0.037 is a rescaling of
their eq. (5). Their Heuristic 2.7 is about the 3-torsion h*(d) = #Cl(O_K)[3]
(the splitting of Cl(O) → Cl(O_K) has probability 1/h*(d)). It is not about
the Eisenstein proportion itself. So the steady ω trend of §150–§152 is not
in that paper. No wider literature search was done, so no novelty is
claimed.

## 153 · The Eisenstein bit against 3-torsion (held)

[Pre-registered](PREREG-153.md). The proxy is 3 | h(−3d), the class number
of Q(√−3d) from reduced forms. By Scholz reflection its 3-rank is within 1
of the 3-rank of Q(√d). [eisenstein_h3.c](eisenstein_h3.c) covers squarefree
d ≡ 5 mod 8, 3 ∤ d, 2·10⁴ < d ≤ 10⁶ (74,463 d;
[eisenstein_h3_1e6.txt](eisenstein_h3_1e6.txt)):

| stratum | d | Eisenstein share | c |
|---|---|---|---|
| 3 ∤ h(−3d) | 44,256 | 0.3185 | 0.13 ± 0.02 |
| 3 ∣ h(−3d) | 30,207 | 0.2941 | 0.33 ± 0.02 |

* **P256 held:** d with 3 | h(−3d) are markedly less often Eisenstein
  (+7.2 SE in c).
* **P257 held, barely:** within 3 ∤ h(−3d), c(ω = 3) − c(ω = 1) = 0.11
  (+2.1 SE). Within 3 | h(−3d) it is 0.15 (+2.4 SE). The share of d with
  3 | h(−3d) hardly moves with ω (0.41, 0.41, 0.40 for ω = 1, 2, 3). So the
  3-torsion effect and the ω trend look like separate effects. Neither
  carries the other.

The direction fits the Breuer–Punch picture, in which the Eisenstein case
adds a Z/3 to Cl(O) and interacts with the 3-torsion already present. No
formula is derived here, and the proxy is indirect. No novelty is claimed.

## 154 · More 3-torsion, fewer Eisenstein d (held)

[Pre-registered](PREREG-154.md). Held-out squarefree d ≡ 5 mod 8, 3 ∤ d,
10⁶ < d ≤ 3·10⁶ (151,976 d; [eisenstein_v3.py](eisenstein_v3.py),
[eisenstein_v3_3e6.txt](eisenstein_v3_3e6.txt)), by v₃ of h(−3d):

| v₃(h(−3d)) | d | Eisenstein share | c |
|---|---|---|---|
| 0 | 88,857 | 0.3209 ± 0.0016 | 0.14 ± 0.02 |
| 1 | 40,934 | 0.3097 ± 0.0023 | 0.26 ± 0.03 |
| 2 | 14,833 | 0.2976 ± 0.0038 | 0.40 ± 0.04 |
| ≥ 3 | 7,352 | 0.2960 ± 0.0053 | 0.42 ± 0.06 |

* **P258 held:** the §153 effect replicates, +6.5 SE in c.
* **P259 held:** 9 | h(−3d) gives share 0.2971 against 0.3097 for
  v₃ = 1 (+3.3 SE).

There is a dose-response: the more 3-power in h(−3d), the less often d is
Eisenstein, and c roughly triples from v₃ = 0 to v₃ ≥ 2. Through Scholz
reflection this is a statement about the 3-part of Cl(Q(√d)). It fits the
Ext¹-heuristic picture of Breuer–Punch (§2.3), but no formula is derived,
so this is measured only.

## 155 · A joint model for the Eisenstein share (one prediction failed)

[Pre-registered](PREREG-155.md). Fit on the §154 data: share =
1/3 − c·d^{−1/6}, c = 0.070 + 0.057(ω − 1) + 0.130·min(v₃(h(−3d)), 2)
([eisenstein_joint.py](eisenstein_joint.py)). Scored with the coefficients
fixed on fresh 3·10⁶ < d ≤ 4.5·10⁶ (113,779 d in 13 cells;
[eisenstein_joint_4p5e6.txt](eisenstein_joint_4p5e6.txt)):

| model (fixed coefficients) | χ² on 13 cells | p |
|---|---|---|
| joint (ω and v₃) | 14.37 | 0.35 |
| ω only | 36.48 | < 0.001 |
| v₃ only | 17.07 | 0.20 |

* **P260 held:** the joint model predicts every cell within 2 SE.
* **P261 failed in part:** the ω-only model is worse by 22 (held), but the
  v₃-only model is worse by only 2.7, short of the registered 10.

So at d ≈ 4·10⁶ the 3-torsion variable carries most of the signal, and ω
adds little that this sample can resolve. That is a weaker ω role than
§150–§152 suggested at d ~ 10⁸ (where v₃ was not available), and the two
ranges differ. Whether the ω trend is partly a proxy for 3-torsion at large
d is open. Testing that needs class numbers at d ~ 10⁸, beyond the
reduced-form counter used here.

## 156 · The ω trend is not a 3-torsion proxy (held)

[Pre-registered](PREREG-156.md). [eisenstein_h3b.c](eisenstein_h3b.c)
computes h(−3d) by divisor enumeration, agreeing line for line with §153's
counter on d ≤ 2·10⁵. On 10⁸ < d ≤ 1.16·10⁸ (1,215,866 d, 15 cells;
[eisenstein_beta_1p16e8.txt](eisenstein_beta_1p16e8.txt)), fitted by WLS
([eisenstein_beta.py](eisenstein_beta.py)):

| model | intercept | ω slope β | v₃ slope γ | χ² |
|---|---|---|---|---|
| joint | 0.072 ± 0.018 | 0.0370 ± 0.0096 | 0.120 ± 0.012 | 11.1 on 12 df |
| ω only | 0.143 ± 0.016 | 0.0365 ± 0.0096 | — | 106.6 on 13 df |

* **P263 held:** β_J and β_ω agree (difference 0.0005, far inside 2 SE).
  The ω slope does not shrink when 3-torsion is included, so ω and v₃ act
  independently. P262 (proxy) fails.
* The ω slope, 0.037 ± 0.010, is 1.9 SE below the §150–§152 value of 0.055.
  It is also below the §154 joint value (0.057 ± 0.015), which may mean it
  shrinks with d. The v₃ slope is stable (0.130 → 0.120).

This resolves §155's question. The additive model fits at both sizes
(χ² 9.2 on 10 df at d ~ 2·10⁶, 11.1 on 12 df at d ~ 10⁸). §155's weak ω
role was a power issue at the smaller range. Neither slope is derived.
Exploratory: the §154 coefficients, held fixed, score χ² 27.0 on these 15
cells (p ≈ 0.03). That fits a size-dependent ω slope, which is not yet tested.

## 157 · The 3-torsion effect among primes (one prediction failed)

[Pre-registered](PREREG-157.md). For primes p ≡ 5 mod 8,
10⁶ < p ≤ 2·10⁷ (298,070 primes; [eisenstein_v3p.py](eisenstein_v3p.py),
[eisenstein_v3_primes_2e7.txt](eisenstein_v3_primes_2e7.txt)):

| v₃(h(−3p)) | primes | Eisenstein share | c |
|---|---|---|---|
| 0 | 171,722 | 0.3256 | 0.110 ± 0.016 |
| 1 | 81,178 | 0.3181 | 0.216 ± 0.023 |
| ≥ 2 | 45,170 | 0.3178 | 0.219 ± 0.030 |

* **P264 held:** the linear slope γ = 0.066 ± 0.016 is positive (+4.1 SE).
  So 3-torsion matters for primes too, where ω is fixed.
* **P265 failed:** γ is 3.4 SE below the §156 value of 0.120.

Among primes the effect looks like a step, not a slope. v₃ = 1 and v₃ ≥ 2
are equal (0.216 against 0.219), and the step from v₃ = 0 is about 0.11.
That matches the first step for all d (§154: 0.14 → 0.26). The linear model
of §155–§156 therefore overstates the dose for primes, and maybe for all d.
§154's v₃ = 2 cell (0.40) suggested a dose there, so the two strata may
differ. It is open, and now a question of model form rather than of sign.

## 158 · Step or slope? For all d, a slope (held)

[Pre-registered](PREREG-158.md). Categorical model
c = α + β(ω − 1) + δ₁[v₃ = 1] + δ₂[v₃ ≥ 2] on fresh
1.16·10⁸ < d ≤ 1.24·10⁸ (607,927 d;
[eisenstein_step_1p24e8.txt](eisenstein_step_1p24e8.txt)):
δ₁ = 0.150 ± 0.030, δ₂ = 0.236 ± 0.038, δ₂ − δ₁ = 0.086 ± 0.042.

* **P266 (step) failed:** δ₂ − δ₁ is 2.07 SE from 0, and only 1.5 SE below δ₁.
* **P267 (slope) held:** δ₂ − δ₁ is within 1.5 SE of δ₁.

On the §154 data, seen before this registration, the same model gives
δ₂ − δ₁ = 0.140 ± 0.043. For all squarefree d the second factor of 3 keeps
lowering the share, but among primes (§157) it does not (0.216 against
0.219). The ω slope replicates again (0.038 ± 0.014). So 3-torsion acts
differently on primes and composite d. That is measured, not explained.

## 159 · The real field's own 3-torsion (one prediction failed)

[Pre-registered](PREREG-159.md). [real_classno.c](real_classno.c) counts
cycles of reduced indefinite forms to get h⁺(d); it matches the analytic
class number formula on all 305 d ≤ 3000. Over 10⁶ < d ≤ 5·10⁶ (303,965 d,
all matched to §153's h(−3d); d divisible by 3 dropped in the join;
[eisenstein_real3_5e6.txt](eisenstein_real3_5e6.txt)):

| 3 ∣ h(−3d) | 3 ∣ h(d) | d | Eisenstein share |
|---|---|---|---|
| no | no | 177,321 | 0.3225 |
| yes | no | 84,705 | 0.3040 |
| yes | yes | 41,939 | 0.3129 |

* **P270 held:** no d has 3 | h(d) without 3 | h(−3d), as Scholz requires.
* **P269 held:** γ_I = 0.147 ± 0.015 with the real variable in the model.
* **P268 failed:** γ_R = −0.098 ± 0.032 (−3.1 SE). The real variable is not
  redundant, and its sign is opposite to the proxy's.

So the drop in the Eisenstein share sits mainly with d where Q(√−3d) has
3-torsion that Q(√d) lacks: Scholz's rank-jump case (r₃(−3d) = r₃(d) + 1).
Where the 3-torsion is present in the real field too, the drop is about
half as large. This is measured, not derived. It suggests that the §153–§158
variable was measuring the reflection jump rather than real 3-torsion.

## 160 · The rank-jump effect replicates (held)

[Pre-registered](PREREG-160.md). On fresh 5·10⁶ < d ≤ 9·10⁶ (303,963 d;
[eisenstein_real3_9e6.txt](eisenstein_real3_9e6.txt)), shares are 0.3248
(no 3-torsion, 176,466 d), 0.3083 (only Q(√−3d), 84,632 d) and 0.3161
(both, 42,865 d).

* **P271 held:** γ_R = −0.100 ± 0.037 (−2.7 SE); §159 gave −0.098.
* **P272 held:** the ordering is the same, and the gap between only-imaginary
  and both is +2.83 SE.
* Scholz again holds with no exception. The ω slope (0.065 ± 0.013) and γ_I
  (0.148 ± 0.018) also replicate.

## 161 · The rank jump among primes (held)

[Pre-registered](PREREG-161.md). Primes p ≡ 5 mod 8 from the §159–§160 data
(131,089 primes; [eisenstein_jump_primes.py](eisenstein_jump_primes.py),
[eisenstein_jump_primes_9e6.txt](eisenstein_jump_primes_9e6.txt)):

| 3 ∣ h(−3p) | 3 ∣ h(p) | primes | Eisenstein share |
|---|---|---|---|
| no | no | 75,519 | 0.3262 |
| yes | no | 36,604 | 0.3118 |
| yes | yes | 18,966 | 0.3211 |

* **P273 held:** the "both" cell is higher by +0.0093 (+2.23 SE).
* Deviation: I expected the "both" cell to hold a few thousand primes. It
  holds 18,966 (14% of primes), so the test had more power than planned.

Among primes, where 3-torsion sits in the real field too, the share is close
to the torsion-free value (0.321 against 0.326). The deficit is concentrated
in the rank-jump cell. That fits §157's step: for primes, a second factor of
3 adds no further rank jump. This is not tested.

## 162 · The v₃ dose within the rank-jump cell (one prediction failed)

[Pre-registered](PREREG-162.md). The §159–§160 data split by
min(v₃(h(−3d)), 2) × [3 ∣ h(d)] ([eisenstein_jump_v3.py](eisenstein_jump_v3.py),
[eisenstein_jump_v3_9e6.txt](eisenstein_jump_v3_9e6.txt)):

| | v₃ = 1, 3 ∤ h(d) | v₃ ≥ 2, 3 ∤ h(d) | v₃ = 1, 3 ∣ h(d) | v₃ ≥ 2, 3 ∣ h(d) |
|---|---|---|---|---|
| all d | 0.3076 | 0.3033 | 0.3184 | 0.3086 |
| primes | 0.3115 | 0.3124 | 0.3218 | 0.3201 |

With no 3-torsion the shares are 0.3236 for all d and 0.3262 for primes.

* **P274 held:** among primes, in the rank-jump cell, v₃ ≥ 2 and v₃ = 1 agree
  (+0.18 SE). The prime step of §157 is one rank jump, not a dose.
* **P275 failed:** for all d, in the rank-jump cell, v₃ ≥ 2 is lower by only
  1.80 SE.
* Exploratory: for all d, the extra v₃ effect sits mainly in the cell where
  Q(√d) also has 3-torsion (0.3184 → 0.3086, −3.0 SE). For primes it does not
  (−0.25 SE). So §158's all-d slope comes mostly from composite d whose real
  field has 3-torsion. That needs a fresh test.

## 163 · The dose where Q(√d) has 3-torsion, on fresh d (failed narrowly)

[Pre-registered](PREREG-163.md). Fresh 9·10⁶ < d ≤ 1.5·10⁷ (455,938 d;
[eisenstein_jump_v3_1p5e7.txt](eisenstein_jump_v3_1p5e7.txt)):

| | v₃ = 1, 3 ∤ h(d) | v₃ ≥ 2, 3 ∤ h(d) | v₃ = 1, 3 ∣ h(d) | v₃ ≥ 2, 3 ∣ h(d) |
|---|---|---|---|---|
| all d | 0.3132 | 0.3093 | 0.3209 | 0.3135 |
| primes | 0.3195 | 0.3155 | 0.3218 | 0.3251 |

* **P276 failed:** for all d with 3 | h(d), the v₃ ≥ 2 share is lower by
  −0.0074, −1.99 SE. The bar was 2, and the power note predicted −2.6.
* **P277 held:** primes with 3 | h(p) show no gap (+0.40 SE).

The sign replicates, but the §162 claim that the all-d dose sits mainly in
the both-cell is weaker. The jump cell shows a dose of the same sign again
(−0.0039, −1.40 SE, after −1.80 in §162). A small v₃ dose present in both
cells of composite d fits the data as well. For primes the dose is absent in
both cells in both ranges. Which form is right stays open.

## 164 · Literature check: where §153–§163 sit (no new run)

[Breuer–Punch](https://arxiv.org/abs/2507.06579) (v2, read in HTML) use the
exact sequence 1 → H_d → Cl(ℤ[√d]) → Cl(O_K) → 1. H_d ≅ ℤ/3 exactly when d
is Eisenstein (their Lemma 1.1: #Cl(ℤ[√d]) = 3·#Cl(O_K)). A real cubic field
of discriminant 4d forces d to be Eisenstein (Prop. 2.1, Stevenhagen). Their
heuristics run through h*(d) = #Cl(O_K)[3]. Their Table 1 reports the
*splitting* rate of the sequence given d ∈ E and h*, below 1/3 and 1/9. They
fit 1/3 − 0.68/d^{1/6} and 1/9 − 1.08/d^{1/6}.

So 3-torsion of the real field is native to their framework, and §159's
finding that it matters is expected in kind. As read, the paper does not
contain:

* the conditional rate P(d ∈ E | 3-torsion), in either field;
* Q(√−3d), Scholz reflection, or the rank-jump ("escalatory", in the
  terminology of [reflection-principle papers](https://people.math.wisc.edu/~ellenberg/Scholz-submit-july17.pdf))
  versus non-escalatory split;
* any dependence on ω(d). Their only remark is that primes are slightly more
  often Eisenstein (their eq. (6)).

They also say no mechanism is known for the x^{5/6} term: "Can there really
be two different 'mechanisms'…?" (their §3.3). The measurements of §150–§163
are therefore new as measurements, as far as this paper goes. They are not
derived, and a wider literature search was not made.
[Dalla Torre's thesis](https://hdl.handle.net/1887/82075) links unit
residues to Scholz's theorem. It was not read, and it is the obvious next
source.

## 165 · Cubes at 3 and at tame primes (the "special to 3" idea killed)

[Pre-registered](PREREG-165.md). Dalla Torre's thesis (Thm 8.23) makes the
rank jump a local condition at 3. Checked: on all 6,752 d ≤ 10⁵ with
3 ∤ h(d), the jump occurs exactly when ε⁸ ≡ 1 mod 9. That is classical and
verified here, not new. The Eisenstein condition is itself a cube condition
at 2: ε mod 2 lies in 𝔽₄*, of order 3, and d ∈ E iff it is 1.
[eisenstein_cube.c](eisenstein_cube.c) reduces ε mod 4·9·7·13 along the
continued fraction, validated on d ≤ 10⁵. On fresh 2·10⁸ < d ≤ 3·10⁸
(7.6·10⁶ d; [eisenstein_cube_3e8.txt](eisenstein_cube_3e8.txt)):

| ℓ | share, ε not a cube at ℓ | share, ε a cube at ℓ | difference |
|---|---|---|---|
| 3 | 0.3280 | 0.3199 | −22.4 SE |
| 7 | 0.3289 | 0.3234 | −16.7 SE |
| 13 | 0.3283 | 0.3236 | −14.7 SE |

* **P278 held:** a 3-adic cube lowers the share (−22.4 SE).
* **P279 failed, and the kill fired:** the tame primes move it by −16.7 and
  −14.7 SE.
* Design flaw, found after the run: for inert ℓ ≡ 1 mod 3, every unit of
  norm ±1 is a cube, since that subgroup has order 2(ℓ + 1), prime to 3. So
  the tame flag partly recorded (d/ℓ). Exploratory split on 2·10⁸ < d ≤
  2.25·10⁸: among split ℓ, a cube gives 0.3175 against 0.3290 at ℓ = 7, and
  0.3183 against 0.3285 at ℓ = 13. That is as large as at 3 (0.3200 against
  0.3286 when 3 splits).

So the 3-torsion effect of §153–§163 looks like one case of a wider
pattern: ε being a local cube at a prime makes ε ≡ 1 mod 2 (a cube at 2)
less likely. A candidate link to the ω trend, untested: at ℓ | d, ε² ≡ N(ε)
mod the prime above ℓ, which forces a cube when ℓ ≡ 1 mod 3. No mechanism
is derived.

## 166 · Every informative local cube condition lowers the share (held)

[Pre-registered](PREREG-166.md). Fresh 3·10⁸ < d ≤ 4·10⁸ (10,131,129 d;
[eisenstein_cube2.c](eisenstein_cube2.c), [eisenstein_cube2.py](eisenstein_cube2.py),
[eisenstein_cube2_4e8.txt](eisenstein_cube2_4e8.txt)). A cube condition is
counted only where it is nontrivial: ℓ ≡ 1 mod 3 split, ℓ ≡ 2 mod 3 inert,
and at 3.

| ℓ | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 31 | 37 | 43 |
|---|---|---|---|---|---|---|---|---|---|---|
| share change when ε is a cube | −0.0080 | −0.0106 | −0.0095 | −0.0091 | −0.0084 | −0.0081 | −0.0079 | −0.0074 | −0.0065 | −0.0063 |
| SE | −22.2 | −21.9 | −20.0 | −19.7 | −18.3 | −17.7 | −17.5 | −16.5 | −14.6 | −14.0 |

* **P280 held:** all six split ℓ are below −3 SE.
* **P281 held:** the inert ℓ = 5, 11, 17 are too.
* **P282 held:** with k = the number of ℓ ∈ {7, 13, 19, 31} at which ε is a
  cube, the shares are 0.3290, 0.3244, 0.3167 and 0.2967 for k = 0, 1, 2, ≥ 3
  (k = 2 at −24 SE).
* **P283 held:** forced cubes carry no information. At fixed ω, a prime
  factor ≡ 1 mod 3 changes nothing (−0.27 SE pooled). That rules out §165's
  ramified-prime explanation of ω.

So 3-torsion (§153–§163) was one instance. Being a cube at 2 (Eisenstein)
is anti-correlated with being a cube at every other prime where that is a
real condition. The effect shrinks as ℓ grows, from 0.0106 at 5 to 0.0063
at 43. A guess, not tested: this is a secondary-term effect of the
Kummer-field family K(ε^{1/3}), K = Q(√d, √−3). In that family, splitting at
2 and at ℓ would be biased together, at a size that fades like d^{−1/6}. That
would fit Stevenhagen's limit 1/3 with independence in the limit.

## 167 · The cube effect fades, faster than d^{−1/6} (one prediction failed)

[Pre-registered](PREREG-167.md). Slope of the Eisenstein bit on K, the
number of the ten primes at which ε is a cube
([eisenstein_scale.py](eisenstein_scale.py),
[eisenstein_scale.txt](eisenstein_scale.txt)):

| range | d | slope per cube | mean d^{−1/6} |
|---|---|---|---|
| 10⁶ < d ≤ 1.1·10⁷ (fresh) | 1,013,219 | −0.01480 ± 0.00041 | 0.0765 |
| 3·10⁸ < d ≤ 4·10⁸ (§166) | 10,132,129 | −0.00648 ± 0.00013 | 0.0377 |

* **P285 held:** the effect is not constant. The ratio 2.285 ± 0.078 is
  16.5 SE above 1.
* **P284 failed:** the d^{−1/6} prediction 2.030 is 3.3 SE low. The implied
  exponent is θ = 0.195 ± 0.008, against 1/6.

So the anti-correlation is a finite-d effect and fades, consistent with
independence in the limit and with Stevenhagen's 1/3. It fades faster than a
pure d^{−1/6} term. An exponent of about 1/5 fits, and so would a d^{−1/6}
term plus a smaller d^{−1/3} one; two ranges cannot tell these apart. (The
registration text's "about 2.2" was a rough guess. The registered criterion
is the computed ratio 2.030.)

## 168 · At d ~ 10⁹ the decay slows (both predictions failed)

[Pre-registered](PREREG-168.md). `--seg` mode of
[eisenstein_cube2.c](eisenstein_cube2.c), checked against the full mode on
d ≤ 10⁵. Fresh 10⁹ < d ≤ 1.03·10⁹ (3,039,625 d;
[eisenstein_scale_1e9.txt](eisenstein_scale_1e9.txt)):

| range | mean d^{−1/6} | slope per cube |
|---|---|---|
| 10⁶ < d ≤ 1.1·10⁷ | 0.0765 | −0.01480 ± 0.00041 |
| 3·10⁸ < d ≤ 4·10⁸ | 0.0377 | −0.00648 ± 0.00013 |
| 10⁹ < d ≤ 1.03·10⁹ | 0.0315 | −0.00599 ± 0.00023 |

* **P286 failed:** both two-point models predicted −0.0053; the measured
  value is 3.0 SE more negative.
* **P287 failed:** the fall from the §166 value is +1.86 SE, short of the
  registered 2.

From 5·10⁶ to 3.5·10⁸ the effect fell faster than d^{−1/6}. From 3.5·10⁸ to
10⁹ it fell much more slowly (local exponent 0.07 ± 0.04). No single power law
fits all three points. One possibility is a slowly varying or nonzero limit,
which would mean the cube conditions at 2 and at ℓ stay correlated. That is
not established: the last step is at 1.9 SE. Stevenhagen's 1/3 does not by
itself need the correlation to vanish.

## 169 · The large-ℓ stall does not replicate (one prediction failed)

[Pre-registered](PREREG-169.md). Fresh 1.03·10⁹ < d ≤ 1.09·10⁹
(6,079,294 d; [eisenstein_lgroups.py](eisenstein_lgroups.py),
[eisenstein_lgroups_1p09e9.txt](eisenstein_lgroups_1p09e9.txt)). Reference:
the §166 data, scaled by the ratio of mean d^{−1/6} (0.831):

* **P288 held:** the group ℓ ≤ 19 is at −0.00720 against a prediction of
  −0.00732 (+0.45 SE).
* **P289 failed:** the group ℓ ∈ {31, 37, 43} is at −0.00580 against
  −0.00560 (−0.50 SE). It decays like the others.
* The pooled slope per cube is −0.00523 ± 0.00017, matching d^{−1/6} (−0.80
  SE) and §168's registered prediction −0.0053.

So on fresh data the effect decays like d^{−1/6} from 3.5·10⁸ to 1.06·10⁹,
for small and large ℓ alike. The §168 window (−0.00599 ± 0.00023) differs
from this adjacent window by 2.7 SE. It looks like a fluctuation, but that is
not shown. §168's "slow decay" should be read as unconfirmed. Over the
whole span, the 5·10⁶ point (§167) still decays faster than d^{−1/6}.

## 170 · The cube count masks the ω trend rather than explaining it (one prediction failed)

[Pre-registered](PREREG-170.md), with an amendment disclosing a smoke-test
fit on d ≤ 10⁵. Least squares of the Eisenstein bit on fresh
4·10⁸ < d ≤ 4.5·10⁸ (5,066,022 d;
[eisenstein_omega_k.py](eisenstein_omega_k.py),
[eisenstein_omega_k_4p5e8.txt](eisenstein_omega_k_4p5e8.txt)):

| model | ω − 1 | K (cubes) |
|---|---|---|
| ω only | −0.00166 ± 0.00020 | — |
| ω and K | −0.00253 ± 0.00020 | −0.00653 ± 0.00018 |

* **P290 held:** ω is negative in both models (−8.3 and −12.7 SE).
* **P291 failed:** adding K moves the ω coefficient by 0.00087, 4.3 SE. It
  moves away from zero.

So K does not explain the ω trend; it partly hides it. The sign is the one
argued in the registration: larger ω means ℓ | d more often, which removes
cube conditions and so lowers K, and lower K raises the share. Net of that,
ω's own effect is about 50% larger. ω and the cube count are two separate
influences. Neither is derived.

## 171 · The genus split of ε: no pooled effect (held), one pair open

[Pre-registered](PREREG-171.md). For d = pq with N(ε) = +1, the split
d₁ = gcd(A − 2, d) ([eisenstein_split.c](eisenstein_split.c),
[eisenstein_split.py](eisenstein_split.py)). Fresh 4.5·10⁸ < d ≤ 5·10⁸
(1,187,608 d; [eisenstein_split_5e8.txt](eisenstein_split_5e8.txt)):

| (d₁, d₂) mod 8 | (1, 5) | (5, 1) | (3, 7) | (7, 3) |
|---|---|---|---|---|
| d | 119,633 | 119,484 | 474,445 | 474,046 |
| Eisenstein share | 0.3294 | 0.3238 | 0.3273 | 0.3279 |

* **P293 held:** the pooled orientation effect is −0.0007 (−0.77 SE).
* Exploratory: the two pairs disagree. (5, 1) − (1, 5) is −0.0056 (−2.94 SE)
  and (7, 3) − (3, 7) is +0.0006 (+0.62 SE); the heterogeneity is about
  2.9 SE. Pooling may have hidden a real effect in the first pair. That
  needs a fresh test (§172).

## 172 · The (5,1) orientation was noise (killed)

[Pre-registered](PREREG-172.md). Fresh 5·10⁸ < d ≤ 6·10⁸ (2,365,031 d;
[eisenstein_split_6e8.txt](eisenstein_split_6e8.txt)): (5, 1) − (1, 5) is
+0.0020 (+1.49 SE), the opposite sign from §171. **Kill fired.** The pooled
orientation effect is +0.24 SE. The genus split of ε for d = pq has no
detectable effect on the Eisenstein share, so it is not the ω mechanism.

## 173 · 2-torsion beyond genus does not matter (killed)

[Pre-registered](PREREG-173.md). Genus theory makes the narrow 2-rank exactly
ω − 1; this holds on every d used, by assertion. On the §163 data (9·10⁶ <
d ≤ 1.5·10⁷, 3 ∤ d; [eisenstein_two.py](eisenstein_two.py),
[eisenstein_two_1p5e7.txt](eisenstein_two_1p5e7.txt)), extra 2-power at
fixed ω (2^ω | h⁺, 4-rank > 0) changes the share by −0.0015 (−0.86 SE,
pooled over ω = 2..5). **Kill fired.** So the ω trend is not "more 2-torsion
lowers the share", the way 3-torsion does. It belongs to the genus part, or
to ω itself.

## 174 · A cubic-field model for the ω trend: kill fired, but underpowered

[Pre-registered](PREREG-174.md). The model is that the Eisenstein
coefficient inherits the cubic-field secondary term, so c(d) ∝ ∏_{p|d} r(p).
Here r(p) is the Taniguchi–Thorne ratio of secondary to main local density at
a partially ramified p (1.157 at p = 5, tending to 1). Fresh 6·10⁸ < d ≤
6.4·10⁸ (4,052,823 d; [eisenstein_ram.c](eisenstein_ram.c),
[eisenstein_ram.py](eisenstein_ram.py),
[eisenstein_ram_6p4e8.txt](eisenstein_ram_6p4e8.txt)):

* **P297 held:** across all 25 cells, c = A·exp(βL) fits with β = 1.14
  (68% range 0.97–1.30), A = 0.144, χ² 18.4 on 23 df. But this is driven by
  ω, and any model that rises with ω would fit it.
* **P296 failed, and the kill fired by rule:** within ω the slope of c on L
  is γ = −0.02 ± 0.18. The model predicted about 0.20, which is only 1.2 SE
  away. So the test could not separate "factor size matters, as the model
  says" from "only the count matters". In substance it is inconclusive. The
  spread of L within ω is small (about 0.1), and the design should have
  checked power first. §175 repeats it with the power to decide.

## 175 · Factor size matters as the cubic-field model says (held)

[Pre-registered](PREREG-175.md). Fresh 2·10⁷ < d ≤ 1.2·10⁸ (10,132,121 d).
Cells are ω × 4 d-bins × L-quintiles, with one intercept per (ω, bin), so
the drift of c with d cannot fake a slope
([eisenstein_ram_1p2e8.txt](eisenstein_ram_1p2e8.txt)):

* **P298 held:** the within-(ω, bin) slope of c on
  L = Σ_{p|d} log r(p) is γ = 0.274 ± 0.090. The model value is mean
  c = 0.216, 0.6 SE away.
* **P299 failed:** γ is +3.0 SE from 0. At fixed ω, small prime factors
  raise c, as the Taniguchi–Thorne partially-ramified ratio r(p) predicts.
* Across all 100 cells, c = A·exp(βL) gives β = 1.26 (68% range 1.19–1.32),
  χ² 107.3 on 98 df. At the model's β = 1 it is 120.6. So the per-factor
  effect is about 25% stronger than the plain product of local ratios.
  The SE on γ was 0.09, not the 0.07 planned.

The ω trend is therefore fitted, to first order, by a product over prime
factors of d of the cubic-field secondary-to-main local ratio at a partially
ramified prime. That is a mechanism in the sense of a quantitative model
from published local densities. It is not derived: the map from cubic-field
counts to the Eisenstein share is heuristic (Breuer–Punch's δ(d) = 1 −
m(4d)), and β ≈ 1.26 against 1 is unexplained. §151's failed smallest-factor
test and §174 were underpowered for an effect of this size.

Exploratory, after the run, on the same data: β by sub-range is 1.10, 1.35,
1.35 and 1.27 for the four quarters of (2·10⁷, 1.2·10⁸], and 1.14 on §174's
6·10⁸ data. Each has a 68% half-width of about 0.13. There is no monotone
drift, so the idea that β > 1 comes from a fading lower-order term is not
supported. The excess looks steady at about 1.2–1.3, but that is not tested.

## 176 · Forced cubes in Lean (proved)

[Pre-registered](PREREG-176.md). [Phase176.lean](Phase176.lean):
`cube_of_coprime` shows that in a finite group of order prime to 3 every
element is a cube (via Mathlib's `powCoprime`). `zmod_unit_cube` shows that
every unit of ZMod p is a cube when p ≡ 2 mod 3. This is the fact behind the
"forced cubes carry nothing" step of §165–§166, as far as the ℤ/p case
goes. The norm-(±1) subgroups of 𝔽_{ℓ²}* used there are not formalised.
Axioms: propext, Classical.choice, Quot.sound. 1 failed compile (argument
order of `powCoprime`) against a budget of 3.

## 177 · From composites to primes (held)

[Pre-registered](PREREG-177.md). Fresh 1.2·10⁸ < d ≤ 2·10⁸ (8,105,706 d;
[eisenstein_ram_2e8.txt](eisenstein_ram_2e8.txt)). Fitting c = A·exp(βL)
on composite cells only gives β = 1.205 (68% range 1.11–1.30) and A = 0.151.

* **P300 held:** extrapolated to the prime cells it predicts c = 0.1516 ±
  0.0052. The measured value is 0.1528 ± 0.0106 (+0.10 SE). It is also
  within 0.45 SE of Breuer–Punch's prime coefficient 0.148.
* On the same data, all cells give β = 1.20, and the within-ω slope is
  0.42 ± 0.11 (single d-bin, +3.8 SE).

So one two-parameter law, c = A·∏_{p|d} r(p)^β with A ≈ 0.15 and β ≈ 1.2,
connects the prime coefficient (0.148) and the all-d coefficient (0.201)
through the Taniguchi–Thorne ramified local ratios. A and β are fitted. The
law is not derived.

## 178 · One exponent for small and large primes (held)

[Pre-registered](PREREG-178.md). Fresh 2·10⁸ < d ≤ 2.8·10⁸ (8,105,689 d;
[eisenstein_ram2.py](eisenstein_ram2.py),
[eisenstein_ram2_2p8e8.txt](eisenstein_ram2_2p8e8.txt)). Composite d were
fitted with c = A·exp(βs·Ls + βl·Ll), where Ls sums over prime factors
below 30 and Ll over the rest. The fit uses 37 cells, χ² 22.7 on 34 df.

* **P301 held:** βs = 1.225 ± 0.135 and βl = 1.175 ± 0.156. The difference
  is +0.05 ± 0.20.
* **P302 held, narrowly:** βl is 1.1 SE above 1.

So the excess β ≈ 1.2 is not concentrated in small primes. A missing
lower-order local term growing like p^{−2/3} is disfavoured, though not
excluded at this precision. The data are consistent with every prime factor's
Taniguchi–Thorne ratio entering raised to the same power of about 1.2. One
guess, not tested: the Eisenstein share depends on the cubic-field count
nonlinearly (through 1 − m(4d) or the 3-rank distribution), so its
log-derivative is a fixed multiple of the count's.

*Correction, added after §178:* that guess does not work as stated. As the
correction goes to 0, a smooth nonlinear map f multiplies the whole
correction by f′, which changes A but not β. So a β ≠ 1 that stays steady
in d (§175, exploratory) needs a different explanation. Candidates include
different local weights (for example counting with a fixed quadratic
resolvent, where the right local ratio is not the Taniguchi–Thorne one) or a
real mismatch with the model. This is open.

## 179 · No dependence on p mod 3 (held)

[Pre-registered](PREREG-179.md). Fresh 2.8·10⁸ < d ≤ 3.6·10⁸ (8,105,716
d; [eisenstein_mod3_3p6e8.txt](eisenstein_mod3_3p6e8.txt), where the
script's "small" means p ≡ 1 mod 3 and "large" means the other primes).
L is split into its parts from primes p ≡ 1 mod 3 (L₁) and from the rest
(L₂). The fit uses 44 cells, χ² 46.6 on 41 df.

* **P303 held:** β₁ = 1.36 ± 0.16 and β₂ = 1.18 ± 0.14. The difference is
  +0.19 ± 0.20.

As Taniguchi–Thorne's partially-ramified ratio predicts, the residue of p
mod 3 does not change the per-factor exponent at this precision. That rules
out the simplest Scholz-type (Q(√−3d)) route to β ≈ 1.2. The pooled
exponent stays about 1.2–1.3.

## 180 · The Taniguchi–Thorne shape beats a plain p^{−1/3} (held)

[Pre-registered](PREREG-180.md). Fresh 3.6·10⁸ < d ≤ 4.4·10⁸ (8,105,667
d; [eisenstein_shape_4p4e8.txt](eisenstein_shape_4p4e8.txt)). Both models
were fitted on the same 57 cells (ω × L-quintile × X-tercile):

* c = A·exp(βL), L = Σ log r(p): β = 1.32, χ² 34.2 on 55 df.
* c = A·exp(βX), X = Σ p^{−1/3}: χ² 59.2 on 55 df.
* **P304 held:** Δχ² = +25.0, well past the threshold of 9. The kill did
  not fire.

The naive p^{−1/3} weighting, which was the working hypothesis before
reading the local densities, is clearly worse. The data prefer the specific
shape of the Taniguchi–Thorne partially-ramified ratio, which gives small
primes far less weight. This is evidence that the ω mechanism runs through
that local factor and not just through some decreasing function of p. The
exponent stays above 1 (1.32 here).

## 181 · The factors of r(p): a flawed test, then an exploratory repair

[Pre-registered](PREREG-181.md). Fresh 4.4·10⁸ < d ≤ 5.2·10⁸ (8,105,658
d; [eisenstein_ab_5p2e8.txt](eisenstein_ab_5p2e8.txt)).

* **P305 failed as stated:** a − 2b = +0.33 ± 0.06 (+5.6 SE). The design
  was wrong, though. The pre-registration treated the remaining factor
  W(p) = log[(1+1/p+1/p²)/((1−p^{−5/3})(1+1/p))] as negligible ("up to
  1 + O(1/p)"). It is not: at p = 5 it is 0.103, against 0.042 for
  2·log(1+x) + log(1−x). The model in U and V alone therefore cannot
  reproduce L. Its best χ² (31.2) is worse than the one-parameter fit in L
  (30.6), so the (a, b) fit mostly absorbed the omitted W.
* **Exploratory repair (post hoc, same data):** c = A·exp(aU + bV + wW) with
  all three free gives a = 2.52, b = 1.27 and w = 1.13. That is a/b = 1.98
  (Taniguchi–Thorne predicts 2) and w/b = 0.89 (predicts 1). Its χ² is
  30.0, against 30.6 for the Taniguchi–Thorne direction with a single
  β = 1.18. So two extra parameters buy Δχ² = 0.6.

Read with the failure disclosed: the pre-registered test says nothing about
the shape. The exploratory fit is consistent with all three factors of the
Taniguchi–Thorne ratio entering in their published proportions, with one
overall exponent of about 1.2. A fresh confirmation of the three-factor fit
is still needed.

## 182 · The three factors confirmed; the exponent is above 1 (held)

[Pre-registered](PREREG-182.md). Fresh 6.4·10⁸ < d ≤ 8·10⁸ (16,211,399
d; [eisenstein_ab3_8e8.txt](eisenstein_ab3_8e8.txt)):

* **P306 and P307 held.** The three-factor fit gives a = 2.52, b = 1.26 and
  w = 1.21, with a − 2b = +0.01 ± 0.34 and w − b = −0.05 ± 0.56. Its χ²
  equals that of the one-parameter Taniguchi–Thorne fit (44.7). The three
  factors of r(p) enter in their published proportions.
* **P308 held:** β = 1.28 (68% range 1.20–1.36), 3.5 half-widths above 1.
  At β = 1 the χ² is 36.5, against 25.2 at the best fit, on 23 df.
* By-products on the same data:
  * the within-ω slope is +3.9 SE from zero (the §175 result);
  * composites predict primes to within 0.73 SE (the §177 result).
* As before, the pre-registered two-factor (U, V) fit is mis-specified
  (+8.7 SE against the wrong null; see §181).

On the evidence of §175–§182 the rise with ω has a precise form. The
Eisenstein deficit coefficient is A·∏_{p|d} r(p)^β, where r(p) is the
Taniguchi–Thorne ratio of secondary to main local density at a partially
ramified prime. All three of its factors enter in their published
proportions, and the single exponent β ≈ 1.25 is clearly above 1, for
reasons still unknown.

## 183 · The exponent with and without 3-torsion (one held, one underpowered)

[Pre-registered](PREREG-183.md). 1.2·10⁸ < d ≤ 1.6·10⁸ with 3 ∤ d
(3,039,641 d; h(−3d) newly computed; the two kernels agree on every
Eisenstein bit; [eisenstein_ram3_1p6e8.txt](eisenstein_ram3_1p6e8.txt)):

| group | d | β (68% range) | A |
|---|---|---|---|
| 3 ∤ h(−3d) | 1,739,617 | 1.23 (0.90–1.56) | 0.091 |
| 3 \| h(−3d) | 1,300,024 | 1.12 (0.96–1.27) | 0.230 |

* **P309 held:** β₀ − β₁ = +0.12 ± 0.36.
* **P310 failed:** β₀ is only 0.7 half-widths above 1. With 1.7·10⁶ d the
  test had too little power to show the excess inside the 3-torsion-free
  group.
* The 3-torsion effect shows up in A (0.09 against 0.23; see §152–§156), not
  in the exponent. Within each group, composites again predict primes
  (+0.05 and −0.44 SE).

So 3-torsion changes the overall size of the deficit but not, at this
precision, its per-prime exponent. Whether β > 1 survives in the
3-torsion-free group is undecided. About 10⁷ d would settle it, but at the
measured speed of h(−3d) that is roughly 4 hours.

## 184 · The excess survives without 3-torsion (held)

[Pre-registered](PREREG-184.md). h(−3d) was newly computed for
1.6·10⁸ < d ≤ 2.8·10⁸, 3 ∤ d (9,118,893 d; about 5 h on 4 cores; the two
kernels agree on every Eisenstein bit;
[eisenstein_ram3_2p8e8.txt](eisenstein_ram3_2p8e8.txt)):

| data | group | β (68% range) | A |
|---|---|---|---|
| new range | 3 ∤ h(−3d), 5.2·10⁶ d | 1.38 (1.20–1.56) | 0.093 |
| new range | 3 \| h(−3d), 3.9·10⁶ d | 1.19 (1.09–1.29) | 0.222 |
| with §183 | 3 ∤ h(−3d) | 1.35 (1.19–1.51) | 0.093 |
| with §183 | 3 \| h(−3d) | 1.17 (1.09–1.25) | 0.224 |

* **P311 held:** β₀ is 2.1 half-widths above 1 on the new range.
* **P312 held:** pooled, β₀ is 2.2 half-widths above 1.
* **P313 held:** pooled, β₀ − β₁ = +0.18 ± 0.18.

So the exponent excess is not a 3-torsion mixing effect. It is present,
and if anything larger, in d where 3 ∤ h(−3d), and so also 3 ∤ h(d)
(Scholz). There the Eisenstein condition comes down to the 3-adic cube
condition ε⁸ ≡ 1 mod 9 (§150s). 3-torsion sets A, which is 2.4 times
larger when 3 | h(−3d), and leaves β essentially unchanged.

## 185 · The estimator on synthetic bits: no upward bias (two predictions failed as worded)

[Pre-registered](PREREG-185.md). The real d, ω and L from the §182 range were
kept (1.6·10⁷ d). Every Eisenstein bit was redrawn with P(E) = 1/3 −
0.143·exp(βL)·d^{−1/6}, and the §175 pipeline was run
([eisenstein_sim.py](eisenstein_sim.py),
[eisenstein_sim_8e8.txt](eisenstein_sim_8e8.txt)).

* **P314 failed as worded:** with true β = 1, seeds 1–3 gave 0.80, 1.06 and
  1.00. Seed 1 is 2.2 half-widths low; the mean, 0.95, is within 0.1.
* **P315 failed narrowly:** with true β = 1.28 on seed 1, the fit gave 1.115,
  2.06 half-widths low. This is the same random stream as the low seed-1
  draw above.
* **Calibration (exploratory, after the failures):** twelve more seeds at
  β = 1 (4–15). Over all 15, the fitted β has mean 0.963 ± 0.021 and SD
  0.083. The SD matches the reported Δχ² = 1 half-width (about 0.085). So
  the half-widths are honest, and seed 1 is a 2-σ draw.

The bias of the estimator, if any, is slightly downward (−0.04 ± 0.02), not
upward. The measured β ≈ 1.25–1.35 of §175–§184 is therefore not a
pipeline artefact. If anything it is slightly underestimated.

## 186 · β by d mod 3, and a lower β on a new range (held, with a caution)

[Pre-registered](PREREG-186.md). Fresh 8·10⁸ < d ≤ 8.8·10⁸ (8,105,701 d;
[eisenstein_mod3d_8p8e8.txt](eisenstein_mod3d_8p8e8.txt)):

| d mod 3 | d | β (68% range) | A |
|---|---|---|---|
| 0 | 2,026,422 | 0.92 (0.67–1.16) | 0.161 |
| 1 (3 split) | 3,039,650 | 1.18 (0.97–1.39) | 0.146 |
| 2 (3 inert) | 3,039,629 | 0.76 (0.56–0.96) | 0.173 |

* **P316 held:** the largest pairwise gap, between classes 1 and 2, is
  1.45 SE.
* **P317 held:** A differs by 18% between d ≡ 1 and d ≡ 2 mod 3. So the local
  behaviour at 3 shifts A.
* **Caution (exploratory):** pooled over the classes, this range gives
  β = 0.94 (0.82–1.06), well below the earlier ranges. The five ranges with
  a single-β fit and a half-width are §175, §177, §174, §182 and §186. Their
  exponents are 1.26, 1.20, 1.14, 1.28 and 0.94. The inverse-variance mean
  is β = 1.21 ± 0.04, with heterogeneity χ² 6.7 on 4 df (p ≈ 0.15). So the
  ranges are still consistent with one β, but the new range is 2.3 SE below
  the mean.

The best estimate stays β ≈ 1.2, about 5 SE above 1. The claims in §182–§185
that β "clearly" exceeds 1 rest on that combined figure, not on any single
range. If the value drifted down at large d, the β > 1 excess would be a
finite-range effect. One more range above 9·10⁸ would test that.

## 187 · No drift at 1.1·10⁹ (held)

[Pre-registered](PREREG-187.md). Fresh 1.1·10⁹ < d ≤ 1.18·10⁹ (8,105,649
d; [eisenstein_ram_1p18e9.txt](eisenstein_ram_1p18e9.txt)):

* **P318 held:** β = 1.14 (68% range 1.02–1.27). That is 1.1 half-widths
  above 1 and 0.6 below 1.21. The kill did not fire.
* Also: the within-ω slope is +3.0 SE from zero. Composites predict primes
  to within −1.54 SE.
* **Six-range summary:** β = 1.20 ± 0.04, with heterogeneity χ² 6.9 on 5 df.
  The ranges are §175, §177, §174, §182, §186 and §187, from 2·10⁷ to
  1.18·10⁹. §186's 0.94 now looks like a fluctuation and not a drift.

## 188 · Small d: β = 1.33, and the asymptotic exponent is consistent with 1 (inconclusive as registered)

[Pre-registered](PREREG-188.md). 2·10⁵ < d ≤ 2·10⁷ (2,006,163 d; L never
computed there before; [eisenstein_ram_2e7.txt](eisenstein_ram_2e7.txt)):

* β = 1.325 (68% range 1.22–1.43). At β = 1 the χ² is 28.8, against 19.6 at
  the best fit.
* **P319 held** (within 2 half-widths of the constant value 1.20), and
  **P320 held** (within 2 half-widths of the drift value 1.36). As
  registered, the test is inconclusive.
* **Seven ranges, 2·10⁵ to 1.18·10⁹ (exploratory):**
  * constant β = 1.21: χ² 8.3 on 6 df;
  * β = 1 + k·d^{−1/6}: k = 4.9 ± 0.8, χ² 5.8 on 6 df;
  * a free line β = a + k·d^{−1/6}: asymptote a = 1.02 ± 0.13 and
    k = 4.5 ± 2.9.

This revises how §182–§187 should be read. The data do not distinguish a
constant β ≈ 1.2 from β → 1 as d → ∞, with a fading term of order d^{−1/6}.
The drift model is mildly preferred (Δχ² = 2.5). β → 1 is what the
first-order cubic-field heuristic gives: fields of discriminant d and 4d
both carry r(p). So "β clearly above 1" holds for d ≤ 10⁹, but it is not
established as an asymptotic statement. Telling the two apart needs either
much smaller d (where the lower-order terms may not be controlled) or far
larger samples above 10⁹.

## 189 · 5·10⁷ d above 10⁹: the effective β falls, and the asymptote is consistent with 1 (held)

[Pre-registered](PREREG-189.md). Fresh 1.2·10⁹ < d ≤ 1.7·10⁹ (50,660,611
d; [eisenstein_ram_1p7e9.txt](eisenstein_ram_1p7e9.txt)):

* β = 1.115 (68% range 1.065–1.165), between the drift prediction (1.15)
  and the constant one (1.21). Also: the within-ω slope is +4.5 SE from zero,
  and composites predict primes to within −1.30 SE.
* **P322 held:** β is 2.3 half-widths above 1 on this range.
* **P321 held:** over eight ranges from 2·10⁵ to 1.7·10⁹, the free line
  β = a + k·d^{−1/6} gives a = 0.97 ± 0.10 and k = 5.3 ± 2.4 (χ² 6.1 on
  6 df).
* The drift-to-1 model (k = 4.65 ± 0.70, χ² 6.1 on 7 df) is now preferred
  over a constant β (1.18, χ² 10.9 on 7 df) by Δχ² = 4.8.

Revised reading of §175–§189: per prime factor, the Eisenstein deficit
carries the Taniguchi–Thorne ramified ratio r(p). Its effective exponent is
above 1 at accessible d (1.3 near 10⁷, 1.1 near 1.5·10⁹) and falls like
d^{−1/6}, toward the first-order value 1 (asymptote 0.97 ± 0.10). This is
what one second-order term ∝ ∏r(p)²·d^{−1/3} would do. That term is a
heuristic guess, not derived. So the "unexplained β ≈ 1.2" is, on present
evidence, a finite-d effect and not a new asymptotic exponent.

*Exploratory follow-up, on seen numbers only.* If the fading term is
A·B·∏r(p)²·d^{−1/3}, then the coefficient for primes (L ≈ 0) should drift too,
as c_p = A(1 + B·d^{−1/6}) with B ≈ 4.7. The five prime-cell values from
§177, §182 and §187–§189 give B = 2.8 ± 2.5. That is consistent with 4.7 and
also with 0. So it does not tell apart a term that vanishes at L = 0 from
one that does not. Breuer–Punch's fit up to 10¹¹ (0.148·p^{−1/6} for
primes) would be the sharper constraint. Their per-range residuals are not
available here.

A sharper constraint comes from data already in hand. §149's four prime bins
over 10⁶ < p ≤ 2·10⁸ gave 0.146, 0.150, 0.147 and 0.159. Those are flat or
rising, whereas B = 4.7 would make them fall by about 12% from the lowest bin
to the highest. So if a second-order term explains the fading β, it must
nearly vanish for primes. An example would be one ∝ ∏r(p)·(∏r(p) − 1) in
place of ∏r(p)². That is a constraint on the form, not a derivation.

## 190 · Why the unit index is 1 or 3, in Lean (proved; budget exceeded)

[Pre-registered](PREREG-190.md). [Phase190.lean](Phase190.lean) proves two
facts for d ≡ 5 mod 8 and x, y odd:

* `half_cube_integral`: 8 ∣ x³ + 3xy²d and 8 ∣ 3x²y + y³d. So
  ((x + y√d)/2)³ ∈ ℤ[√d].
* `half_sq_not_integral`: ¬ 4 ∣ x² + y²d. So the square is not in ℤ[√d].

Together they say that a half-integer class in (O_K/2)* has order exactly 3,
so [O_K*: ℤ[√d]*] ∈ {1, 3}. This is the fact behind every Eisenstein phase.
Axioms: propext, Classical.choice, Quot.sound.

**The kill fired by rule:** `half_cube_integral` needed 4 failed compiles
against a budget of 3. The failures were a looping `simp`, a cast mismatch in
the divisibility rewrite, and twice the ℤ → ZMod 8 reduction lemma (a
pattern that did not match, then a wrong lemma name). The final proof came
after the budget ran out and is recorded as such. `half_sq_not_integral`
compiled on the first try.

Run `lake env bash MovingFrames/check.sh` from the repository root.
