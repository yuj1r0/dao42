# Dao De Jing 42 as a theorem about number: technical reference

> 道生一，一生二，二生三，三生萬物。
>
> *The Dao produced One; One produced Two; Two produced Three; Three produced All things.*
> (tr. James Legge, 1891)

This repository reads the verse as a statement about how numbers come into existence, states
that reading as an axiom system, and proves in Lean 4 that the axioms are satisfied.

- **Axioms.** There are four operations on a set of numbers, one per line of the verse:
  *positing*, *difference*, *coupling*, *casting*. The axioms do not say what the operations are.
  They say that the four together produce every number, and that none of the four can be dropped.
- **Theorem.** On $`\mathbb{C}`$ the axioms hold when positing is adjunction (of the units
  $`1`$ and $`i`$), difference is $`x-y`$, coupling is the ratio $`x/y`$, and casting is the
  limit of a sequence. Addition and multiplication are derived operations.
- **Use.** The abstract machine is a proof principle. It gives a rigidity theorem with no
  operation ever defined, the symmetry $`i\leftrightarrow -i`$ as a corollary, and Cauchy's
  functional equation without climbing the ladder
  $`\mathbb{N}\to\mathbb{Z}\to\mathbb{Q}\to\mathbb{R}`$ again.

Everything is checked by Lean against Mathlib, with no `sorry` and no axioms beyond Lean's three
standard ones. This is the technical companion to the article in [`README.md`](README.md). A typeset version is in [`reference.pdf`](reference.pdf).

| File | Content |
|---|---|
| [`Dao42/Basic.lean`](Dao42/Basic.lean) | the axioms, the model, Theorems 1 and 2 (the compact core) |
| [`Dao42/Conjecture.lean`](Dao42/Conjecture.lean) | the conjecture in four lines, `dao_de_jing_42` (see the article) |
| [`Dao42/FurtherAxes.lean`](Dao42/FurtherAxes.lean) | a third posited unit $`j`$: the same operations produce the quaternions |
| [`Dao42/UseCases.lean`](Dao42/UseCases.lean) | Theorems 3 and 4 |
| [`Dao42/Supplement.lean`](Dao42/Supplement.lean) | the standard theorems S1–S9 behind the reading |
| [`Dao42/Order.lean`](Dao42/Order.lean) | Proposition 2.1: the eight combinations of steps, casting last |
| [`Dao42/Turning.lean`](Dao42/Turning.lean) | Proposition 3.2: on three axes the twin is reached by turning |
| [`Dao42/Chapter1.lean`](Dao42/Chapter1.lean) | the appendix: one line of chapter 1 under its two punctuations |

## 1. The reading

| Line | Step | Abstract operation | In the model on $`\mathbb{C}`$ |
|---|---|---|---|
| 道生一 | positing | a set $`U`$ of units | adjunction: $`U=\{1,i\}`$ |
| 一生二 | difference | $`\delta : N\times N\to N`$ | $`\delta(x,y)=x-y`$ |
| 二生三 | coupling | $`\kappa : N\times N\to N`$ | $`\kappa(x,y)=x/y`$ |
| 三生萬物 | casting | $`\Lambda\subseteq N^{\mathbb{N}}\times N`$ | $`(u,x)\in\Lambda`$ iff $`u_n\to x`$ |

"One", "Two", "Three" are not the numbers $`1,2,3`$. They count the steps in play: a posited
unit; a unit and difference; a unit, difference and a second operation coupled to it.

*Positing* is the step that cannot be computed. A unit is put into existence by decision:
first $`1`$, out of nothing, and later $`i`$, which lies on no axis that $`1`$ generates.

## 2. The axioms

**Definition 1 (steps).** A *step system* on a set $`N`$ is a quadruple
$`S=(U,\delta,\kappa,\Lambda)`$ with $`U\subseteq N`$, maps $`\delta,\kappa:N\times N\to N`$ and
a relation $`\Lambda\subseteq N^{\mathbb{N}}\times N`$.

**Definition 2 (produced numbers).** $`\langle S\rangle\subseteq N`$ is the smallest set such
that

```math
\begin{aligned}
&\text{(P1)}\quad U\subseteq\langle S\rangle,\\
&\text{(P2)}\quad x,y\in\langle S\rangle \;\Longrightarrow\; \delta(x,y)\in\langle S\rangle,\\
&\text{(P3)}\quad x,y\in\langle S\rangle \;\Longrightarrow\; \kappa(x,y)\in\langle S\rangle,\\
&\text{(P4)}\quad u_n\in\langle S\rangle\ \text{for all } n,\ (u,x)\in\Lambda \;\Longrightarrow\; x\in\langle S\rangle .
\end{aligned}
```

A step is *switched off* as follows: $`S[U']`$ replaces the units by $`U'`$;
$`S^{-\delta}`$ and $`S^{-\kappa}`$ replace $`\delta`$, respectively $`\kappa`$, by the first
projection $`(x,y)\mapsto x`$; $`S^{-\Lambda}`$ replaces $`\Lambda`$ by $`\varnothing`$.

**Definition 3 (the axioms).** $`S`$ *satisfies the verse* if

```math
\begin{aligned}
&\text{(V1)}\quad \langle S\rangle = N &&\text{(the four steps create all numbers)}\\
&\text{(V2)}\quad \exists\,a\in U:\ U\setminus\{a\}\neq\varnothing,\ \ a\notin\langle S[U\setminus\{a\}]\rangle &&\text{(positing yields a new axis)}\\
&\text{(V3)}\quad \langle S^{-\delta}\rangle\neq N &&\text{(difference is needed)}\\
&\text{(V4)}\quad \langle S^{-\kappa}\rangle\neq N &&\text{(coupling is needed)}\\
&\text{(V5)}\quad \langle S^{-\Lambda}\rangle\neq N &&\text{(casting is needed)}
\end{aligned}
```

**Lemma 0 (nothing from nothing).** If $`U=\varnothing`$ then
$`\langle S\rangle=\varnothing`$, for any $`\delta,\kappa,\Lambda`$.

**Induction principle.** By Definition 2, a set $`C\subseteq N`$ that contains $`U`$ and is
closed under (P2)–(P4) contains $`\langle S\rangle`$. Every proof below is an application of this
one principle.

## 3. The model

For $`U\subseteq\mathbb{C}`$ let

```math
M(U)=\bigl(U,\ (x,y)\mapsto x-y,\ (x,y)\mapsto x/y,\ \{(u,x): u_n\to x\}\bigr).
```

Division is total, with $`x/0=0`$, as in Lean. Nothing below depends on that convention.

**Lemma 1 (derived operations).** If $`1\in U`$, then $`\langle M(U)\rangle`$ is closed under
addition and multiplication and contains $`\mathbb{R}`$.

*Proof.* $`0=1-1`$, $`-x=0-x`$, $`x+y=x-(0-y)`$ and $`xy=x/(1/y)`$. Induction gives
$`\mathbb{N}`$, negation gives $`\mathbb{Z}`$, ratios give $`\mathbb{Q}`$, and every real number
is the limit of a sequence of rationals. $`\square`$

**Theorem 1 (the tower).**

```math
\langle M(\varnothing)\rangle=\varnothing,\qquad
\langle M(\{1\})\rangle=\mathbb{R},\qquad
\langle M(\{1,i\})\rangle=\mathbb{C}.
```

In particular $`i\notin\langle M(\{1\})\rangle`$: the imaginary unit cannot be defined from
$`1`$ by difference, ratio and limit. It has to be posited.

*Proof.* The first equality is Lemma 0. For the second, $`\supseteq`$ is Lemma 1, and
$`\subseteq`$ holds because $`\mathbb{R}`$ contains $`1`$, is closed under difference and ratio,
and is a closed subset of $`\mathbb{C}`$. For the third, write
$`z=\operatorname{Re}z+(\operatorname{Im}z)\,i`$ and use Lemma 1. $`\square`$

**Theorem 2 (Dao De Jing 42).** $`M(\{1,i\})`$ satisfies (V1)–(V5).

*Proof.* (V1) and (V2), with $`a=i`$, are Theorem 1. For each of the other three, the table
gives a set that contains $`1`$ and $`i`$, is preserved by the remaining steps, and misses a
number. $`\square`$

| Step switched off | Invariant set | A number that is not produced |
|---|---|---|
| difference | the unit circle $`\lvert z\rvert=1`$ | $`0`$ |
| coupling | the Gaussian integers $`\mathbb{Z}[i]`$, closed and discrete | $`1/2`$ |
| casting | $`\mathbb{Q}(i)`$, the numbers $`a+bi`$ with $`a,b\in\mathbb{Q}`$ | $`\sqrt2`$ |

Read downwards, the table says what each step contributes: difference opens the additive
direction, coupling turns integers into ratios, casting turns ratios into the continuum, and
positing $`i`$ turns the line into the plane.

**Remark (ratio, not product).** With $`\kappa(x,y)=xy`$ in place of $`x/y`$, (V1) fails:
only Gaussian integers are produced (`product_not_enough`). Ratio stands to multiplication as
difference stands to addition, and Lemma 1 recovers each operation from its comparison form.

**Proposition 2.1 (the order of the steps).** Keep the posit $`\{1,i\}`$ and switch each of
difference, coupling and casting on or off. The eight step systems produce:

| Difference | Coupling | Casting off | Casting on |
|---|---|---|---|
| off | off | $`\{1,i\}`$ | $`\{1,i\}`$ |
| off | on | $`\{1,-1,i,-i\}`$ | $`\{1,-1,i,-i\}`$ |
| on | off | $`\mathbb{Z}[i]`$ | $`\mathbb{Z}[i]`$ |
| on | on | $`\mathbb{Q}(i)`$ | $`\mathbb{C}`$ |

In the first three rows the two columns are equal. Casting produces a new number only when
difference and coupling are both on.

*Proof.* For $`\subseteq`$: each of $`\{1,i\}`$, $`\{1,-1,i,-i\}`$ and $`\mathbb{Z}[i]`$ is a
closed subset of $`\mathbb{C}`$, contains the posit, and is preserved by the difference or the
coupling that is on in its row. Being closed, it is preserved by casting as well. The set
$`\mathbb{Q}(i)`$ is the invariant of Theorem 2. For $`\supseteq`$: $`-i=1/i`$ and
$`-1=(-i)/i`$ give the second row. $`0=1-1`$, $`-x=0-x`$ and $`x+y=x-(0-y)`$ give every
$`a+bi`$ with $`a,b\in\mathbb{Z}`$. With coupling also on, $`xy=x/(1/y)`$ and ratios of integers
give every $`a+bi`$ with $`a,b\in\mathbb{Q}`$. The last entry is Theorem 1. $`\square`$

Theorem 2 says that no step can be dropped. Proposition 2.1 says in addition that casting
cannot come earlier. The three steps can be switched on in six orders. In four of them some
step produces nothing: casting first (two orders), casting after difference alone, and casting
after coupling alone. In the other two every step produces a new number:

| Order | New number at each step |
|---|---|
| difference, coupling, casting | $`0`$, $`1/2`$, $`\sqrt2`$ |
| coupling, difference, casting | $`-i`$, $`0`$, $`\sqrt2`$ |

The first is the order of the verse. Difference and coupling can be exchanged, and casting is
last in both (`cast_must_be_last`, `road_differ_first`, `road_ratio_first`). The count over the
six orders is read off from these three statements. It is not a separate Lean theorem.

Two further remarks. The four numbers produced by coupling alone are exactly the Gaussian
integers on the unit circle (`fourUnits_eq`): the numbers that satisfy both of the first two
invariants in the table of Theorem 2. And read in reverse, the proposition is about giving
steps up: a descent from $`\mathbb{C}`$ in which every step given up loses a number has to give
up casting first.

## 4. Use cases: the machine as a proof principle

**Definition 4.** Let $`S`$ and $`T=(U',\delta',\kappa',\Lambda')`$ be step systems on $`N`$
and $`M`$. A map $`f:N\to M`$ *respects the steps* if

```math
f(\delta(x,y))=\delta'(f(x),f(y)),\qquad
f(\kappa(x,y))=\kappa'(f(x),f(y)),\qquad
(u,x)\in\Lambda\ \Longrightarrow\ (f\circ u,\,f(x))\in\Lambda' .
```

**Theorem 3 (rigidity).** Suppose $`\langle S\rangle=N`$ and casting in $`T`$ is single-valued
(a sequence casts at most one number). If $`f,g:N\to M`$ respect the steps and agree on the
posited units $`U`$, then $`f=g`$.

*Proof.* The set of $`x`$ with $`f(x)=g(x)`$ contains $`U`$ and is closed under (P2)–(P4).
$`\square`$

No operation is defined in this statement or in its proof, and Lean reports that the proof
uses no axiom except `Quot.sound`. A map that respects the steps has exactly as much freedom as
the posit leaves it.

**Corollary 3.1 (the twin).** Let $`f:\mathbb{C}\to\mathbb{C}`$ be continuous with
$`f(x-y)=f(x)-f(y)`$, $`f(x/y)=f(x)/f(y)`$ and $`f(1)=1`$. Then $`f(x)=x`$ for every real
$`x`$, and $`f`$ is the identity or complex conjugation, according to whether $`f(i)=i`$ or
$`f(i)=-i`$.

*Proof.* $`f(i)^2=f(i^2)=f(-1)=-1`$, so $`f(i)=\pm i`$. The identity and conjugation respect the
steps, so Theorem 3 with $`U=\{1,i\}`$ applies. For real $`x`$ use the induction principle on
$`M(\{1\})`$ and Theorem 1. $`\square`$

With the single unit $`1`$ there is no freedom and the line has no symmetry. With the second
unit there is one choice, $`i`$ or $`-i`$, and exactly one symmetry. Respect for casting, that
is continuity, cannot be omitted: without it $`\mathbb{C}`$ has many other field automorphisms
(a classical consequence of the axiom of choice, not formalized here).

**Proposition 3.2 (the twin on three axes).** Take the four steps on the quaternions with the
units $`1,i,j`$ posited, as in [`Dao42/FurtherAxes.lean`](Dao42/FurtherAxes.lean). For real
$`\theta`$ put $`u_\theta=\cos(\theta/2)+\sin(\theta/2)\,j`$ and
$`T_\theta(x)=u_\theta\,x\,u_\theta^{-1}`$. Then

1. every $`T_\theta`$ respects the steps, and $`T_\theta(1)=1`$;
2. for every $`x`$ the map $`\theta\mapsto T_\theta(x)`$ is continuous;
3. $`T_0`$ is the identity;
4. $`T_\pi(a+bi)=a-bi`$ for all real $`a`$ and $`b`$.

*Proof.* $`u_\theta\neq 0`$, because $`\cos^2(\theta/2)+\sin^2(\theta/2)=1`$. For a nonzero
quaternion $`u`$ the map $`x\mapsto uxu^{-1}`$ preserves differences and ratios, is continuous,
and fixes $`1`$. This is (1). The quaternion $`u_\theta`$ depends continuously on $`\theta`$,
which gives (2). Finally $`u_0=1`$ and $`u_\pi=j`$, and $`j\,i\,j^{-1}=-i`$. $`\square`$

By Corollary 3.1 the plane of $`1`$ and $`i`$ has two symmetries, the identity and the twin,
and nothing between them. By (4) the map $`T_\pi`$ restricted to that plane is the twin. So
once the third unit is posited, the identity and the twin are the two ends of one continuous
family of symmetries.

This is the other side of `price_of_the_third_axis`. The third axis costs commutativity, and
it is because $`ux\neq xu`$ that $`x\mapsto uxu^{-1}`$ is not the identity.

Quaternion conjugation is not a symmetry of the steps. It reverses products, so it does not
respect ratio: $`\overline{i/j}\neq\overline{i}/\overline{j}`$ (`star_not_respects_ratio`). On
three axes the twin extends as a turn and not as conjugation.

**Theorem 4 (Cauchy's functional equation).** Let $`f:\mathbb{C}\to\mathbb{C}`$ be continuous
and additive, $`f(x+y)=f(x)+f(y)`$. The set of scalars that $`f`$ commutes with,

```math
A_f=\{a\in\mathbb{C} : f(ay)=a\,f(y)\ \text{for all } y\},
```

is closed under difference, ratio and limit. Hence

1. $`\mathbb{R}\subseteq A_f`$: $`f`$ is real-linear;
2. if $`i\in A_f`$ then $`A_f=\mathbb{C}`$ and $`f(z)=z\,f(1)`$ for all $`z`$.

*Proof.* $`1\in A_f`$, and closure is three short computations. Then (1) is Theorem 1 for
$`U=\{1\}`$ and (2) is Theorem 1 for $`U=\{1,i\}`$. $`\square`$

The usual proof climbs from integers to rationals to reals by hand. Here that climb is
Theorem 1, done once. Part (2) is the algebraic core of the Cauchy–Riemann equations:
real-linearity is free, and complex-linearity costs a single check at the posited unit.

## 5. Supplement: the standard theorems behind the reading

These are restated in Lean so that the reading can be checked line by line. S2 (first part), S3,
S5 and S9 are proved in the file; the others are direct citations of Mathlib.

**一生二: one atom.**

- **S1** (`one_atom`). $`(\mathbb{N},+)`$ is generated by the single element $`1`$.

**二生三: infinitely many atoms, and the coupling.**

- **S2** (`prime_mem_of_closure_eq_top`, `primes_infinite`). Every set that generates
  $`(\mathbb{N},\times)`$ contains every prime, and there are infinitely many primes.
- **S3** (`coupling_is_mul`). If $`f:\mathbb{N}\times\mathbb{N}\to\mathbb{N}`$ satisfies
  $`f(a+b,c)=f(a,c)+f(b,c)`$, $`f(a,b+c)=f(a,b)+f(a,c)`$ and $`f(1,1)=1`$, then
  $`f(a,b)=ab`$. Distributivity is the whole of the coupling between the two operations.

**三生萬物: everything is cast from the primes.**

- **S4** (`cast_from_primes`, `cast_unique`). Every $`n\geq1`$ equals
  $`\prod_p p^{v_p(n)}`$, and the exponents $`v_p(n)`$ determine $`n`$.
- **S5** (`rat_cast_unique`). A positive rational $`q`$ is determined by its integer exponents
  $`v_p(q)=v_p(\operatorname{num}q)-v_p(\operatorname{den}q)`$.
- **S6** (`shadows`, Ostrowski). Every nontrivial absolute value on $`\mathbb{Q}`$ is
  equivalent to the real one or to the $`p`$-adic one for exactly one prime $`p`$. So
  $`\mathbb{Q}`$ has one completion per prime and one more at infinity, the real line.

**道生一: adjunction.**

- **S7** (`adjoinI`). For every $`\mathbb{R}`$-algebra $`A`$, the $`\mathbb{R}`$-algebra maps
  $`\mathbb{C}\to A`$ correspond bijectively to the elements $`a\in A`$ with $`a^2=-1`$. This is
  the universal property of adjoining a square root of $`-1`$.
- **S8** (`twin`, `no_twin_on_the_line`). The only $`\mathbb{R}`$-algebra endomorphisms of
  $`\mathbb{C}`$ are the identity and conjugation, and the only ring endomorphism of
  $`\mathbb{R}`$ is the identity. These are the algebraic counterparts of Corollary 3.1:
  $`\mathbb{R}`$-linearity takes the place of continuity for $`\mathbb{C}`$, and
  $`\mathbb{R}`$ needs no hypothesis at all.
- **S9** (`no_order`). $`\mathbb{C}`$ admits no linear order compatible with its ring
  structure. That is the price of the second axis.

**Remark (the posit is forced only once).** $`\mathbb{C}`$ is algebraically closed, so no
polynomial equation forces a further posit. This is Mathlib's `Complex.isAlgClosed`; it is not
restated in these files, to keep their imports light.

## 6. What is and is not claimed

- **The mathematics is proved; the reading is a choice.** Lean checks Lemmas 0 and 1, Theorems
  1–4, Propositions 2.1 and 3.2, S1–S9, and P1–P6 of the appendix. It cannot check that this is
  what the verse means. The reading is exactly Definitions 1–3, and anyone can inspect them.
- **The interpretation is an axiom system, not an assumption.** In Lean the axioms are the
  fields of the structure `Dao42.Verse`, in the sense of "the group axioms". The theorem
  `verse42` constructs a model, so nothing is postulated with the `axiom` keyword, and
  `#print axioms Dao42.verse42` lists only `propext`, `Classical.choice` and `Quot.sound`.
- **Existence, not uniqueness.** `exists_verse` says that four such operations exist. It does
  not say that difference, ratio and limit are the only ones.
- **"All numbers" means $`\mathbb{C}`$.** The $`p`$-adic completions of S6 are other castings
  of $`\mathbb{Q}`$ and are not produced by the model, whose casting is the usual limit.
- **The theorems are classical.** Nothing here is new mathematics. What is new is the
  packaging: one inductive definition from which the standard facts follow uniformly.
- **Proposition 3.2 constructs a path and classifies nothing.** It is not proved here that
  every symmetry of the steps on $`\mathbb{H}`$ is a rotation.
- **Chapter 1 is compared, not modelled.** The appendix compares two ways of writing one line.
  It gives no model of chapter 1, and it does not say which punctuation is right.

## 7. Correspondence with the Lean files

| Here | Lean |
|---|---|
| Definitions 1, 2, 3 | `Steps`, `Produced`, `Verse` |
| switching off | `Steps.withPosit`, `Steps.noDiffer`, `Steps.noCouple`, `Steps.noCast` |
| induction principle, Lemma 0 | `Produced.mem`, `nothing_from_nothing` |
| $`M(U)`$, Lemma 1 | `model U`, `Model.add`, `Model.mul`, `Model.ofReal` |
| Theorem 1 | `nothing_from_nothing`, `one_axis`, `I_not_from_one`, `two_axes` |
| Theorem 2 | `verse42`, `exists_verse` |
| the three invariants | `norm_eq_one_of_noDiffer`, `gaussInt_of_noCouple`, `ratPts_of_noCast` |
| Definition 4, Theorem 3 | `Respects`, `rigidity` |
| Corollary 3.1 | `id_or_conj`, `fixes_real` |
| Theorem 4 | `homogeneous_of_produced`, `cauchy`, `linear_of_commutes_I` |
| Proposition 2.1, the table | `one_iff`, `ratio_iff`, `two_iff`, `three_iff`, `oneCast_iff`, `ratioCast_iff`, `twoCast_iff` |
| Proposition 2.1, the orders | `cast_must_be_last`, `road_differ_first`, `road_ratio_first`, `fourUnits_eq` |
| Proposition 3.2 | `turn`, `turn_respects`, `continuous_turn`, `turn_zero`, `turn_pi_plane`, `twin_by_turning`, `star_not_respects_ratio` |
| Definition 5 | `Core`, `SigA`, `SigB`, `ReadingA`, `ReadingB` |
| P1, P2 | `readingA_free`, `readingA_allows_one`, `readingB_separates`, `readingB_possible_iff` |
| P3 | `Joint`, `independent` |
| P4 | `PlainBridge`, `plain_bridge_clash`, `plain_bridge_possible` |
| P5 | `WuIsNoName`, `nameless_iff_only_wu`, `wu_is_no_name_agree`, `wu_is_no_name_possible`, `no_way_back` |
| P6 | `SigB'`, `ReadingB'`, `readingB'_free` |

The names for the appendix are in the namespace `Dao1`. All the others are in `Dao42`.

## 8. Building

Lean `v4.36.0` and Mathlib `v4.36.0` are pinned in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # checks all eight files
```

To see what a theorem rests on, add `#print axioms Dao42.verse42` to any file that imports
`Dao42`.

## Appendix. A line with two punctuations: chapter 1

Sections 1–5 read four lines of chapter 42. We know of no dispute about how those lines are
punctuated, so there the only freedom is in the modelling. The second line of chapter 1 is
different. The text has no punctuation,

> 無名天地之始有名萬物之母

and it is read in two ways, both attested in the commentaries.

- **Reading A.** 無，名天地之始；有，名萬物之母。 *Non-being (無) names the beginning of heaven
  and earth; being (有) names the mother of all things.*
- **Reading B.** 無名，天地之始；有名，萬物之母。 *The nameless is the beginning of heaven and
  earth; the named is the mother of all things.*

The choice has to be made before any modelling starts. This appendix writes each reading as a
formula and asks how the two formulas are related. It does not model chapter 1 in numbers, it
does not say which punctuation is right, and it uses nothing from Sections 2–5. The Lean file
is [`Dao42/Chapter1.lean`](Dao42/Chapter1.lean), which imports none of the other files.

**Definition 5 (two vocabularies).** Fix a set $`T`$ of things and two elements of it: $`b`$,
the beginning of heaven and earth (天地之始), and $`m`$, the mother of all things (萬物之母).

- *Reading A* adds two elements $`w,y\in T`$, for 無 and 有, and a relation
  $`\nu\subseteq T\times T`$, where $`\nu(n,x)`$ says that $`n`$ names $`x`$. The reading is
  $`\nu(w,b)\wedge\nu(y,m)`$.
- *Reading B* adds one subset $`P\subseteq T`$, the named things. The reading is
  $`b\notin P\wedge m\in P`$.

The two formulas have $`b`$ and $`m`$ in common and nothing else. Whether the readings are
equivalent cannot even be asked until something relates $`\nu`$ to $`P`$.

**What each reading says about the two things.**

- **P1** (`readingA_free`, `readingA_allows_one`). Reading A puts no condition on $`b`$ and
  $`m`$: for every $`(T,b,m)`$ there are $`w,y,\nu`$ for which it holds. It is consistent with
  $`b=m`$ and $`w\neq y`$, one thing under two names.
- **P2** (`readingB_separates`, `readingB_possible_iff`). Reading B implies $`b\neq m`$, since
  $`b\notin P`$ and $`m\in P`$. Conversely, if $`b\neq m`$ then $`P=\{m\}`$ makes it hold. So
  reading B can be added to $`(T,b,m)`$ if and only if $`b\neq m`$.

Written this way, reading B separates the beginning from the mother and reading A does not.

**The two readings side by side.** Take both vocabularies over the same $`(T,b,m)`$. The
relation between the readings depends on what is assumed to link $`\nu`$ and $`P`$.

| Linking assumption | Relation between the readings | |
|---|---|---|
| none | independent | P3 |
| $`x\in P\iff\exists n,\ \nu(n,x)`$: to be named is to have a name | A refutes B | P4 |
| $`x\in P\iff\exists n\neq w,\ \nu(n,x)`$: 無 does not count as a name | A implies B under two side conditions; B does not imply A | P5 |

- **P3** (`independent`). With no linking assumption, each of the four combinations of reading
  A true or false and reading B true or false has a model on two points.
- **P4** (`plain_bridge_clash`, `plain_bridge_possible`). Under the first assumption reading A
  implies that reading B fails: $`\nu(w,b)`$ gives $`b\in P`$. Calling the beginning 無 gives
  it a name. The assumption and reading A have a common model, so the statement is not vacuous.
- **P5** (`nameless_iff_only_wu`, `wu_is_no_name_agree`, `wu_is_no_name_possible`,
  `no_way_back`). Under the second assumption, $`b\notin P`$ if and only if nothing other than
  $`w`$ names $`b`$. So if nothing other than $`w`$ names $`b`$, and $`y\neq w`$, then reading
  A implies reading B. These hypotheses have a common model. The converse fails: there is a
  model of the assumption in which reading B holds and reading A does not.

**Reading B with two objects.**

- **P6** (`readingB'_free`). Reading B can also be written with 無名 and 有名 as two elements
  $`a,c\in T`$, as $`a=b\wedge c=m`$. For every $`(T,b,m)`$ there are such $`a`$ and $`c`$. In
  this form the reading says nothing until something relates $`a`$ to namelessness.

**Conclusion.** Whether the two punctuations agree, conflict or are independent is decided by
the linking assumption, and the linking assumption is not in the text.

**Remark (the statements are a choice).** Definition 5 is one way of writing each reading, and
the two linking assumptions are two among many. The header of
[`Dao42/Chapter1.lean`](Dao42/Chapter1.lean) records where the two vocabularies come from. As in
Section 6, Lean checks P1–P6 and cannot check that Definition 5 is what the line means.
