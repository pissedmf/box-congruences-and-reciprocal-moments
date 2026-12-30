# Landmark results in Box and Beyond

A sequence can pass every ordinary pair test and still fail at order four. A random sum can have an interval of possible values even when one choice of digit probabilities gives it no bounded density. A polynomial can yield many parameters but far fewer distinct number fields. These are three reasons the papers count more than individual solutions.

[Printable overview (3 pages)](ResearchHighlights.pdf) · [Quadratic sequences](#higher-correlations) · [Random series](#random-series) · [Boxes](#products-in-boxes) · [Spheres](#spherical-lattice-points) · [Twists and fields](#distinct-twists) · [Other advances](#other-advances)

**How to read the claims.** The links on the authors’ names lead to the original questions. The theorem links open the relevant pages of the two Hexagon preprints. The proof guides show what Lean proves and which hypotheses it takes as arguments. These are the project’s proposed resolutions. The identification with earlier questions and the applicability of the inputs remain open to independent review.

**Two different kinds of input matter.** The pair law and billiard results use specific published estimates. The geometric results marked **(V)** require a fixed-pair truncated height inequality and the indicated models and comparisons. We use [the upstream Vojta work](box-congruences-and-moments/INPUTS.md) as an input. A Lean proof of an implication does not construct its hypotheses. See the [Beyond input list](beyond-box-congruences/INPUTS.md) for the precise dependencies.

## Higher correlations

**[Rudnick, Sarnak and Zaharescu, equation (1.5)](https://www.math.tau.ac.il/~rudnick/papers/rsz.pdf#page=2) · Counterexample to the all-orders prediction.** Consider the fractional parts of $\alpha n^2$. The paper constructs a set of coefficients of Hausdorff dimension $3/4$ with both proposed arithmetic properties. Each coefficient has type $2+\varepsilon$ for every $\varepsilon>0$, and the squarefree parts of its convergent denominators $q$ have size $q^{1-o(1)}$.

* On this same set, ordinary pairs have the Poisson limit for every admissible test. The centered pair counts also have the expected asymptotic at every scale $N^{-\sigma}$ with $0<\sigma<6/5$.
* For a fixed smooth test the fourth correlation has a limsup strictly above its Poisson integral. For each order $k\ge5$ a suitable test has infinite limsup.

The construction forces repeated clusters while excluding excessively good rational approximations. A dimension bound then removes the coefficients where the pair law could fail. This leaves the third-order question, nearest-neighbour spacing and random-window statistics separate.

[Beyond, Theorem 4.8](https://hexagonmath.org/pdf/2612.09630v1#page=80) · [Construction](beyond-box-congruences/guide#step-counter) · [Simultaneous conclusion](beyond-box-congruences/guide#step-simul) · **No external estimate in the Lean proof**

## Random series

**[Peres, Simon and Solomyak, Question 1](https://arxiv.org/pdf/math/0502200#page=20) · Sharp interval threshold.** Take $M\ge2$ distinct real digits and independent, identically distributed positive multipliers $Y_i$ with absolutely continuous law, $\mathbb E|\log Y_1|<\infty$ and $\chi=-\mathbb E\log Y_1>0$. Put $P_0=1$ and $P_i=Y_1\cdots Y_i$. For the series $\sum_{i\ge1}d_iP_{i-1}$ and the version with weights $P_{i-1}-P_i$, the paper gives two thresholds.

* The set of all digit sums contains an interval almost surely exactly when $\log M>\chi$. At or below the threshold, it has Lebesgue measure zero almost surely.
* With i.i.d. digits independent of the multipliers and largest digit probability $p_*$, the conditional law has a bounded density almost surely exactly when $-\log p_*>\chi$. Above that threshold the density is Hölder continuous.

For binary digits and $Y=U^{1/\theta}$ with $U$ uniform on $(0,1)$, the interval threshold is $\theta>1/\log 2$.

[Beyond, Theorem 5.57](https://hexagonmath.org/pdf/2612.09630v1#page=188) · [Corollaries 5.59 and 5.60](https://hexagonmath.org/pdf/2612.09630v1#page=189) · [Proof and boundary case](beyond-box-congruences/guide#step-density) · **No external estimate in the Lean proof**

## Quadratic pairs

**[Heath-Brown, Conjecture 1](https://arxiv.org/pdf/0904.0714#page=2) · A larger range of coefficients.** For every irrational $\alpha$ with irrationality exponent $\mu(\alpha)<3$, the claimed count of $1\le m<n\le N$ satisfying $\|\alpha(n^2-m^2)\|\le s/N$ is $sN+o(N)$ for each fixed $s>0$. This includes the exponent-two conjecture. The proof also handles moving arcs of length $c/N$. It factors the difference of two squares and controls products in a rational arc.

**What happens at exponent three?** For convergent denominators $q_n$ and $g(q)=\sum_{d\mid q}\varphi(d)/d$, the paper gives a necessary and sufficient condition for any irrational coefficient to obey the ordinary pair law.

$$
g(q_n)^3\frac{q_{n+1}}{q_n^2}\longrightarrow 0.
$$

Two exponent-three examples give opposite answers. The necessity proof is direct. Sufficiency adds a unit-rectangle estimate from Shparlinski to the [two published estimates](beyond-box-congruences/rectangles.md#inputs-to-this-theorem) of Dusart and of Chan, Koymans, Pagano and Sofos used for the first result. Neither argument uses (V).

[Beyond, Corollary 4.2](https://hexagonmath.org/pdf/2612.09630v1#page=65) · [Pair proof](beyond-box-congruences/quadratic.md) · [Theorem 4.5](https://hexagonmath.org/pdf/2612.09630v1#page=73) · [Criterion and examples](beyond-box-congruences/endpoint.md)

## Restricted divisors

**[Truelsen, Conjecture 2.2](https://arxiv.org/pdf/0908.4389#page=6) · Signed residue windows.** For $b,s>0$, $0<\delta<1/2$, reduced $a/q$ and $N^{1+\delta}\le q\le N^{2-\delta}$, count positive $u\le bN$, $v\le N$ with $auv\equiv r\pmod q$ for an integer $|r|\le sq/N$. The proposed uniform count is $(2sb+o(1))N$. The same two estimates give this without the extra rational-type restriction. Truelsen’s wider **Conjecture 1.2 remains open here**.

[Beyond, Theorem 4.1](https://hexagonmath.org/pdf/2612.09630v1#page=65) · [Comparison of ranges](https://hexagonmath.org/pdf/2612.09630v1#page=73) · [Proof](beyond-box-congruences/guide#step-truelsen) · [Inputs](beyond-box-congruences/rectangles.md#inputs-to-this-theorem)

## Smallest gaps

**[Aistleitner, El-Baz and Munsch, prediction (13)](https://arxiv.org/pdf/2108.02227#page=7) · Rectangular billiards.** The convergence and divergence criterion for the least gap gives the predicted infinitely-often lower envelope for almost every aspect parameter. The threshold distinguishes a factor $(\log\log N)^2$ from every smaller fixed power. The argument uses estimates of Dusart, Addario-Berry and Reed, and Ford. The upper-envelope prediction (14) remains separate.

For a different ordering problem, the paper gives an explicit Pell construction showing that the least circular gap among $\alpha n^2\bmod 1$ for $1\le n\le N$ has order $N^{-2}$ for each real quadratic irrational $\alpha$.

[Beyond, Corollary 4.44](https://hexagonmath.org/pdf/2612.09630v1#page=118) · [Comparison with (13)](https://hexagonmath.org/pdf/2612.09630v1#page=119) · [Ordering conventions and inputs](beyond-box-congruences/spacing.md) · [Pell proof](beyond-box-congruences/guide#step-pell)

## Products in boxes

**[Cilleruelo and Garaev, Conjectures 1, 2 and 4](https://arxiv.org/pdf/1007.1526#page=11) · Consequences of the conditional Box bound.** Suppose a translated box has $M=\prod_j H_j$ integer tuples in fixed dimension $n$. For any modulus $q\ge2$ and unit target $c$, Box gives, under **(V)** and the model hypotheses,

$$
\#\{x\in B:\ x_1\cdots x_n\equiv c\pmod q\}
\ll_{n,\varepsilon} M^\varepsilon(1+M/q).
$$

At volume at most $q$ the count thus grows more slowly than every fixed positive power of $M$. For separate monic polynomial factors of degrees $d_j$, replace the volume inside the parentheses by $\prod_j H_j^{d_j}$.

Here is the comparison with Section 6 of the earlier paper. It is a deduction from Corollary 1.2, so these are not three additional Lean theorems.

| Original question | Specialization at a prime $p$ |
| --- | --- |
| Conjecture 1 | Two translated intervals of length $H<p^{1/2}$ give $O_\varepsilon(H^\varepsilon)$ solutions for a fixed nonzero product. |
| Conjecture 2 | Three copies of one interval of length $H<p^{1/3}$ give the same subpower bound. For these two cases take the exponent in the corollary to be $\varepsilon/2$ and $\varepsilon/3$, respectively. |
| [Conjecture 4](https://arxiv.org/pdf/1007.1526#page=12) | For three intervals of nonzero residues each shorter than $p^{1/3}$, divide the $M$ tuples by the largest number giving one product. The number of distinct products is at least a constant times $M^{1-\varepsilon}$ for every $\varepsilon>0$. |

Their Conjecture 3 concerns exponential curves and is outside this deduction. The [companion proof](modular-hyperbolas-lean/Companion.lean) uses the Box argument to bypass the unresolved geometric alternative in the earlier modular-hyperbola project.

[Box, Corollary 1.2](https://hexagonmath.org/pdf/2612.09620v1#page=4) · [Proof guide](box-congruences-and-moments/guide#numbered-results) · [Height and model assumptions](box-congruences-and-moments/INPUTS.md)

## Reciprocal moments

**Which coefficients control cancellation?** If $m_j$ is the additive order of coefficient $c_j$ modulo $q$, the claimed sharp scale for the normalized weighted moment, after removing the squared weight norms and a subpower loss, is

$$
\max_{J\subseteq\{1,\dots,n\}}\frac{\prod_{j\in J}H_j}{\operatorname{lcm}_{j\in J}m_j}.
$$

The empty set contributes one. Keeping every subset is necessary. Under **(V)** and the model data the sharp upper bound covers prime powers, cube-free moduli, forest incidence graphs, arbitrary repetitions of a single weighted list with unit frequency, every pair of lists and specified triples. The sharp estimate for general mixed conductors remains open. The fifth-power example obstructs one proof method, leaving the bound itself possible.

[Box, Theorem 1.4](https://hexagonmath.org/pdf/2612.09620v1#page=5) · [Proposition 13.2](https://hexagonmath.org/pdf/2612.09620v1#page=54) · [Four statements over Mathlib](box-congruences-and-moments/lean/Challenge.lean) · [Solutions](box-congruences-and-moments/lean/Solution.lean)

## Spherical lattice points

Three different questions share a geometric argument. The bounds use **(V)**, the specified resolution data and a uniform curve estimate. The last row follows from the single-band theorem.

| Original question | Claimed conclusion | Paper and proof |
| --- | --- | --- |
| [Bourgain and Rudnick, cap conjecture as stated by Maffucci, Conjecture 1.5](https://arxiv.org/pdf/1611.00571#page=5) | On a two-sphere of radius $R$ in three dimensions, a cap of radius $r$ contains $O_\varepsilon((1+r)^\varepsilon(1+r^2/R))$ lattice points. The paper also treats translated quadratic surfaces. | [Theorem 5.35](https://hexagonmath.org/pdf/2612.09630v1#page=156) · [Caps](beyond-box-congruences/guide#step-caps) |
| [Zhang and Zhu, Conjecture 2.4, equation (2.2)](https://arxiv.org/pdf/2606.08650#page=5) | **One band** in dimension $d\ge3$ has at most $O_{d,\varepsilon}((1+H)R^{d-3+\varepsilon})$ points for half-width $H$, uniformly in direction and position. The separate absolute bound for $d=2$ in equation (2.1) lies outside Theorem 5.36. | [Theorem 5.36](https://hexagonmath.org/pdf/2612.09630v1#page=159) · [Bands](beyond-box-congruences/guide#step-bands) |
| [Huang and Zhang, Conjecture 2](https://arxiv.org/pdf/1902.09019) | **Straight segments** on the flat torus have $L^2$ restriction exponent $(d-3)/2+\varepsilon$ for frequency $R$. | [Corollary 5.34](https://hexagonmath.org/pdf/2612.09630v1#page=155) · [Restriction](beyond-box-congruences/guide#step-restriction) |

The cap theorem also supplies the hypothesis for Maffucci’s random-wave variance estimate. With his Theorem 1.6 as an external implication, the [Lean deduction](box-congruences-and-moments/lean/BeyondBox/SphereCaps/Maffucci.lean) gives normalized variance $O_\varepsilon(m^{-1/4+\varepsilon})$ for the stated energies [in the application](https://hexagonmath.org/pdf/2612.09630v1#page=158). The full multiple-band and general curved-restriction problems remain outside these conclusions.

## Distinct twists

**[Granville, Conjecture 1(i) and (ii)](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=3) · Count each twist once.** For separable $f\in\mathbb Z[x]$ of degree $d$, count squarefree integers $D$ of either sign with $|D|\le X$ for which $Dy^2=f(x)$ has a point with $y\ne0$. The proposed asymptotics have positive leading constants and power-saving errors.

| Point required | Degree | Leading term |
| --- | --- | --- |
| Integral | $d\ge3$ | $c_1X^{1/d}$ |
| Rational | $d\ge5$ | $c_2X^{1/(g+1)}$ with $g=\lfloor(d-1)/2\rfloor$ |

The argument counts primitive parameters, controls repeated representations and divides by the remaining symmetries. It uses **(V)**, height, lattice and symmetry data. The comparison concerns the asymptotics in Conjecture 1. With the [modular curve models](https://arxiv.org/abs/2401.14514), the same method gives a separate $X^{1/3}$ main term for quadratic fields supporting an elliptic curve with a point of exact order $13$, $16$ or $18$.

[Beyond, Theorem 6.4](https://hexagonmath.org/pdf/2612.09630v1#page=208) · [Torsion application](https://hexagonmath.org/pdf/2612.09630v1#page=216) · [Parameters](beyond-box-congruences/guide#step-gran) · [Distinct twists](beyond-box-congruences/guide#step-twists)

## New points

**[Khawaja and Siksek, Conjecture 3](https://arxiv.org/pdf/2511.15635#page=3) · All fields of fixed degree over the rationals.** Fix a smooth projective curve of genus at least two over $\mathbb Q$ and $n\ge2$. Among all degree-$n$ fields ordered by absolute discriminant, the claimed proportion generated by a point of the curve tends to zero. A point already defined over a proper subfield does not count. The argument uses **(V)**, quotient and discriminant geometry, height comparisons and a lower bound on the total number of fields. Prescribed subfamilies require their own denominator estimates.

**What the quantitative bound adds.** With those inputs, the proportion up to discriminant $X$ is $O_\varepsilon(X^{-1/2+\varepsilon})$ in degree two and $O_\varepsilon(X^{-1/(n-1)+\varepsilon})$ in every fixed degree $n\ge3$. [Barcau and Țurcaș, Theorem 1.1](https://arxiv.org/pdf/2612.34903#page=1) prove quadratic density zero unconditionally over every number field, with a logarithmic saving when ordered by relative discriminant norm.

[Khawaja and Siksek, Theorem 1](https://arxiv.org/pdf/2612.18897#page=3) give sufficient conditions for specified primitive permutation groups under $abc$ and Malle’s conjecture. [Mocanu and Țurcaș, Theorems 1.3 and 1.4](https://arxiv.org/pdf/2610.08753#page=3) bound distinct discriminants for suitable elliptic covers and prove density zero in degrees two, three and five and for primitive quartic fields.

[Beyond, Theorem 6.19](https://hexagonmath.org/pdf/2612.09630v1#page=216) · [Density deduction](https://hexagonmath.org/pdf/2612.09630v1#page=217) · [Chapter 6 comparison](beyond-box-congruences/paper/sections/new-points.tex#L252) · [New points](beyond-box-congruences/guide#step-new)

## Specialization fields

**[König and Legrand, Question 1.1](https://arxiv.org/pdf/1904.05051) · A density result for specified covers and groups.** Fix a degree-$m$ cover of the projective line over $\mathbb Q$ with source genus $g\ge2$. Count distinct isomorphism classes of connected specialization fields with absolute discriminant at most $X$. Under **(V)** and the cover, local and counting data, the claimed main term is $c_\varphi X^{1/(m+g-1)}$ with a power saving. This also treats non-Galois covers.

For a regular $G$-cover with $m$ the order of $G$, density zero among all $G$-extensions follows when the total field count has a lower exponent strictly above $1/(m+g-1)$. Even $1/m$ suffices. The paper describes how to supply this for nontrivial solvable groups and symmetric groups and treats icosahedral examples. The conclusion for every finite group would need further estimates.

[Beyond, Theorem 6.35](https://hexagonmath.org/pdf/2612.09630v1#page=228) · [Scope of the density statement](https://hexagonmath.org/pdf/2612.09630v1#page=239) · [Removing repetitions](beyond-box-congruences/guide#step-fields) · [Products of groups](beyond-box-congruences/guide#step-products)

## Icosahedral fields

**Three different counting problems.** The proposed lower bounds below have the form $\gg_\varepsilon X^{a-\varepsilon}$, ordered by the indicated absolute discriminant. They use **(V)** and additional local, geometric, prime and counting inputs. The full prediction in Malle’s conjecture remains open here.

| Objects counted | Exponent $a$ |
| --- | ---: |
| Galois extensions of $\mathbb Q$ with group $A_5$ | $11/564$ |
| Distinct discriminants of totally real quintic fields whose Galois closure has group $A_5$ | $55/188$ |
| Quadratic fields of either specified sign admitting an everywhere unramified $A_5$ extension | $55/94$ |

The last construction also yields many independent extensions over individual quadratic bases. A separate explicit quintic example verifies that an apparent ramified prime contributes to the index of an order and disappears from the field discriminant.

[Beyond, Chapter 6 and Corollary 6.60](https://hexagonmath.org/pdf/2612.09630v1#page=257) · [Lower bounds](beyond-box-congruences/guide#step-power) · [Many extensions](beyond-box-congruences/guide#step-many-fields) · [Quintic calculation](beyond-box-congruences/guide#step-quintic)

## Small points

**[Petit, Conjecture 1 and Theorem 1, arXiv v3](https://arxiv.org/pdf/2004.02500v3#page=3) · A conflict with the stated logarithmic power.** Count positive squarefree $d\le X$ for which $dy^2=x^3-x$ has a rational point with canonical height $0<\widehat h(P)\le(1/8+\alpha)\log d$. Using [Salberger’s quartic estimate off the lines](https://doi.org/10.1112/plms.12508), the paper derives a lower bound of order at least $\sqrt X(\log X)^4$ for every fixed $\alpha>0$. At $\alpha=1/240$ this is incompatible with the cubic logarithm in **that version and counting convention**. This comparison needs no (V).

[Beyond, Proposition 7.19](https://hexagonmath.org/pdf/2612.09630v1#page=303) · [Version and range](https://hexagonmath.org/pdf/2612.09630v1#page=307) · [Four harmonic sums](beyond-box-congruences/guide#step-log)

**One point and several independent points.** The one-point asymptotic reaches [through $1/88$](beyond-box-congruences/guide#step-short-point) under surface and number-field estimates, and [through $1/8$](beyond-box-congruences/guide#step-long-point) with (V) and geometric data. Above $1/8$ the [increment result through $0.1252$](beyond-box-congruences/guide#step-gain) has additional analytic assumptions and concerns the newly qualifying twists only.

For two independent points of canonical height at most $c\log X$, the proposed exponents are $\min(2c,1/3)$ for $y^2=x^3-x$ and $\min(2c,1/4)$ for $y^2=x^3-x+1$. The general formula for fixed multiplicity depends on **(V)**, the specified models, height and counting data. The examples use additional facts about the curves. The height cutoff is essential to these counts.

[Beyond, Input 7.3 and its examples](https://hexagonmath.org/pdf/2612.09630v1#page=276) · [Independent points](beyond-box-congruences/guide#step-rank) · [Assumptions by range](beyond-box-congruences/INPUTS.md#fields-and-twists)

## Other advances

* **Products and polynomial images.** For [primitive pairs on a modular hyperbola](https://hexagonmath.org/pdf/2612.09630v1#page=12) the [coprimality argument](beyond-box-congruences/guide#step-visible) combines the Box polynomial bound with a completed Kloosterman estimate. The conditional [progression bounds](beyond-box-congruences/guide#step-prog) treat bounded-doubling products at the critical scale $p^{1/\nu}$ for $\nu$ factors. With a complete character moment from Treviño the paper obtains [power cancellation](https://hexagonmath.org/pdf/2612.09630v1#page=18) on proper progressions of fixed rank and size at least $p^{1/4+\delta}$ for fixed $\delta>0$. The same geometric comparison treats [mixed norms and translated circles](beyond-box-congruences/guide#step-norm).
* **Expansion.** A [plane estimate](beyond-box-congruences/guide#step-plane) yields [near-quadratic expansion](https://hexagonmath.org/pdf/2612.09630v1#page=57) on equal-sized sets of bounded doubling for polynomials that do not factor through a single affine linear form. See the [deduction](beyond-box-congruences/guide#step-expansion).
* **Power sums.** The [weighted modular mean value estimate](https://hexagonmath.org/pdf/2612.09630v1#page=120) tracks a factor $\max(1,N^{k_j}/p)$ for each power $k_j$. The [proof](beyond-box-congruences/guide#step-mom) uses (V), geometric comparison and jet data.
* **How far the pair law extends.** [Logarithmically shorter arcs](beyond-box-congruences/thin.md) use an additional estimate of Shiu. For almost every coefficient the [metric result](beyond-box-congruences/metric.md) reaches widths $N^{-2}(\log N)^{2+\varepsilon}$. At scale $N^{-t}$, $0<t<2$, the exceptional dimension is $2t/(2+t)$, with mass transference used for the lower bound. For a fixed exponent-two coefficient, [moving centers at $t=11/10$](beyond-box-congruences/targets.md) have exceptional dimension at most $2/11$. A specified center such as zero could still be exceptional.
* **Local divisor statistics.** A [localized Titchmarsh law](beyond-box-congruences/guide#step-local) tracks several marked factors under four analytic estimates. For divisors of $n^r$, $r\ge2$, a [local density law](beyond-box-congruences/guide#step-profile) under the stated coupling and Ford and Harper estimates reaches widths $(\log X)^{-1-\delta}$ with $0\le\delta<\log(r+1)-1$. The [critical obstruction](beyond-box-congruences/guide#step-critical) explains the strict inequality.
* **Restricted prime factors.** For the [uniform approximation problem](https://hexagonmath.org/pdf/2612.09630v1#page=197), a positive homogeneous limsup is [absolute winning for one prime](beyond-box-congruences/guide#step-winning). With at least two allowed primes the [metric estimate](beyond-box-congruences/guide#step-supported) gives decay uniformly in the shift for almost every coefficient. The homogeneous question for every coefficient with primes $2$ and $3$ stays open.

## Complete indexes and attribution

[37 numbered Box results](box-congruences-and-moments/guide#numbered-results) · [32 entries for the combined Beyond paper](beyond-box-congruences/RESULTS.md) · [Box proof guide](box-congruences-and-moments/guide) · [Beyond proof guide](beyond-box-congruences/guide) · [History](history.md) · [Reproduce the checks](README.md#reproduce-the-checks)

Aditya Bhattad directed the project and credits **6.3 Astra** with the primary mathematical research. **OpenAI Codex (GPT-6)** wrote the Lean proofs, developed alternative arguments and edited the papers. The index totals count results and topics in the papers. Independent verification of the proposed resolutions remains a separate question.
