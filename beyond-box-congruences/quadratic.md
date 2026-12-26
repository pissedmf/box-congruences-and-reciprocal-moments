# Quadratic pair correlation

**Result under two published analytic inputs.** For an irrational $\alpha$ of irrationality exponent below three and every fixed $s\ge0$, the Lean development derives

$$
\lim_{N\to\infty}\frac1N
\#\left\{1\le m<n\le N:\ \exists k\in\mathbb Z,\quad
\left|\alpha(n^2-m^2)-k\right|\le\frac{s}{N}\right\}=s.
$$

The statistic uses one orientation of each pair and a **closed** centered interval. The moving-arc version gives $c/2$ for arcs of length $c/N$, uniformly over the initial position. The rectangle and general domain results use positive integer pairs without an ordering restriction.

Aditya Bhattad supplied the manuscripts and credits 6.3 Astra with the primary mathematical research. The argument starts from the revised manuscript B03. OpenAI Codex (GPT-6) developed the Lean implementation and alternative arguments for the row estimate, the finite frequency calculation and the passage to rectangle indicators. The relationships to the published problems described here are proposed resolutions for review.

## What a reader should check first

All names below are relative to `BeyondBox.Pairs.Limit`. The two non-Mathlib number-theory inputs are [stated and traced to their sources here](rectangles.md#inputs-to-this-theorem). They are hypotheses of the theorems, with their use visible in Lean. Neither the earlier box theorem nor Vojta is an input to this argument.

| Published question or manuscript result | Statement in Lean | Scope |
| --- | --- | --- |
| [Heath-Brown, Conjecture 1 and equation (1)](https://arxiv.org/pdf/0904.0714#page=2) | [conjecture_one](../box-congruences-and-moments/lean/BeyondBox/Limit/Conjecture.lean) | Starts with the lower bound on rational approximation for each positive exponent excess. The sign of the difference is immaterial for the centered interval. |
| Irrationality exponent below three | [below_three](../box-congruences-and-moments/lean/BeyondBox/Limit/HeathBrown.lean) | Uses the extended-real supremum and includes $s=0$. The [statistic](../box-congruences-and-moments/lean/BeyondBox/Limit/Quadratic.lean) counts [increasing positive indices](../box-congruences-and-moments/lean/BeyondBox/Limit/Difference.lean). |
| Uniform moving arcs | [quadratic](../box-congruences-and-moments/lean/BeyondBox/Limit/Quadratic.lean) | The [endpoint predicate](../box-congruences-and-moments/lean/BeyondBox/Limit/Arcs.lean) accepts any choice between the open and closed tests. |
| [Truelsen, Conjecture 2.2](https://arxiv.org/pdf/0908.4389#page=6) | [Restricted.truelsen](../box-congruences-and-moments/lean/BeyondBox/Limit/Truelsen.lean) | The [actual signed-residue sum](../box-congruences-and-moments/lean/BeyondBox/Limit/Block.lean) divided by $2\zeta bN$ tends uniformly to one. The argument drops the additional rational type condition. Conjecture 1.2 has a wider range. |
| Rational products in a Jordan domain | [product](../box-congruences-and-moments/lean/BeyondBox/Limit/Jordan.lean) | Uses [Jordan content by rectangular approximation](../box-congruences-and-moments/lean/BeyondBox/Limit/Step.lean). The axes contribute no positive grid points. |

## How to read the proof

1. The [rectangle theorem](rectangles.md) uses divisor smoothing to compare a bounded rectangle to a long one. [Endpoint inclusions](../box-congruences-and-moments/lean/BeyondBox/Limit/Shadow.lean) let the phases change by $o(1/N)$, uniformly for products up to a fixed multiple of $N^2$.
2. For an exponent strictly below three, fix a gap exponent $1<\kappa<3$ and set $\delta=(3-\kappa)/8$. [Dirichlet approximation](../box-congruences-and-moments/lean/BeyondBox/Limit/Dirichlet.lean) produces a reduced fraction in the rational window with error at most $N^{-3-\delta}$. [Multiplication by a positive integer](../box-congruences-and-moments/lean/BeyondBox/Limit/Exponent.lean) uses Mathlib's LiouvilleWith lemmas. Allowing a multiplicative constant in the approximation bound leaves the supremum unchanged. Reducing fractions can only improve the inequality at positive exponent, and irrationality precludes arbitrarily good approximants with bounded reduced denominator.
3. [Signed sums of rectangles](../box-congruences-and-moments/lean/BeyondBox/Limit/Jordan.lean) give the count on lower and upper step functions. For the triangle $0<x<y,\ x+y\le2$ the [explicit staircase](../box-congruences-and-moments/lean/BeyondBox/Limit/Triangle.lean) has areas $1\pm1/m$ on $m$ strips.
4. [Removing a divisibility condition](../box-congruences-and-moments/lean/BeyondBox/Limit/Multiple.lean) rescales the triangle. [Equal parity](../box-congruences-and-moments/lean/BeyondBox/Limit/Parity.lean) gives the combination $1-1/2-1/2+2/4=1/2$. The [exact bijection](../box-congruences-and-moments/lean/BeyondBox/Limit/Difference.lean) sends $(m,n)$ to $(n-m,n+m)$.
5. For Truelsen's range use $\delta=(1-\lambda)/(2+\lambda)$. [A residue occurs at most once](../box-congruences-and-moments/lean/BeyondBox/Limit/Residue.lean) in the signed interval once $N>2\zeta$. Regrouping by the product gives the divisor sum term by term.

Run the [build, axiom audit and kernel replay](README.md#reproduce) from the repository checkout. These verify Lean derivations. Independent review should also compare the formal inputs to the publications and the conclusions to the exact questions. This result concerns pairs. It does not imply a Poisson law for every higher correlation.
