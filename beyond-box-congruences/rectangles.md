# Rational products in a rectangle

Start at [Dilation.rational](../box-congruences-and-moments/lean/BeyondBox/Dilation/Anchored.lean). All namespace names here are relative to `BeyondBox.Pairs`. The proof develops the rectangle step in Chapter 4 of *Beyond Box Congruences* from the revised pair-correlation manuscript B03.

Take $A,B,c>0$ and $0<\delta\le1/2$. Let $\beta=a/q$ be reduced with $N^{1+\delta}\le q\le N^{2-\delta}$. Uniformly in $\beta$ and the real number $b$, the number of pairs of positive integers $u\le AN,\ v\le BN$ with

$$
\beta uv\in [b,b+c/N)+\mathbb Z
$$

is $cABN+o(N)$. The Lean statement uses any sufficiently large **real** scale $N$. The name [Window](../box-congruences-and-moments/lean/BeyondBox/Arc/Window.lean) encodes the two inequalities, and [tile](../box-congruences-and-moments/lean/BeyondBox/Dilation/Tile.lean) implements the floors and the half-open arc. The argument is independent of the Vojta input in the first project.

## Inputs to this theorem

1. [PrimeBins.Mertens](smoothing.md#what-enters-from-the-literature) is a strict-endpoint consequence of Dusart's explicit estimate for the sum of reciprocal primes.
2. [Tail.Mean](../box-congruences-and-moments/lean/BeyondBox/Tail/Mean.lean) is a specialization of [Chan, Koymans, Pagano and Sofos, Theorem 1.9](https://arxiv.org/pdf/2402.08710#page=3). Given $0<\eta<1$ and sufficiently large $M$, suppose $W$ consists of positive integers at most $M^6$ and, for every $d\ge1$, its count of multiples of $d$ differs from $M/d$ by at most $M^{1-\eta}$. Then $\sum_{w\in W}\tau(w)\ll_\eta M\log M$.

For the second input take indicator weights on the positive integers, $c_a=a$, $h(d)=1/d$ as in Example 1.8, $\xi=\eta$ and any fixed level exponent between zero and one. The relative error term may be set to zero. The $d=1$ estimate gives diverging total weight. The divisor function is submultiplicative, bounded by $2^{\Omega(n)}$ and of subpolynomial growth. The Euler product in the upper bound is $O(1/\log M)$ by Mertens' theorem. Expanding divisors gives $\sum_{n\le M}\tau(n)/n\le(1+\log M)^2$. If the specialization were to fail uniformly, take a sequence of counterexamples with $M$ tending to infinity and unbounded ratios. Use one example throughout each unit interval of the sequence parameter. The published bound applies to this single family.

These two statements are explicit theorem arguments. The source includes a [proof of the pointwise divisor estimate](../box-congruences-and-moments/lean/BeyondBox/Tail/Divisor.lean) and a [check of the support and level hypotheses](../box-congruences-and-moments/lean/BeyondBox/Tail/Mean.lean) in the application. The passage from the publications to the two displayed inputs is on paper.

## Proof guide

| Step | Argument | Lean |
| --- | --- | --- |
| 1 | A translated period of a good rational approximation counts a perturbed integer grid. Dirichlet approximation at a scale set by the row error gives a primitive pair whenever the error is large. | [Period bound](../box-congruences-and-moments/lean/BeyondBox/Arc/Periods.lean) · [Short direction](../box-congruences-and-moments/lean/BeyondBox/Arc/Short.lean) |
| 2 | Divide the row index and numerator by their gcd. Each group of rows is controlled by primitive triples. In a fixed slice, two sectors convert integer determinants into separated real slopes. Transfer a chosen prime across the two coordinates, as in [Heath-Brown, §5](https://arxiv.org/pdf/0904.0714). | [Reduction](../box-congruences-and-moments/lean/BeyondBox/Tail/Reduction.lean) · [Sectors](../box-congruences-and-moments/lean/BeyondBox/Primitive/Point.lean) · [Transfer](../box-congruences-and-moments/lean/BeyondBox/Primitive/Transfer.lean) |
| 3 | With $D$ the product of two grouping scales, use transfer for $D\le(\log N)^{5/4}$, the divisor average up to $N^{\delta/4}$ and complete periods beyond. Summing gives a discrepancy estimate valid on every subset of rows. | [Small](../box-congruences-and-moments/lean/BeyondBox/Tail/Small.lean) · [Middle](../box-congruences-and-moments/lean/BeyondBox/Tail/Middle.lean) · [Large](../box-congruences-and-moments/lean/BeyondBox/Tail/Large.lean) · [Rows](../box-congruences-and-moments/lean/BeyondBox/Tail/Rows.lean) |
| 4 | The row estimate both counts very long rectangles and makes atypical coordinates negligible. Estimate variances of distinct-prime counts on ordinary integers, then handle repeated primes across the coordinates using counts of multiples of prime squares. | [Long rectangles](../box-congruences-and-moments/lean/BeyondBox/Dilation/Long.lean) · [Variance](../box-congruences-and-moments/lean/BeyondBox/Statistics/Variance.lean) · [Loss](../box-congruences-and-moments/lean/BeyondBox/Statistics/Loss.lean) · [Marginal](../box-congruences-and-moments/lean/BeyondBox/Dilation/Scarce.lean) |
| 5 | Sieve the quotient by the full prime part in the selected bins. Count *products* using multiples of $md$ even when $m$ and $d$ overlap. Recombine all divisors with [the smoothing estimate](smoothing.md). | [Sieve](../box-congruences-and-moments/lean/BeyondBox/Sieve/Upper.lean) · [Retained products](../box-congruences-and-moments/lean/BeyondBox/Sieve/Keep.lean) · [Factorization](../box-congruences-and-moments/lean/BeyondBox/Statistics/Factor.lean) |
| 6 | A bounded phase depending on $w=uv$ lets us sum the absolute changes of the divisor tests. A finite family of smooth cutoffs can now approximate the factorization interval with its left endpoint depending on the product. | [Absolute differences](../box-congruences-and-moments/lean/BeyondBox/Dilation/Absolute.lean) · [Cutoffs](../box-congruences-and-moments/lean/BeyondBox/Dilation/Cutoff.lean) · [Fiber comparison](../box-congruences-and-moments/lean/BeyondBox/Dilation/Fiber.lean) |
| 7 | Compare each rectangle to a slightly expanded dilate and a thin strip. Apply the comparison in both directions, fixing the dilation before taking the large-scale limit. | [Comparison](../box-congruences-and-moments/lean/BeyondBox/Dilation/Compare.lean) · [Squeeze](../box-congruences-and-moments/lean/BeyondBox/Dilation/Squeeze.lean) · [Conclusion](../box-congruences-and-moments/lean/BeyondBox/Dilation/Anchored.lean) |

For a proof of the full pair-correlation claim one must also transfer to irrational rotations, handle triangular domains and account for the equal-parity condition. The rectangle theorem above is one input to that argument.
