# Smoothing a divisor sum

The result is a step in the revised quadratic pair-correlation manuscript B03. The proof here uses a finite frequency calculation. In the namespace `BeyondBox.Pairs`, start at [PrimeBins.divisor_smoothing](../box-congruences-and-moments/lean/BeyondBox/Pairs/B03.lean).

Let $F$ be smooth with compact support on the real line, $b$ a fixed shift, $H(x)=F(x+b)-F(x)$ and

$$
D(m)=\sup_{x\in\mathbb R}\left|\sum_{d\mid m} H(x+\log d)\right|.
$$

Write $L=\log N$, $q=(\log L)/10000$ and $Q=e^q$. Here $q$ is the logarithm of the bin ratio. The prime bins are $Q^j\le\log p<Q^{j+1}$ for $1\le j\le9998$. Take any finite set $S$ of squarefree integers supported on their union, each having at least $1.999q$ factors in every bin. Then for all sufficiently large $q$,

$$
\sum_{m\in S}\frac{D(m)}m\le C_{F,b}\exp(9920q)=C_{F,b} L^{0.992}.
$$

The source's centered supremum $Z(m)$ differs by the factor $2^{\omega(m)}$, so $D(m)=2^{\omega(m)}Z(m)$. Centering has no effect on a supremum over all shifts.

## What enters from the literature

The one external number-theory assumption of this statement is [PrimeBins.Mertens](../box-congruences-and-moments/lean/BeyondBox/Pairs/PrimeBins.lean). It asks for a constant $B$ with

$$
\left|\sum_{p<e^t}\frac1p-\log t-B\right|\le\frac1{t^2}\qquad (t\ge20).
$$

This follows from [Dusart, Theorem 6.10, page 10](https://arxiv.org/pdf/1002.0442#page=10) by taking a left limit at $e^t$. The switch from closed to open endpoints follows since only finitely many primes lie below a fixed cutoff. The Lean theorem takes this consequence as a hypothesis. The Fourier inversion step uses Mathlib's Schwartz space machinery [directly](../box-congruences-and-moments/lean/BeyondBox/Pairs/Schwartz.lean).

## How the proof fits together

1. **A single prime.** The [partial summation identity](../box-congruences-and-moments/lean/BeyondBox/Pairs/Summation.lean) uses the mass on the interval from $t$ to the top of a bin. [An approximate antiderivative](../box-congruences-and-moments/lean/BeyondBox/Pairs/Primitive.lean) and the Mertens error give a [uniform bound of 37](../box-congruences-and-moments/lean/BeyondBox/Pairs/Mertens.lean) for the cosine sum with weights $1/p$. The normalized error is at most $10^{-9}$ once the bin mass is large enough.
2. **One draw shared among sixteen frequencies.** With replacement, draw primes with probabilities proportional to $1/p$. Each occurrence gives a new binary choice of sign. A draw contributes the product of sixteen cosines. [Expand the product](../box-congruences-and-moments/lean/BeyondBox/Pairs/Average.lean) and [then average](../box-congruences-and-moments/lean/BeyondBox/Pairs/Draws.lean). This ordering respects the common prime.
3. **Count the exceptional signs.** Within a frequency band, rows with small signed sum form nested sets of sign vectors. [Dimension](../box-congruences-and-moments/lean/BeyondBox/Pairs/Cube.lean) and [Sperner's theorem](../box-congruences-and-moments/lean/BeyondBox/Pairs/Signs.lean) bound the number of rows. [Keeping track of the values of independent rows](../box-congruences-and-moments/lean/BeyondBox/Pairs/Box.lean) bounds the number of frequency tuples for each pattern. The [numerical margin](../box-congruences-and-moments/lean/BeyondBox/Pairs/Saving.lean) cancels the dependence on the intermediate ranks [bin by bin](../box-congruences-and-moments/lean/BeyondBox/Pairs/Total.lean).
4. **A uniform moment.** Expand the [eighth power](../box-congruences-and-moments/lean/BeyondBox/Pairs/Octet.lean) of the trigonometric polynomial and group by frequency. Apply Cauchy–Schwarz and square. Each [pair with equal sum](../box-congruences-and-moments/lean/BeyondBox/Pairs/Cross.lean) gives a single sixteen-tuple whose sum is zero. [Take expectation before absolute values](../box-congruences-and-moments/lean/BeyondBox/Pairs/Moment.lean). The shift can depend on the sample. [Summing the bands](../box-congruences-and-moments/lean/BeyondBox/Pairs/Discrete.lean) gives a bound independent of the frequency mesh.
5. **Return to the real line.** The [zero-frequency cancellation](../box-congruences-and-moments/lean/BeyondBox/Pairs/Translate.lean) comes from the shift difference. [Riemann sums](../box-congruences-and-moments/lean/BeyondBox/Pairs/Quadrature.lean) approximate the truncated inversion integral simultaneously at the finitely many evaluation points. The [tail bound](../box-congruences-and-moments/lean/BeyondBox/Pairs/Tail.lean) uses rapid decay. Choosing almost-maximizers separately for every sample gives [Experiment.smoothing](../box-congruences-and-moments/lean/BeyondBox/Pairs/Supremum.lean).
6. **Return to integers.** [Subsets of a distinct prime list](../box-congruences-and-moments/lean/BeyondBox/Pairs/Factors.lean) correspond bijectively to divisors. [Permute within each bin](../box-congruences-and-moments/lean/BeyondBox/Pairs/Order.lean), [drop the no-repetition restriction by positivity](../box-congruences-and-moments/lean/BeyondBox/Pairs/Reweight.lean) and [sum the factorial weights](../box-congruences-and-moments/lean/BeyondBox/Pairs/Poisson.lean). This gives the bound above. It does not require an upper restriction on the counts.
7. **Use the estimate.** [Coprime recombination](../box-congruences-and-moments/lean/BeyondBox/Pairs/Coprime.lean) retains every divisor. [Divisor.retained](../box-congruences-and-moments/lean/BeyondBox/Pairs/Retained.lean) bounds the contribution from selected products by $A J K\exp(-72q)$ when the number of products for each $m$ is at most $(A/m)\exp(-9998q)$, the complementary factor has at most $6q$ prime factors with multiplicity, and the other test factor has norm at most $J$.

The final step has additional hypotheses. Estimating the number of products in each class, bounding the discarded pairs and using the long rectangles are separate parts of the argument for quadratic pair correlation.
