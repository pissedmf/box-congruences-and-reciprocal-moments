# Moving the center with a fixed coefficient

Fix an irrational $\alpha$. Form either list, retaining all multiplicities,

$$
\alpha(j^2-i^2),\quad 1\le i<j\le N
\qquad\text{or}\qquad
\alpha uv,\quad 1\le u\le AN,\quad 1\le v\le CN
$$

with $A,C>0$ fixed. Let $M_N$ be the number of indices and let $C_N(y,p,J)$ count entries in $y+pJ$ modulo one. If $J$ has endpoints $a<b$, either endpoint may be included or excluded. The cutoff is $p_J=1/(4+4\max(|a|,|b|))$.

Write $\mu$ for the irrationality exponent. Set $t_c=2/(\mu-1)$, interpreted as zero if $\mu=\infty$, and $\delta_t=2(2+t)/\mu-2t$ for finite $\mu$.

## Almost every center

For almost every $y$ the following holds simultaneously for every $0<t<t_c$, every $0<\beta<\delta_t/(3-2/\mu)$ and every such interval.

$$
\sup_{N^{-t}\le p\le p_J}
\left|\frac{C_N(y,p,J)}{M_Np}-|J|\right| = O(N^{-\beta}).
$$

The implied constant may depend on the coefficient, center, exponents, interval and fixed side lengths. [Rates.lean](../box-congruences-and-moments/lean/BeyondBox/Centers/Rates.lean) places the quantifiers after the almost-everywhere assertion. The two lists share a full-measure set for each fixed pair $A,C$.

## Proof route

1. [Frequency estimates](../box-congruences-and-moments/lean/BeyondBox/Centers/Lists.lean) control both lists, including the squared Fourier increments on equally sized blocks. The elementary divisor bound enters at the final summation.
2. [Finite majorants and minorants](../box-congruences-and-moments/lean/BeyondBox/SelbergArc) convert these bounds into interval estimates. This part uses the [adapted CSLib Frontier code](../box-congruences-and-moments/lean/BeyondBox/Vendor/VENDOR.md).
3. [Partial summation](../box-congruences-and-moments/lean/BeyondBox/FrequencyWeights) gives the [two variance estimates](../box-congruences-and-moments/lean/BeyondBox/Centers/Variance.lean) for both lists. The first controls a fixed scale. The second controls increments across the size blocks.
4. [Dyadic maxima](../box-congruences-and-moments/lean/BeyondBox/DyadicMax/Main.lean) handle the index and interval scales together. Summability and monotonicity transfer the bound to intermediate sizes, widths and endpoint choices.
5. [Exceptional dimension](../box-congruences-and-moments/lean/BeyondBox/Centers/Dimension.lean) at fixed $t$ is at most $\max(0,1-\delta_t/t)$. The proof covers centers whose discrepancy persists on a short arc. [Uniform convergence](../box-congruences-and-moments/lean/BeyondBox/Centers/Uniform.lean) holds for every center if $0<t<\min(1,t_c)$.

When $\mu=2$ and $t=11/10$, [Eleven.lean](../box-congruences-and-moments/lean/BeyondBox/Centers/Eleven.lean) gives dimension at most $2/11$ and absolute error $O(N^{9/20+\varepsilon})$ at the shortest scale for almost every center. This leaves open whether zero is exceptional for a specified such coefficient.

## Failure and an upper estimate

The [converse](../box-congruences-and-moments/lean/BeyondBox/MovingObstruction/Main.lean) proves that for $t>t_c$ each center fails for some symmetric interval at width $N^{-t}$. The same conclusion holds at $t=t_c>0$ if $\liminf_q q^{2/t}\lVert q\alpha\rVert<\infty$.

The preceding results use no unproved arithmetic inputs. A separate [all-center upper estimate](../box-congruences-and-moments/lean/BeyondBox/Hooley/Main.lean) uses two external results. For an arc of length $p\ge N^{-t}$ with $0<t<t_c$, it bounds the number of hits by $O(N^2p(\log\log(10N))^{5/2})$. Its hypotheses are the mean estimate of [de la Bretèche and Tenenbaum, Theorem 1.1](https://tenenb.perso.math.cnrs.fr/PPP/MeanDeltaUp.pdf#page=2) and the weighted upper bound of [Chan, Koymans, Pagano and Sofos, Theorem 1.9](https://research-explorer.ista.ac.at/download/19363/20889/2025_JourNumberTheory_Chan.pdf#page=5). The Lean proof specializes the latter to a finite family with density $1/d$.

[Return to the main guide](README.md)
