# Smallest gaps

These arguments use two different ways to order the observations. All Lean names in this guide are relative to the namespace `BeyondBox`.

## Quadratic dilates on the circle

Let $\alpha$ be an irrational root of $AX^2+BX+C$ with integral coefficients, $A>0$ and $D=B^2-4AC$. The [Pell argument](../box-congruences-and-moments/lean/BeyondBox/PellGaps/Main.lean) treats the least circular distance $\Delta_\alpha(N)$ between $\alpha i^2$ and $\alpha j^2$ for $1\le i<j\le N$. It proves

$$
\Delta_\alpha(N)\asymp_\alpha N^{-2},\qquad
\frac{m_*}{\sqrt D}\le\liminf_N N^2\Delta_\alpha(N)\le\frac A{\sqrt D}.
$$

Here $m_*$ minimizes $|Au^2+Buv+Cv^2|$ over nonzero integer pairs with $v$ not congruent to $2$ modulo $4$. A difference of squares always passes this test. For $\sqrt2/3$ it improves the lower bound to $2/\sqrt{72}$. For $\sqrt2$ the limit inferior is exactly $1/(2\sqrt2)$. The same development controls the number of minimizing pairs on a subsequence when the unrestricted norm minimum is $A$.

## Two differences of squares

Order the distinct levels $\alpha m^2+n^2$ for positive integers $m,n$ and irrational $\alpha>0$. Let $\delta_\alpha(N)$ be the smallest gap among the first $N$ levels. The [two-factor construction](../box-congruences-and-moments/lean/BeyondBox/DoublePell/Main.lean) gives

$$
\frac{1}{N}\ll_\alpha\delta_\alpha(N)
\ll_\alpha\frac{\exp(C_\alpha\sqrt{\log N})}{N}
$$

for positive quadratic irrationals. The upper bound improves to $O_\alpha(1/N)$ in the norm-two case specified by `DoublePell.billiard_norm_two_shape`, including $\sqrt2,\sqrt7,\sqrt{14}$. Both Pell arguments use only checked Lean proofs.

## The metric criterion

For a positive nonincreasing function $\psi$ on the positive integers put

$$
c=1-\frac{1+\log\log 2}{\log 2},\qquad d_i=i^{-c}(\log i)^{-3/2}.
$$

For almost every $\alpha>0$, the inequality $\delta_\alpha(N)\le\psi(N)/N$ occurs infinitely often exactly when $\sum_{i\ge3}\psi(2^i)d_i^2$ diverges. In the divergent case the quotient $N\delta_\alpha(N)/\psi(N)$ has limit inferior zero. In the convergent case it tends to infinity.

This [metric result](../box-congruences-and-moments/lean/BeyondBox/BilliardLaw/Main.lean) uses three explicit literature inputs. The [multiplication-table construction](../box-congruences-and-moments/lean/BeyondBox/BilliardTable/Main.lean) uses [Dusart, Theorem 6.10](https://arxiv.org/pdf/1002.0442#page=10) and [Addario-Berry and Reed, Theorem 1](https://problab.ca/louigi/papers/ballot.pdf#page=3). The upper estimate uses [Ford, Corollary 2](https://arxiv.org/pdf/math/0401223#page=6). The proof includes the change from the first $N$ levels to the first $N$ gaps for [Aistleitner, El-Baz and Munsch, prediction (13)](https://arxiv.org/pdf/2108.02227#page=7). Prediction (14) remains outside the conclusion.

[Return to the main guide](README.md)
