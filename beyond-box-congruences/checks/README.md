# Six checks for Beyond Box Congruences

[Paper](../paper/BeyondBoxCongruences.pdf) · [Proof guide](../guide) · [Inputs to the theorems](../INPUTS.md)

These programs reproduce examples and numerical estimates. The Lean library builds without running them. No numerical output is imported into Lean as a proof.

| Chapter | Program | What to check | Recorded output |
| --- | --- | --- | --- |
| 4 | [Pair correlation](Pair_Correlation_Checks.py) | Rank certificates, sign patterns, product and parity counts | [Log](results/Pair_Correlation_Checks.txt) |
| 5 | [Titchmarsh](Titchmarsh_Check.cpp) | Truncated Euler product, prime powers, triple counts and the 56 individual classes | [Log](results/Titchmarsh_Check.txt) |
| 6 | [Symmetric cover](S3_Constant.py) | Two finite interval bounds and an independent tail estimate | [Log](results/S3_Constant.txt) |
| 6 | [Icosahedral examples](Icosahedral_Checks.py) | Discriminants, involutions, sign twists and denominators | [Log](results/Icosahedral_Checks.txt) |
| 6 | [Square divisors](Square_Checks.py) | Weighted identities, the Hessian and the example at $q=11$ | [Log](results/Square_Checks.txt) |
| 7 | [Small twists](Small_Twists_Checks.py) | Map degrees, pullbacks, local squarefree conditions | [Log](results/Small_Twists_Checks.txt) |

## What the interval calculation establishes

The [radius theorem](../../box-congruences-and-moments/lean/BeyondBox/SymmetricCover/Main.lean) has two explicit hypotheses. At 256-bit precision the program checks by ball arithmetic that

* the real area lies between $2.49673474882135658$ and $2.49673474882135659$,
* the finite adjusted product with its Euler factors restored lies between $35.48487840710380281$ and $35.48487840710380282$.

The program uses primes up to $100{,}000$ and also bounds the omitted logarithmic tail. The Lean proof has its own tail bound. Given the two intervals, it proves that the coefficient differs from $22.14908224417917$ by less than $9\cdot10^{-15}$. Matching this coefficient to a field count still requires the hypotheses of the specialization theorem.

## Run locally

Start in this directory. The recorded Python runs used Python 3.12.10, SymPy 1.14.0 and python-flint 0.9.0. The pair-correlation check needs only the standard library. For the last command use a C++17 compiler. Keep assertions enabled throughout. A POSIX shell example follows.

```sh
envdir="$(mktemp -d)"
python3 -m venv "$envdir/venv"
. "$envdir/venv/bin/activate"
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
python3 Pair_Correlation_Checks.py
python3 S3_Constant.py
python3 Icosahedral_Checks.py
python3 Square_Checks.py
python3 Small_Twists_Checks.py
g++ -O3 -std=c++17 Titchmarsh_Check.cpp -o "$envdir/titchmarsh"
"$envdir/titchmarsh" --classes
```

Decimal rendering, runtime and the order of printed polynomial terms can vary across platforms. Compare the mathematical quantities and assertions. Finite enumerations do not establish the corresponding uniform estimates.
