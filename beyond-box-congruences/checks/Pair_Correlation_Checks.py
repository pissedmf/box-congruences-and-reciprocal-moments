#!/usr/bin/env python3
"""Independent finite checks for Quadratic_Pair_Correlation_Revised.tex.

Run under Python 3.9+ with no external packages. Assertion failures stop the run.
Rational inequalities in rank_certificate() verify the constants in (20)-(25).
The finite models test bookkeeping only. They do not test an asymptotic limit.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, gcd, prod


def log_interval(r):
    """Enclose log r for rational r >= 1 using a geometric bound on the tail."""
    assert r >= 1
    e = 0
    while r >= 2:
        r /= 2
        e += 1

    def bounds(v):
        x = (v - 1) / (v + 1)
        assert 0 <= x <= Q(1, 3)
        n = 18
        lower = 2 * sum(x ** (2*i+1) / (2*i+1) for i in range(n))
        error = 2*x**(2*n+1) / ((2*n+1)*(1-x*x))
        return lower, lower + error

    return tuple(e*a+b for a, b in zip(bounds(Q(2)), bounds(r)))


def rank_certificate():
    h = Q(1, 10000)
    target = Q("16.15")
    print("rank   unperturbed       with 1/10000 added to r_d")
    table = {}
    for d in range(1, 17):
        r = Q(min(2**d, comb(16, 8)), 2**16)
        for margin in (Q(0), h):
            lo, hi = log_interval(1/(r+margin))
            a, b = (d - 1 + Q("1.999") * x for x in (lo, hi))
            assert target < a <= b and b-a < Q(1, 10**14)
            table[d, margin] = a, b
        print(f"{d:4d}   {float(table[d,0][0]):.10f}     {float(table[d,h][0]):.10f}")
    for margin in (Q(0), h):
        assert all(table[13, margin][1] < table[d, margin][0]
                   for d in range(1, 17) if d != 13)
    log2_lower, log2_upper = log_interval(Q(2))
    assert log2_lower > Q("0.693") and log2_upper < Q("0.694")
    band = target-(31+15+4*target)*h
    assert 31 > target and band == Q("16.13894")
    assert Q("16.138") / 16 - Q("1.008") == Q("0.000625")
    saving = Q("0.008")-(2+6*log2_upper)*h
    assert saving > Q("0.00738411")
    print(f"Band exponent at u=0: {-float(band):.8f}")
    print(f"Final saving (lower bound before rounding): {float(saving):.12f}")


def add_row(basis, v):
    """Insert an independent row in a rational row echelon basis."""
    for i, w in sorted(basis.items()):
        if v[i]:
            c = v[i]
            v = [x-c*y for x, y in zip(v, w)]
    for i, x in enumerate(v):
        if x:
            basis[i] = [Q(y, x) for y in v]
            return True
    return False


def sign_checks():
    for name, weights, widths in [
        ("equal", [1]*8, [0]),
        ("clustered", [1000000 + 3**i for i in range(8)],
         [0, 2, 6, 18, 54, 162, 486, 1458, 4374, 13122]),
    ]:
        t = tuple(x for w in weights for x in (w, -w))
        assert sum(t) == 0 and max(weights) < 2*min(weights)
        rows = []
        for v in product((-1, 1), repeat=16):
            z = abs(sum(a*b for a, b in zip(t, v)))
            if z <= widths[-1]:
                rows.append((z, v))
        rows.sort()
        # One chosen pivot vector lies along the all-ones row.
        full, restricted = {}, {}
        add_row(full, [1]*16)
        pos = 0
        ranks = []
        for b in widths:
            assert b < min(weights)
            while pos < len(rows) and rows[pos][0] <= b:
                v = rows[pos][1]
                grows = add_row(full, list(v))
                if grows:
                    assert add_row(restricted, [x-v[-1] for x in v[:-1]])
                pos += 1
            d = len(full)
            assert len(restricted) == d-1
            assert pos <= min(2**d, comb(16, 8))
            ranks.append(d)
        if name == "equal":
            assert pos == 12870 and ranks == [15]
        else:
            assert ranks[0] == 8 and ranks[-1] == 15
        ds = ranks[::-1] + [1]
        assert sum(i*(ds[i]-ds[i+1]) for i in range(len(ranks))) == sum(
            r-1 for r in ds[1:-1])
        print(name, "ranks from narrow to wide", ranks)


def list_checks():
    # A finite translation test. One sign per occurrence, even with repeats.
    def sup_shift(primes):
        signs = product((-1, 1), repeat=len(primes))
        counts = Counter(sum(a*b for a, b in zip(primes, s)) % 13 for s in signs)
        return Q(max(abs(counts[(x+2) % 13] - counts[x]) for x in range(13)),
                 2**len(primes))
    bins = ((2, 3, 5), (7, 11))
    ns = (2, 1)
    sums = [sum(Q(1, p) for p in ps) for ps in bins]
    multiplier = prod((2*s)**n/factorial(n) for s, n in zip(sums, ns))
    normalizer = prod(s**n for s, n in zip(sums, ns))
    lists = [tuple(product(ps, repeat=n)) for ps, n in zip(bins, ns)]
    whole = distinct = mass = Q(0)
    for a, b in product(*lists):
        seq = a+b
        prob = Q(1, prod(seq))/normalizer
        mass += prob
        cost = prob*sup_shift(seq)
        whole += cost
        if len(set(seq)) == len(seq):
            distinct += cost
    rhs = sum(Q(2**sum(ns), prod(a+b))*sup_shift(a+b)
              for a in combinations(bins[0], ns[0]) for b in combinations(bins[1], ns[1]))
    assert mass == 1 and rhs == multiplier*distinct < multiplier*whole
    print("Distinct list weight and upper bound:", rhs, multiplier*whole)


def arithmetic_checks():
    # Closed, wrapped arcs with grid endpoints; md may have repeated factors.
    core = (2, 3, 5)
    sieve = [(prod(a), (-1)**k) for k in range(len(core)+1)
             for a in combinations(core, k)]
    W = 503
    cases = 0
    for q in range(2, 31):
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            for start, length in [(0, 0), (q-1, q//2), (q//3, q-1)]:
                keep = [False]+[(a*w-start) % q <= length for w in range(1, W+1)]
                for m, _ in sieve:
                    true = sum(keep[w] and gcd(w//m, 30) == 1
                               for w in range(m, W+1, m))
                    terms = []
                    for d, sign in sieve:
                        step = m*d
                        count = sum(keep[step::step])
                        terms.append(sign*count)
                        period = q//gcd(q, step)
                        hits = sum((a*i*step-start) % q <= length
                                   for i in range(1, period+1))
                        assert abs(q*hits-length*period) <= q
                        blocks, rem = divmod(W//step, period)
                        assert 0 <= count - blocks*hits <= hits
                    assert sum(terms) == true
                    assert sum(terms[:-1]) >= true  # Even upper sieve of order 2.
                    cases += 1
    print("Exact product and upper sieve checks:", cases)
    for n in range(2, 91):
        actual = Counter(j*j-i*i for j in range(2, n+1) for i in range(1, j))
        predicted = Counter()
        for u in range(1, n):
            for v in range(u+1, 2*n-u+1):
                even_u, even_v = u % 2 == 0, v % 2 == 0
                coefficient = 1-even_u-even_v+2*even_u*even_v
                if coefficient:
                    predicted[u*v] += coefficient
        assert actual == predicted
    print("Parity and product multisets agree for 2 <= N <= 90.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use normal Python, without -O, so asserts are enabled.")
    rank_certificate()
    sign_checks()
    list_checks()
    arithmetic_checks()
    print("All finite checks passed.")
