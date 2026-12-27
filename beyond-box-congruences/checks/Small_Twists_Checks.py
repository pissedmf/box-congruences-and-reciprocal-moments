"""Exact checks for the examples and the squarefree sieve in Small_Twists.tex.

Run with Python 3 and SymPy. These finite checks do not prove asymptotics.
"""
from itertools import product
from math import gcd
from fractions import Fraction
import sympy as sp

t = sp.symbols("t")


def check_maps(branch, cubic, xs, ys, degrees):
    """The points have coordinates (x_i(t), y_i(t) * sqrt(branch))."""
    assert sp.discriminant(branch, t) != 0
    differentials = []
    for x, y, degree in zip(xs, ys, degrees):
        assert sp.cancel(cubic(x) - branch * y**2) == 0
        a, b = sp.fraction(sp.cancel(x))
        assert max(sp.degree(a, t), sp.degree(b, t)) == degree
        differential = sp.cancel(sp.diff(x, t)/y)
        differentials.append(differential)
    den = sp.prod(sp.denom(d) for d in differentials)
    polynomials = [sp.Poly(sp.cancel(den*d), t) for d in differentials]
    matrix = sp.Matrix([[p.nth(k) for k in range(max(q.degree() for q in polynomials)+1)]
                        for p in polynomials])
    assert matrix.rank() == len(degrees)
    print("Degree list", degrees, "and pullback numerators", differentials)


def check_examples():
    first = 6*(t**2-8)*(t**2-2)*(t**2+4)
    check_maps(first, lambda x: x**3-x,
               [(t**2-2)/6, (16/t**2-2)/6],
               [sp.Rational(1, 36), 8/(36*t**3)], [2, 2])
    den = t**2+t+1
    z = -(2*t+1)/den
    x = 1+t*z
    second = den*(t**6+5*t**5+11*t**4+7*t**3+t**2+t+1)
    assert sp.cancel(x**2+x*z+z**2-1) == 0
    assert sp.discriminant(second, t) == 19398127941
    check_maps(second, lambda x: x**3-x+1, [x, z], [1/den**2]*2, [2, 2])
    third = -2*(3*t**2+1)*(5*t**2+3)*(4*t**2-t+1)*(4*t**2+t+1)
    xs = [40*t**2*(3*t**2+1)/(t**2+1)**2,
          -6*(10*t**4+5*t**2+1)**2/(t**2*(3*t**2+1)*(5*t**2+1)**2),
          -32*(4*t**2-t+1)*(4*t**2+t+1)/((3*t**2+1)*(5*t**2+3))]
    basis = [5*t**2+1, 2*(t**2+1), 2*t]
    check_maps(third, lambda x: x*(x-120)*(x+8), xs,
               [x.diff(t)/l for x, l in zip(xs, basis)], [4, 8, 4])


def check_galois_table():
    cubic = t**3-t+1
    assert sp.Poly(cubic).is_irreducible and sp.discriminant(cubic, t) == -23
    table = {3: (-3, [5, 11, 17]), 5: (-2, [3, 7, 19, 43, 67, 163]),
             19: (-2, [13, 37])}
    excluded = {2}
    for prime, (trace, targets) in table.items():
        assert gcd(16*23, prime) == 1
        total = 1 + sum((y*y-x**3+x-1) % prime == 0
                        for x, y in product(range(prime), repeat=2))
        assert prime+1-total == trace
        delta = trace**2-4*prime
        for p in targets:
            assert p != prime and sp.legendre_symbol(delta, p) == -1
            excluded.add(p)
    assert excluded == {2, 3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163}
    print("Frobenius table checked")


def check_sieve():
    # The two charts [x:1], [1:p*y] partition the projective line.
    for p in [3, 5, 7, 11, 13, 17]:
        masses = []
        for h in [1, 2]:
            mod = p**(2*h)
            roots = sum((x**3-x) % mod == 0 for x in range(mod))
            roots += sum((b-b**3) % mod == 0 for b in range(0, mod, p))
            assert roots == 4
            masses.append(Fraction(roots*(mod-mod//p), mod**2))
        exact_zero = 1-Fraction(1, p*p)-masses[0]
        u = p*(masses[0]-masses[1])/exact_zero
        assert u == 4*(1-Fraction(1, p))/p/(1-Fraction(4, p*(p+1)))
    print("Appendix A local weights checked")


if __name__ == "__main__":
    check_examples()
    check_galois_table()
    check_sieve()
