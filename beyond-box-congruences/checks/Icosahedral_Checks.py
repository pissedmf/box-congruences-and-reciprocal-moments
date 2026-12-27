"""Exact auxiliary computations for Icosahedral fields and specialization sets.

Run with Python 3 and SymPy (tested with 1.14.0).
Checks polynomial identities and examples only. No numerical check of (V).
"""
import math
from fractions import Fraction
import sympy as s

x, u, v, D, U, V, a = s.symbols("x u v D U V a")
f = (x**5 + u*x**4 - (6*u+10)*x**3 + v*x**2
     + (-u**2+12*u+25-3*v)*x + u**3+24*u**2+27*u-24+9*v)
F = (16*u**7+840*u**6+13624*u**5+68280*u**4+91032*u**3
     -54720*u**2-109600*u+24000
     + (332*u**4+9240*u**3+44284*u**2+36240*u-28400)*v
     + (-4*u**3-90*u**2+1386*u+6480)*v**2-27*v**3)
A = u**2+15*u+25
B = u**2+15*u+57
P, Q = f.subs(v, 0), f.diff(v)
R = s.cancel(D**9*F.subs({u: U/D, v: V/D**3}))


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def equal(lhs, rhs, tag):
    check(s.cancel(lhs-rhs) == 0, tag)


def identities():
    equal(s.discriminant(f, x), F**2, "quintic discriminant")
    equal(s.resultant(P, Q, x), B**3, "pole resultant")
    equal(s.discriminant(P.diff(x)*Q-P*Q.diff(x), x),
          -2**18*A**6*B**4, "critical polynomial")
    dv = s.discriminant(F, v)
    equal(dv, 2**12*A**5*B**3, "branch discriminant")
    check(s.degree(s.gcd(dv, s.discriminant(F.diff(v), v)), u) == 0,
          "triple roots")
    flip = {u: -15-u, v: -180-v}
    equal(f.subs(flip).subs(x, 3-x), -f, "root involution")
    equal(F.subs(flip), -F, "branch involution")
    equal(R.subs(D, 0), -V**2*(4*U**3+27*V), "denominator locus")
    local = s.Poly(R.subs(U, 1), D, V)
    initial = sum(c*D**i*V**j for (i, j), c in local.terms() if i+j <= 2)
    equal(initial, 16*D**2-4*V**2, "node at infinity")
    params = {u: U/D, v: V/D**3}
    equal(s.cancel(D**5*f.subs(params).subs(x, x/D)).subs(D, 0),
          x**2*(x**3+U*x**2+V), "large roots")
    equal(s.cancel(D**3*f.subs(params)).subs(D, 0), V*Q+U**3, "small roots")
    equal(s.discriminant(V*Q+U**3, x), -V*(27*V+4*U**3), "small root separation")
    twist = {u: -s.Rational(15, 2)+a*U/D, v: -90+a*V/D**3}
    g = s.cancel(f.subs(twist).subs(x, s.Rational(3, 2)+a*x)/a**5)
    equal(g, g.subs(a, -a), "twisted coefficients")
    equal(s.discriminant(g, x), (F.subs(twist)/a**10)**2,
          "twisted discriminant")
    print("Discriminants, involutions, sign twist and denominator identities pass.")


def frobenius(poly):
    check(s.Poly(poly, x, modulus=2).is_irreducible, "modulo 2")
    # A separable quintic with two roots over F_3 has an irreducible cubic left.
    check(s.discriminant(poly, x) % 3 != 0, "ramification at 3")
    check(sum(poly.subs(x, j) % 3 == 0 for j in range(3)) == 2, "modulo 3")


def examples():
    check(F.subs({u: 1, v: 1}) == 102913, "CRT value")
    frobenius(f.subs({u: 1, v: 1}))
    p0 = f.subs({u: 0, v: 2})
    check(F.subs({u: 0, v: 2}) == -7096, "real box")
    check([s.sign(p0.subs(x, z)) for z in (-4, -2, 0, 1, 2, 3)]
          == [-1, 1, -1, 1, -1, 1], "sign changes")
    for i, j, disc in ((3, -47, -72707), (5, -61, 5060053)):
        p = abs(disc)
        poly = f.subs({u: i, v: j})
        check(F.subs({u: i, v: j}) == -p, "example value")
        check(s.isprime(p) and disc % 4 == 1, "fundamental discriminant")
        check(math.gcd(int((30*A*B).subs(u, i)), p) == 1, "critical locus")
        frobenius(poly)
        check(s.count_roots(poly) == 5, "total reality")
        print(f"u={i}, v={j}, quadratic discriminant {disc}, quintic {poly}")


def discrepancies():
    for b, answer in ((1, Fraction(7, 4)), (2, Fraction(3, 2))):
        least = min((w+1)//2 + Fraction(7*b, 4) + 2*((w+8)//9)-w
                    for w in range(1, 5*b+1))
        check(least == answer, "small toric weights")
    print("Exceptional weight inequalities pass.")


if __name__ == "__main__":
    identities()
    examples()
    discrepancies()
