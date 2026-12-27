"""Exact checks for Controlled square divisors and lower bounds for icosahedral fields.

Requires Python 3 and SymPy (tested with 1.14.0). No files or internet needed.
The identities and example do not test Vojta's conjecture or asymptotic bounds.
"""
from fractions import Fraction as Fr
from math import gcd
import sympy as s

x, u, v, D, U, V, t, w = s.symbols("x u v D U V t w")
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


def check(condition, tag):
    if not condition:
        raise ArithmeticError(tag)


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
    params = {u: U/D, v: V/D**3}
    equal(R.subs(D, 0), -V**2*(4*U**3+27*V), "infinity")
    equal(s.cancel(D**5*f.subs(params).subs(x, x/D)).subs(D, 0),
          x**2*(x**3+U*x**2+V), "large roots")
    equal(s.cancel(D**3*f.subs(params)).subs(D, 0), V*Q+U**3, "small roots")
    equal(s.discriminant(V*Q+U**3, x), -V*(27*V+4*U**3), "separation")
    check(F.subs({u: 1, v: 1}) == 102913, "CRT value")
    f1 = f.subs({u: 1, v: 1})
    check(s.Poly(f1, x, modulus=2).is_irreducible, "mod 2")
    check(s.Poly(f1-(x-1)*(x+1)*(x**3+x**2-1), x, modulus=3).is_zero,
          "mod 3")
    f0 = f.subs({u: 0, v: 2})
    check(F.subs({u: 0, v: 2}) == -7096, "real box")
    check([s.sign(f0.subs(x, z)) for z in (-4, -2, 0, 1, 2, 3)]
          == [-1, 1, -1, 1, -1, 1], "sign changes")
    print("Discriminants and local identities pass.")


def frame():
    d = D
    Rc = s.expand(R.subs({U: (t-15*d)/2, V: w-90*d**3}))
    euler = s.Matrix([d, t, 3*w])
    first = s.Matrix([-4*(296*d**2*t-27*w), -2*d*(1125*d**2+151*t**2),
                      -3*d*(11625*d**4+10920*d**2*t**2-9*t**4-916*t*w)])
    second = s.Matrix([d*(75*d**2-7*t**2), -2*(1173*d**2*t-t**3-81*w),
                       -3*(9021*d**4*t+15*d**2*t**3-687*d**2*w+t**2*w)])
    grad = s.Matrix([Rc.diff(z) for z in [d, t, w]])
    equal(first.dot(grad), 0, "first syzygy")
    equal(second.dot(grad), 0, "second syzygy")
    equal(s.Matrix.hstack(euler, first, second).det(), -1944*Rc, "frame")
    equal(euler.dot(grad), 9*Rc, "Euler identity")
    print("Both weighted syzygies and determinant pass.")


def hessian():
    # Compute the determinant before specifying the branch difference.
    b = s.Function('b')
    g = D**3*b(U/D)
    lhs = s.hessian(g, (D, U)).det().subs(U, D*t)
    rhs = D**2*(6*b(t)*b(t).diff(t, 2)-4*b(t).diff(t)**2)
    check(s.simplify(lhs-rhs) == 0, "homogeneous Hessian")
    for exponent in (2, 3):
        poly = s.Poly(F.subs(v, u**exponent*x), u)
        target = (16-4*x**2) if exponent == 2 else (-4*x**2-27*x**3)
        equal(poly.LC(), target, "branches at infinity")
    for order in (Fr(3, 2), Fr(5, 2)):
        check(2*order*(order-3) != 0, "nonzero leading Hessian")
    print("Hessian and leading terms pass.")


def example():
    d, b, z, q = 7, 19, -13193, 11
    n = 31*2585830103
    check(s.isprime(31) and s.isprime(2585830103), "squarefree remainder")
    check((b-d) % 12 == (z-d**3) % 12 == 0, "local restrictions")
    check(gcd(d, b) == 1 and gcd(30*d*q, n) == 1, "coprimality")
    j = (b*b+15*b*d+25*d*d)*(b*b+15*b*d+57*d*d)
    check(gcd(j, n*q) == 1, "simple branch")
    check(R.subs({D: d, U: b, V: z}) == -n*q*q, "nontrivial square")
    g = s.expand(d**5*f.subs({u: s.Rational(b, d), v: s.Rational(z, d**3),
                              x: x/d}))
    check(s.count_roots(g) == 5, "five real roots")
    check(s.Poly(g, x, modulus=2).is_irreducible, "irreducible")
    check(s.discriminant(g, x) == (d*q**2*n)**2, "polynomial discriminant")
    # Multiplication by a root on the rational power basis.
    ident = s.eye(5)
    M = s.Matrix.hstack(*(ident.col(i) for i in range(1, 5)),
                         s.Matrix([-g.coeff(x, i) for i in range(5)]))
    a7 = (M**4-2*M**3+2*M)/7
    a11 = (M**3-4*M**2-M+2*ident)/11
    basis = [ident, M, M**2, a11, 2*a7-3*M*a11]
    for element in basis:
        check(all(c.is_Integer for c in element.charpoly().all_coeffs()),
              "integrality")
    coord = s.Matrix.hstack(*(element.col(0) for element in basis))
    check(abs(coord.det()) == s.Rational(1, d*q**2), "lattice index")
    trace = s.Matrix(5, 5, lambda i, j: (basis[i]*basis[j]).trace())
    check(trace.det() == n**2, "trace discriminant")
    for p in (31, 2585830103):
        gp = s.Poly(g, x, modulus=p)
        c = gp.gcd(gp.diff())
        h = gp.exquo(c)
        check(c.degree() == 2 and h.gcd(h.diff()).degree() == 0, "double pairs")
        # Dedekind's index criterion checks maximality at the two remaining primes.
        err = s.Poly(s.expand(g-c.as_expr()*h.as_expr())/p,
                     x, domain=s.ZZ).set_modulus(p)
        check(c.gcd(h).gcd(err).degree() == 0, "Dedekind criterion")
    print(f"Example with q={q}, n={n}, index={d*q*q}, trace determinant={trace.det()}")


def exponents():
    k = Fr(25, 16)
    alpha = (Fr(7, 16), Fr(3, 8), Fr(3, 4))
    gains = [1-2*alpha[0], (1-2*alpha[1])/2, (2-2*alpha[2])/4, alpha[2]/4]
    check(sum(alpha) == k and min(gains) == 2*k-3 == Fr(1, 8), "weights")
    b = (5-k)/(9-2*k)
    check(b == Fr(55, 94) and b/30 == Fr(11, 564)
          and b/2 == Fr(55, 188), "final exponents")
    print(f"Exponents for remainders, quintic and Galois fields: {b}, {b/2}, {b/30}")


if __name__ == "__main__":
    identities()
    frame()
    hessian()
    example()
    exponents()
