"""Enclose the leading coefficient for the regular S3 cover in the paper.

Run with Python 3 and python-flint (tested with version 0.9.0).
The computation uses Arb real balls, exact integer power series, and an
explicit Cauchy bound for every omitted prime. No data files are needed.
"""
from math import isqrt
from flint import arb, ctx

ctx.prec = 256
J = 49
P = 100_000
EXCLUDED = (2, 3, 31)


def primes_up_to(n):
    sieve = bytearray(b"\x01") * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p)//p + 1)
    return (p for p in range(2, n + 1) if sieve[p])


def chi(a):
    """The real quadratic character of conductor 124."""
    if a % 2 == 0 or a % 31 == 0:
        return 0
    return (1 if pow(a, 15, 31) == 1 else -1) * (1 if a % 4 == 1 else -1)


def archimedean():
    def beta_hyper(a, b, d, z):
        return a.gamma() * b.gamma() / (a+b).gamma() * z.hypgeom_2f1(d, a, a+b)
    half, h, k = arb(1)/2, arb(3)/7, arb(4)/7
    b = arb(31)/4
    first = arb(31)**(-h) * beta_hyper(half, h, h, 1/b)
    mid = beta_hyper(k, h, half, 1-1/b)
    last = beta_hyper(half, k, k, 1/b)
    return first + arb(4)**(-h) / b.sqrt() * (mid + last)


def factor2():
    z = 1/arb(2).root(7)
    return arb(3)/8 + z**(-6)/8 + z**9*(1+z**7+z**10)/(1-z**9)


def factor3():
    z = 1/arb(3).root(7)
    # The summands already include the mass 3^(-k), but not 8/9.
    first_two = z**7 + z**8
    # k=3h, j=3 with relative probabilities 2/3 and 1/3.
    f = (2*z**(-2)+z**(-6))/3
    # k=3 only, j=3+ell with mass 3^(-ell) conditional on k=3.
    # ell=1,2 give losses 16,20. Starting at ell=3,4 the
    # scaled terms have exponents 12,19 and repeat with period 8.
    k3 = z**9 * f/2 + z**12 + z**15 + (z**12 + z**19)/(1-z**8)
    # k=4,5,6 and ensuing triples. j=3 throughout.
    tail = (z**14 + z**17 + z**18*f)/(1-z**9)
    return arb(4)/9 + arb(8)/9*(first_two + k3 + tail)


def good_factor(x, sign):
    u2 = x**8*(1+x**7)/(1-x**8) - x**14/(1-x**7)
    u3 = x**10 + x**9*(1+x**7+x**10)/(1-x**9) - x**14/(1-x**7)
    return 1-x**14 + (1-x**7)**2 * (2*u3+(1+sign)*u2)


def coefficients(sign, n):
    """Taylor coefficients of I_p as a series in p^(-1/7)."""
    c = [0]*(n+1)
    c[0], c[14] = 1, -1
    for k in range(2, n+1):
        i = 7*k - 4*(k-int(k % 3 != 0))
        j = 7*k - 6*(k//2)
        for degree, mult in ((i, 2), (j, 1+sign), (7*k, -3-sign)):
            for shift, factor in ((0, 1), (7, -2), (14, 1)):
                if degree+shift <= n:
                    c[degree+shift] += mult*factor
    return c


def adjust(c, j, sign, power):
    """Multiply in place by (1-sign*x^j)^power, including negative powers."""
    for _ in range(abs(power)):
        if power > 0:
            for i in range(J, j-1, -1):
                c[i] -= sign*c[i-j]
        else:
            for i in range(j, J+1):
                c[i] += sign*c[i-j]


def exponents():
    plus, minus = coefficients(1, J), coefficients(-1, J)
    result = []
    for j in range(8, J+1):
        assert (plus[j]-minus[j]) % 2 == 0
        a = (plus[j]+minus[j])//2
        b = (plus[j]-minus[j])//2
        if not (a or b):
            continue
        result.append((j, a, b))
        for c, sign in ((plus, 1), (minus, -1)):
            adjust(c, j, 1, a)
            adjust(c, j, sign, b)
    assert plus == minus == [1]+[0]*J
    return result


def accelerated_product():
    exps = exponents()
    value = factor2() * factor3() * good_factor(1/arb(31).root(7), -1)
    units = [a for a in range(1, 125) if chi(a)]
    for j, a, b in exps:
        s = arb(j)/7
        zeta, ell = s.zeta(), arb(1)
        if b:
            ell = sum(chi(a0)*s.zeta(arb(a0)/124) for a0 in units) / arb(124)**s
        for p in EXCLUDED:
            zeta *= 1-arb(p)**(-s)
            ell *= 1-chi(p)*arb(p)**(-s)
        value *= zeta**a * ell**b
    for p in primes_up_to(P):
        if p in EXCLUDED:
            continue
        sign = chi(p)
        x = 1/arb(p).root(7)
        residual = good_factor(x, sign)
        for j, a, b in exps:
            y = x**j
            residual *= (1-y)**a * (1-sign*y)**b
        value *= residual

    # |R(z)| <= M on |z|=1/2 for each adjusted local function R.
    M = 2*sum(arb(abs(a)+abs(b))/(2**j-1) for j, a, b in exps).exp()
    rho = 2/arb(P).root(7)
    assert M*rho**(J+1)/(1-rho) < arb(1)/2
    s = arb(J+1)/7
    err = 2*M*2**(J+1)*arb(P)**(1-s)/((1-rho)*(s-1))
    print("Adjusted finite product with Euler factors restored", value)
    assert arb("35.48487840710380281") < value < arb("35.48487840710380282")
    print("Independent bound on absolute log of residual tail", err)
    return value * arb(0, err.upper()).exp()


if __name__ == "__main__":
    area = archimedean()
    assert arb("2.49673474882135658") < area < arb("2.49673474882135659")
    product = accelerated_product()
    answer = area * product / 4
    assert abs(answer - arb("22.14908224417917")) < arb("9e-15")
    print("Real area", area)
    print("I_2", factor2())
    print("I_3", factor3())
    print("Finite-place product", product)
    print("Distinct-field coefficient", answer)
