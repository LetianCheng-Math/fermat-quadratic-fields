"""Independent check by factorization over the integers with python-flint 0.9.0."""
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from flint import fmpz_poly as Z

t = Z([0, 1])
def prime(d):
    return d > 1 and all(d % i for i in range(2, isqrt(d) + 1))

count = 0
for p in filter(prime, range(17, 83)):
    lines = quadratics = 0
    for u, v, w in combinations_with_replacement(range(1, 17), 3):
        if gcd(u, v, w) != 1:
            continue
        for i,j in product([-1,1],repeat=2):
            # Use the smallest coefficient as denominator, and keep all ties.
            f = u**p*(t**p + 1) - (i*v*t + j*w)**p
            content, factors = f.factor()
            check = Z([int(content)])
            for g,m in factors:
                check *= g**m
                if g.degree() == 2:
                    if (u, i*v, j*w) != (1, 1, 1) or g != t**2+t+1 or m != 1 + (p % 3 == 1):
                        raise ValueError((p,u,i*v,j*w,g))
                    quadratics += 1
            if check != f:
                raise ArithmeticError("failed reconstruction")
            lines += 1
    if lines != 2608 or quadratics != 1:
        raise ArithmeticError("unexpected factorization count")
    print(f"{p=} {lines=} {quadratics=}",flush=True)
    count += lines
print(f"{count=} all irreducible quadratics are T^2+T+1")
