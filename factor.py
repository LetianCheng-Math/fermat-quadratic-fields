"""Independent integer factorization. Run with python-flint 0.9.0."""
from itertools import product
from math import gcd, isqrt
from multiprocessing import Pool
from flint import fmpz_poly as Z


def task(pair):
    p, w = pair
    T = Z([0, 1])
    start = T**p + 1
    cyclo = T*T + T + 1
    tested = found = 0
    for v in range(1, w+1):
        for u in range(1, v+1):
            if gcd(u, v, w) > 1:
                continue
            for i, j in product([-1, 1], repeat=2):
                # Eliminate a coordinate of *smallest* coefficient.
                f = u**p * start - (i*v*T + j*w)**p
                content, factors = f.factor()
                check = Z([int(content)])
                for g, m in factors:
                    check *= g**m
                    if g.degree() == 2:
                        if (u, i*v, j*w) != (1, 1, 1) or g != cyclo or m != 1 + (p % 3 == 1):
                            raise ArithmeticError((p, u, i*v, j*w, g))
                        found += 1
                if f != check:
                    raise ArithmeticError("reconstruction failed")
                tested += 1
    return tested, found


def bound(p):
    for q, M in [(83,2), (61,4), (41,8), (29,16), (23,32), (19,65), (17,110)]:
        if p >= q:
            return M


if __name__ == '__main__':
    total = 0
    with Pool(6) as pool:
        for p in range(17, 127):
            if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                continue
            parts = pool.map(task, [(p,w) for w in range(bound(p),0,-1)], chunksize=1)
            n, f = map(sum,zip(*parts))
            if f != 1:
                raise ArithmeticError((p,n,f))
            total += n
            print(f'p={p} M={bound(p)} polynomials={n} quadratic factors={f}', flush=True)
    if total != 943808:
        raise ArithmeticError(total)
    print(f'{total} polynomials checked. The only irreducible quadratic is T^2+T+1.')
