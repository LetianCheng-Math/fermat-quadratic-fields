"""Outward rational bounds for all the real constants in the note (Python 3)."""
from fractions import Fraction as Q
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# A lower bound for log(x) on [1,2], with a positive-term tail bound.
def series(x):
    assert 1 <= x <= 2
    u = (x-1)/(x+1)
    d = 32
    a = 2*sum((u**(2*i+1)/(2*i+1) for i in range(d)), Q(0))
    return a, a+2*u**(2*d+1)/((2*d+1)*(1-u*u))

L2,U2 = series(Q(2))
@lru_cache(None)
def loglo(x):
    x = Q(x)
    assert x>0
    n=0
    while x<1:
        n-=1
        x*=2
    while x>2:
        n+=1
        x/=2
    return series(x)[0] + n*(L2 if n>=0 else U2)

def loghi(x):
    return -loglo(1/Q(x))

def atanlo(x, terms):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(terms))
# Machin, with an even partial sum for the positive term.
pi_lo = 16*atanlo(Q(1,5),10)-4*atanlo(Q(1,239),5)
# The error H_n - log(n) - gamma is smaller than 1/(2n)
# by strict convexity of 1/x on each [k,k+1].
n=200
gamma_lo = sum(Q(1,j) for j in range(1,n+1))-loghi(n)-Q(1,2*n)
q=Q(1,3)
ell=1-q
# Band [1,3) and a balanced twelve-row matrix.
fee_hi = (5*loghi(3)/2-L2-gamma_lo-loglo(2*pi_lo)+loghi(6)/2)
print("upper bound on spectral constant",float(fee_hi))
assert fee_hi < Q(".5343")
assert loghi(3)/4+2*U2/3 + U2/2+loghi(3)/4 < Q("1.36")
assert Q(31*947,15000) < Q("2.002")
slope = Q(".15")-Q(".07")/17-Q(".56")/6
slack = 31*slope-Q(".15")*U2-Q(".56")*Q("1.36")-ell
assert slack > Q(".09")
print("stability margin at ph=31 exceeds",float(slack))
g=[Q(".1647"),Q(".0651")]
# (threshold m, offset in c for both flags, c-d, two weights, allowed loss)
table=[
    (17, (0,0), 1, ("4.70","3.57"), "0"),
    (Q(17,2), (0,0), 1, ("2.30","1.75"), ".25"),
    (Q(17,2), (1,1), 3, ("2.09","1.21"), ".50"),
    (17, (Q(-3,2),Q(-1,2)), 1, ("3.86","3.36"), ".52"),
    (Q(17,2), (Q(-3,2),Q(-1,2)), 1, ("1.43","1.48"), ".77"),
]
for m,offset,loss,ws,allowance in table:
    for j in (0,1):
        c = Q(m)/2+offset[j]
        d = c-loss
        w = Q(ws[j])
        assert Q(16-2*j,100)*m<=w<=Q(".56")*c
        u=d/w
        v=max(1,min(3,(2*c-d)/w))
        u,v=Q(u),Q(v)
        assert 1<=u<=v<=3
        S=U2/2+(loghi(3) if j else -loglo(3))/4
        lower=(w*(loglo(u*v/3)-S)+d*(1/u-1/v)+2*c*(1/v-q))/(2*ell)
        deficit = g[j]*m - lower
        print(f"m={str(m):4} j={j} c={str(c):5} d={str(d):5} w={ws[j]} "
              f"approx gain {float(lower):.8f}  approx deficit {float(deficit):.8f}  limit {allowance}")
        assert deficit + Q(".0015") < Q(allowance)

C=Q(2,3)*U2+loghi(3)/4+Q(".5343")+sum(g)*U2+Q(".52")*loghi(3)
lam=sum(g)-Q(1,6)
print("additive constant upper",float(C),"lambda",lam)
assert C<Q("2.002") and lam==Q(947,15000)
assert 17*lam-1-g[1]==Q(49,6000)>0
assert (127*lam-1-g[1])*L2/2>Q("2.002")+U2/2
for p,M in [(17,110),(19,65),(23,32),(29,16),(41,8),(61,4),(83,2)]:
    k=lam*p-g[1]
    # log(L/2) < (2*C+(log 3)/2)/k - (log 3)/2
    rhs=(2*Q("2.002")+loghi(3)/2)/k-loglo(3)/2
    assert rhs<loglo(Q(M+1,2))
    print("p >=",p,": L <=",M)
print("All rational comparisons passed.")
