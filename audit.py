"""Second check of the six flags, the ten local rates and the height constants.

Uses python-flint 0.9.0 for interval arithmetic.  The integral is bounded
by integer lower sums after inversion, independently of the analytic formula
and breakpoint conventions in bounds.py. Run without -O.
"""
from flint import arb as R, ctx
from math import gcd
ctx.prec = 160
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Elements a+b*omega with omega^2+omega+1=0.
def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d

def diff(x, y):
    return x[0]-y[0], x[1]-y[1]

def times(n, x):
    return n*x[0], n*x[1]

one, om, om2 = (1,0), (0,1), (-1,-1)
rho = diff(om, om2)
assert mul(rho, rho) == (-3,0)
for j, flags in enumerate([[(0,1),(1,-1),(1,0)], [(2,-1),(1,1),(1,-2)]]):
    for z, (a,b) in zip([one,om,om2], flags):
        xi = times((-1)**j, z)
        assert mul(xi, mul(xi,xi)) == ((-1)**j,0)
        u,v = diff(one,xi), diff(om,mul(om2,xi))
        assert times(a,v)==times(b,u) and gcd(a,b)==1
        assert a*a+a*b+b*b == 3**j
        # det(alpha, R(U)) has slope b-a*omega^2.
        slope=diff(times(b,one),times(a,om2))
        assert slope[0]**2-slope[0]*slope[1]+slope[1]**2 == 3**j
print("The six primitive directions and their metric norms agree.")

N=2**18
S=10**12
def integral_lower(c100, d100, w100):
    # With t=1/u the integrand is min(w/t,d,2c-w/t) dt.
    # A cell is [k/(3N),(k+2)/(3N)].  Round both variable terms down.
    A=w100*(S//100)*3*N
    B=d100*(S//100)
    C=2*c100*(S//100)
    total=sum(min(A//(k+2),B,C+(-A)//k) for k in range(N,3*N,2))
    return R(total*2)/(3*N*S)

# The weights are in hundredths. Use the structural local formulas for c,d.
rates=[R(1647)/10000, R(651)/10000]
l2,l3=R(2).log(),R(3).log()
for prime,e,weights in [(5,1,(470,357)), (5,2,(230,175)), (2,2,(209,121)),
                        (3,1,(386,336)), (3,2,(143,148))]:
    for j,W in enumerate(weights):
        M=1700//e
        C=M//2
        if prime==3:
            C+=100*j-150
        if prime==2:
            C+=100
        D=C-(300 if prime==2 else 100)
        Sflag=(2*R(3)**j/R(3).sqrt()).log()/2
        gain=3*(integral_lower(C,D,W)-Sflag*W/100)/4
        loss=R((2 if prime==2 else 1) if e==2 else 0)/4
        if prime==3:
            loss+=R(13)/25
        margin=gain+loss-rates[j]*M/100
        assert margin > R(15)/10000
        print(f"prime={prime} e={e} j={j} certified margin above 0.0015, lower estimate {float(margin):.9f}")
# The first row also covers the weaker unramified dyadic choice.
# A separate Arb evaluation of the band, matrix, stability and cutoff.
H=R(3).log()+3*l3/2-l2-R.const_euler()-(2*R.pi()).log()+R(6).log()/2
B=l3/4+2*l2/3+H+sum(rates)*l2+13*l3/25
assert B<R(2002)/1000
lam=sum(rates)-R(1)/6
assert 17*lam-rates[1]>1
assert (127*lam-rates[1]-1)*l2/2>R(2002)/1000+l2/2
assert (R(15)/100-R(7)/1700-R(56)/600)*31-15*l2/100-R(56)*136/10000>R(2)/3
print("Matrix and band constant =",H)
print("Upper constant before rounding =",B)
for p,M in [(17,110),(19,65),(23,32),(29,16),(41,8),(61,4),(83,2)]:
    ub=2*((2*R(2002)/1000+l3/2)/(lam*p-rates[1])).exp()/R(3).sqrt()
    assert ub<M+1
    print("p >=",p,"L <",ub)
