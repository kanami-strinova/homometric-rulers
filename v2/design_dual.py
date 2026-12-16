"""Exact lower certificate for the Fourier-weighted dual integral.

No floating-point evaluations of cosines, fractions or integrals enter the
proof.  Decimal expansion is for display only.
"""
from fractions import Fraction as R
from math import factorial

SCALE = 10**10


def cosine_upper(y):
    # For 0 <= y <= 5 the tail beginning at degree 26 alternates and the
    # absolute values decrease. The first omitted term is negative.
    assert 0 <= y <= 5
    return sum((-1)**j*y**(2*j)/factorial(2*j) for j in range(13))


def floor_decimal(y):
    return R((y*SCALE)//1,SCALE)


def nodal_lower(i,n):
    x=1-R(i,n)**3
    A=floor_decimal(1-cosine_upper(5*x)/2-R(225,16*n*n))
    B=2*(1-x)
    assert A>0
    if B==0:
        return R(0)
    # Unique root of A s^3+B s-2B over [0,2].
    L,U=R(0),R(2)
    for _ in range(42):
        m=(L+U)/2
        if A*m**3+B*m < 2*B:
            L=m
        else:
            U=m
    assert A*L**3+B*L <= 2*B <= A*U**3+B*U
    return floor_decimal(A*L+B*(1/U**2-1/U))


def certificate(n):
    vals=[nodal_lower(i,n) for i in range(n+1)]
    return 2*sum((vals[i]+vals[i+1])*((i+1)**3-i**3) for i in range(n))/n**3


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    bound=certificate(8192)
    print('rigorous rational lower bound',bound)
    print('approximate display',float(bound))
    assert bound>R(39375,10000)
