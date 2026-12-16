"""Section 9. Check integer bridge products and the two-channel filter.

Only a local group of ordinary integer products is needed here. Other
scripts test coverage, directness and the global lift independently.
"""
from fractions import Fraction as F
from itertools import product
import numpy as np


def rho(h,t):
    # Variance-one MA process on the t-spaced sublattice.
    return {0:F(1),t:F(2,5),2*t:F(1,10)}.get(abs(h),F(0))


def bridge(t):
    p=2*t
    b=11
    q=p*b
    c=2*q+1
    # The mask labels supply common additive constants to the starts
    # and ends. Test two low digits, including the lower central edge.
    m=125
    N=b*m
    L=q*N
    assert N>4*(c+1)
    w=3
    hbase=10*L
    area=0
    for low in (c*(q-1),L-q):
        h=hbase+low
        n0=t*(b-2*w-2)
        rows={(e,j):[] for e in range(-w,w+1) for j in range(2)}
        for a in range(q):
            i,u=divmod(a,p)
            ip=((low+a)*pow(c,-1,q))%q
            jp=(low+a-c*ip)//q
            assert 0<=jp<N
            x=p*i-c*ip
            y=hbase+q*jp-u
            assert y-x==h
            if not w+1<=i<=b-2-w:
                continue
            for (e,j), pairs in rows.items():
                if (u>=t)!=(e%2==0):
                    continue
                k=(e+1)//2
                xx=x-p*k
                yy=y+t*(j-(e%2))
                assert 0<=i-k<b and 0<=u-t*(j-(e%2))<p
                assert yy-xx==h+(e+j)*t
                pairs.append((xx,yy))
        assert all(len(row)==n0 for row in rows.values())
        # Expand the fourth moments over all pairs, including the second
        # pairing, before comparing with the proposed edge covariance.
        for (e,j), (f,k) in product(rows,repeat=2):
            total=sum(rho(x-u,t)*rho(y-v,t)+rho(x-v,t)*rho(y-u,t)
                      for x,y in rows[e,j] for u,v in rows[f,k])
            target=0 if (e-f)%2 else rho((e-f)*t,t)*rho((j-k)*t,t)
            assert total/n0==target
            area+=1
    print(f"stride {t}, q={q}, exact product-covariance entries {area}")


def fourier(t,f):
    count=8192
    theta=2*np.pi*np.arange(count)/count
    density=f(theta)
    assert abs(density.mean()-1)<1e-10 and min(density)>0
    a=np.mean(density*np.cos(t*theta))
    target=np.mean(density*(1-a*a)/(1-a*a*np.cos(t*theta)**2))
    errors=[]
    for cutoff in (0,2,8,24,64):
        # D is formed by a finite geometric expansion. The identity
        # B+zD=1 enforces unbiasedness before taking any limit.
        total=0.
        for sign in (1,-1):
            z=sign*np.exp(1j*t*theta)
            D=.5*(z.conj()-a)*sum((a*z.real)**u for u in range(cutoff+1))
            B=1-z*D
            assert np.max(np.abs(B+z*D-1))<1e-12
            total+=np.mean(density*(abs(B)**2+abs(D)**2+2*a*(B.conj()*D).real))
        errors.append(total-target)
    assert min(errors)>-1e-12 and errors[-1]<1e-9
    assert target<1 and all(v>=u-1e-11 for v,u in zip(errors,errors[1:]))
    print(f"stride {t}, r_t={a:.7f}, H_t={target:.8f}, "
          f"cutoff-64 error below 1e-9")
    return target


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for t in (1,2,3):
        bridge(t)
    for a in (1/3,-.45):
        h=fourier(1,lambda w:1+2*a*np.cos(w))
        assert abs(h-(1-a*a)**.5)<1e-12
    for t in (1,2,3):
        fourier(t,lambda w:(1-.64)/(1+.64-1.6*np.cos(w)))
    print("All local covariance identities and filter comparisons passed.")
