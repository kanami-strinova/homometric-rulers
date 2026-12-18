"""Exact interval tests and a finite check of the two centering operations."""
import math
import numpy as np
from fractions import Fraction
from itertools import product
from pathlib import Path

def tests():
    num=0; err=Fraction(0)
    for j in [2**s + rem for s in (32,64,128,256,512,1024) for rem in range(4)]:
        # b_i ranges over the entire carrier interval; extrema suffice for
        # the affine discrepancy. This does not test the v11 selection lemma.
        V=j**5
        D=(2*(j**8//(4*V)-1))//3
        q=int(math.log(j)/20)
        N=math.isqrt(q**5)
        if N*N<q**5: N+=1
        upper=math.ceil(math.exp(12*q))
        k0=D//2
        U=(2*(4*V*D+2*V)+k0)//(2*k0)
        b=(5*U+7)//8
        u=U//8
        K=j**8//U
        n=math.isqrt(j**5)
        if n*n<j**5: n+=1
        assert K>n
        for freq in [1,upper]:
            h=4*V*(D+16*N*N*freq)+2*V
            k=k0+8*N*N*freq
            x=abs(h-k*U)
            assert 0<k<K-1
            assert x+u<=2*V and 2*V+x<b and U-(2*V+x)>=b
            err=max(err,Fraction(x,V))
            num+=1
    print("Exact integer endpoint tests:",num,"max center offset divided by V",float(err))

rng=np.random.default_rng(20261218)
def coarse(z):
    ids=np.arange(len(z))
    lag=ids[None,:]-ids[:,None]
    return np.where(lag>=0,z[abs(lag)],np.conj(z[abs(lag)]))
def op(z):
    return max(abs(np.linalg.eigvalsh(coarse(z))))
def matrix_checks():
    trials=0; worst=0
    for U,K,tail in product([128,133,192], [2,5,9], [0,1,35]):
        d=U*K+tail
        m=1+rng.integers(0,100000,size=d)
        D=rng.random(size=d)<.53
        b=(5*U+7)//8
        s=np.arange(1-b,b)
        t=1-abs(s)/b
        h=abs(U*np.arange(K)[:,None]+s)
        beta=np.sum(t**2*D[h]/m[h],axis=1)
        for angle in rng.uniform(-3,3,5):
            M=np.zeros((K,d),complex)
            for k in range(K):
                np.add.at(M[k],h[k],t*np.exp(1j*s*angle))
            V=M*D/np.sqrt(m)/np.sqrt(beta)[:,None]
            for J in (V.real,V.imag):
                eig=np.linalg.eigvalsh(J@J.T)[-1]
                worst=max(worst,eig)
                assert eig<=8+1.e-9
            z=rng.normal(size=d)/d**.5
            g=M@(z*D)
            e=M@(z*(~D))
            r=op(g+e)
            ehat=e+M@(rng.normal(size=d)*(~D)/d**.5)
            # A finite set including g in this diagnostic serves only to
            # check the deterministic norm implication; not an estimator.
            choices=[g]+[g*a for a in [-1.,0.,.1,.5,1.1,2.]]
            g0=min(choices,key=lambda v:op(v+ehat))
            assert op(g-g0)<=2*(r+op(e-ehat))+1.e-8
            H=rng.random(size=K)<.4
            read=M@(rng.normal(size=d)*D)
            assert np.allclose(((read-g0)-(g-g0))[H],(read-g)[H])
            trials+=1
    print("Overlap and shift checks:",trials,"largest squared row-map norm",worst)
tests()
matrix_checks()
print("All finite tests passed.")
