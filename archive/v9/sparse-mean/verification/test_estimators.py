"""Finite identities and implementation checks. These do not estimate minimax risks."""
from math import comb, exp, log, inf
from fractions import Fraction as F
from itertools import product
import numpy as np
from estimators import estimate, estimate_ball, rate_scale

def main():
    # Check the posterior computation exactly for each block size.
    for b in range(2,81):
        bayes=sum(F(comb(b-1,j)*(b-1)**(b-1-j)*j,b**(b-1)*(j+1))
                  for j in range(b))
        assert bayes==F(b-1,b)**b
    print("Exact geometric posterior identities: 79")
    count=0
    # Direct product and log-domain tests. Include n=1 and n=2.
    for n in range(1,7):
        for nu in [2,2.5,4,20]:
            for row in product([-41.,-1.,0.,1.,13.],repeat=n):
                v=sum(row)/n
                lam2=9*exp(2*log(2)/(nu*n))
                d0=np.prod(1+np.square(row))
                keep=d0>lam2**n*max(1,v*v/lam2)
                if keep:
                    assert v*v<=d0*lam2**(1-n)*(1+1e-10)
                elif n>=2:
                    for x in [-16.,1.,50.]:
                        if x*x>lam2 and abs(v)<=2*abs(x):
                            dx=np.prod(1+(np.asarray(row)-x)**2)
                            assert x*x<=(4*2**n*dx)**(1/(n-1))*lam2*(1+1e-10)
                count+=1
    print("Product-test cases:",count)
    rng=np.random.default_rng(426)
    methods=0
    for n in (1,2,3,5,15,45,90,512):
        for p in (1,13,103):
            y=rng.normal(size=(n,p))
            y[:,::5]+=1000
            for s in sorted({1,p,max(1,p//4)}):
                for model in ("gaussian","moment","tail"):
                    for nu in (2.,3.5,8.,inf):
                        if nu==inf and model!="moment": continue
                        z=estimate(y,s,nu,model)
                        assert z.shape==(p,) and np.isfinite(z).all()
                        assert np.allclose(-z,estimate(-y,s,nu,model)) or (
                            model!="gaussian" and log(1+p/s)<n/64)
                        if model=="moment" and nu!=inf and n<=5:
                            l2=9*exp(2*log(1+p/s)/(n*nu))
                            v=np.mean(y,axis=0)
                            keep=np.prod(1+y*y,axis=0)>l2**n*np.maximum(1,v*v/l2)
                            assert np.allclose(z,np.where(keep,v,0.))
                        if model=="tail" and log(1+p/s)>=n/64:
                            lam=32*exp(log(1+p/s)/(n*nu))
                            for j in range(p):
                                m=abs(y[:,j].mean())
                                freq=False
                                if m>=lam:
                                    level=lam
                                    idx=0
                                    while level*2<=m:
                                        level*=2
                                        idx+=1
                                    freq=n==1 or np.count_nonzero(abs(y[:,j])>=level/4)>=n*(1-idx*log(2)/(4*log(level/8)))
                                assert np.isclose(z[j],y[:,j].mean() if freq else 0.)
                        assert np.allclose(estimate_ball(y,1,1e12,nu,model),y.mean(axis=0))
                        assert not estimate_ball(y,1,1e-12,nu,model).any()
                        methods+=1
    print("Estimator configurations:",methods)
    print("PASS. Finite formula and branch checks only.")
if __name__=="__main__":
    main()
