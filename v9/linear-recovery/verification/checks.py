"""Finite checks of Gaussian coefficients and polynomials."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, factorial, prod
from fractions import Fraction as F
import numpy as np

def pairings(items):
    if not items:
        yield ()
        return
    for i in range(1,len(items)):
        for rest in pairings(items[1:i]+items[i+1:]):
            yield ((items[0],items[i]),)+rest

def matching_check():
    total=0
    for j in range(1,8):
        hist=Counter()
        for pairs in pairings(tuple(range(2*j))):
            components=list(range(j))
            for x,y in pairs:
                a,b=components[x//2],components[y//2]
                if a!=b:
                    components=[a if u==b else u for u in components]
            hist[len(set(components))]+=1
        count=sum(hist.values())
        total+=count
        assert count==prod(range(1,2*j,2))
        for n in range(1,11):
            value=sum(number*n**cycles for cycles,number in hist.items())
            rhs=prod(n+2*i for i in range(j))
            assert value==rhs
            assert F(factorial(2*j)*value,4**j*factorial(j)**2*count)==F(rhs,2**j*factorial(j))
    print('matchings:',total,'; exact normalizations:',70)

def polynomial_check():
    # Distinct-index estimator of a scalar polynomial of a Rademacher mean.
    cases=0
    for N in range(2,9):
        m=min(N,5)
        c=[F((-1)**i,i+1) for i in range(m+1)]
        for origin in (F(-2,3),F(1,4)):
            for mean in (F(-1,2),F(0),F(2,3)):
                coeff=[sum(c[i]*comb(i,j)*(mean-origin)**(i-j) for i in range(j,m+1))
                       for j in range(m+1)]
                e=F(0)
                e2=F(0)
                for u in range(N+1):
                    prob=comb(N,u)*((1+mean)/2)**u*((1-mean)/2)**(N-u)
                    val=F(0)
                    for i in range(m+1):
                        prod_sum=sum(comb(u,l)*comb(N-u,i-l)*(1-origin)**l*(-1-origin)**(i-l)
                                     for l in range(i+1))
                        val+=c[i]*prod_sum/comb(N,i)
                    e+=prob*val
                    e2+=prob*val**2
                assert e==coeff[0]
                assert e2-e**2==sum(coeff[j]**2*(1-mean**2)**j/comb(N,j) for j in range(1,m+1))
                cases+=1
    print('exact translated polynomial means and variances:',cases)

def finite_field():
    total=0
    covs=0
    for j in (2,3,4):
        D=2**j
        P=D-1
        row=np.arange(1,D)
        masks=np.arange(D**j,dtype=np.uint64)[:,None]
        h=np.zeros((len(masks),P),dtype=np.int32)
        for i in range(j):
            col=((masks>>(i*j))%D).astype(np.int32)
            h^=col*((row>>i)&1)
        null=1+(h==0).sum(axis=1)
        total+=len(h)
        for r in range(1,j):
            q=2**r
            X=h[null==q]
            assert 4*len(X)*2**(r*r)>=D**j
            prob=(X[:,:,None]==np.arange(D)).reshape(len(X),-1).astype(float)
            target=(D*(q-2)+1)/(P*P)
            loc=np.eye(D)[np.zeros(P,dtype=int)]
            assert np.max(abs(prob.mean(axis=0).reshape(P,D)-1/D-target*(loc-1/D)))<1.e-12
            Y=(prob-prob.mean(axis=0))*((D-2)/q)**.5
            assert np.linalg.eigvalsh(Y.T@Y/len(Y))[-1]<=1+1e-10
            covs+=1
    print('Binary linear maps:',total,'fixed-rank covariance tests:',covs)

if __name__=='__main__':
    matching_check()
    polynomial_check()
    finite_field()
    print('PASS. Finite identities and bounds only.')
