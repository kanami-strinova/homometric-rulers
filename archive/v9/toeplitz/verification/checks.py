"""Finite checks of Gaussian coefficients, polynomials and sampling geometry."""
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

def counts(S):
    dist=abs(S[:,None]-S)
    m=np.bincount(dist.ravel())
    m[1:]//=2
    return m

def tables(d):
    hist=defaultdict(list)
    for i in range(1<<(d-2)):
        lst=[0]+[l+1 for l in range(d-2) if i>>l&1]+[d-1]
        if lst> [d-1-u for u in lst[::-1]]:
            continue
        S=np.array(lst)
        m=counts(S)
        if min(m):
            hist[tuple(m)].append(S)
    for designs in hist.values():
        yield from combinations(designs,2)

def geom():
    rng=np.random.default_rng(81791)
    pairs=runs=0
    maxratio=maxdiff=maxgain=0.
    for d in range(2,17):
        for A,B in tables(d):
            pairs+=1
            for A1,B1 in [(A,B),(B,A)]:
                m=counts(A1)
                assert np.array_equal(m,counts(B1))
                ah=m*np.where(np.arange(d)==0,1,2)
                plus=np.union1d(B1,B1-1)
                mh=counts(plus)[:d]
                gamma=mh/m
                dist=abs(B1[:,None]-B1)
                dp=abs(plus[:,None]-plus)
                full=abs(np.arange(d)[:,None]-np.arange(d))
                R=np.diag((-1.)**np.arange(d))
                for a,r in [(-.5,1.e-5),(-.5,.8),(-.2,.2),(0.,1.),(.3,.15),(.5,.001)]:
                    runs+=1
                    s=-1 if a>0 else 1
                    C=(1+.75*r)*np.eye(len(B1))+a*(dist==1)
                    G=(B1[:,None]==plus).astype(float)-s*(B1[:,None]-1==plus)
                    assert np.linalg.eigvalsh(C-G@G.T/4).min()>=-1.e-11
                    Q=np.eye(d)-s*.5*(full==1)
                    Q[0,1]=-s
                    assert np.array_equal(Q+R@Q@R,2*np.eye(d))
                    z=rng.normal(size=d)
                    direct=(Q@z)[dist]
                    maxdiff=max(maxdiff,float(abs(direct-.5*G@np.r_[z,0][dp]@G.T).max()))
                    W=np.linalg.inv(np.linalg.cholesky(C))
                    M=(np.eye(d)[dist].transpose(2,0,1)/np.sqrt(ah)[:,None,None])
                    L=(W@M@W.T).reshape((d,-1)).T
                    eta=(1-2*abs(a)+r)/(1+r)
                    assert np.linalg.norm(L,2)**2<=4/eta**2+1.e-10
                    assert np.max(np.sum(L**2,axis=0))<=6*eta**(-1.5)+1.e-10
                    Lq=L@np.diag(np.sqrt(ah))@Q@np.diag(1/np.sqrt(ah))
                    gain=np.linalg.norm(Lq@np.diag(gamma**(-.5)),2)**2/4
                    maxgain=max(maxgain,float(gain))
                    assert gain<=1+1.e-10
                    q=(d+1)//2
                    th=np.pi*(np.arange(q)+.5)/q
                    for t in th[s*np.cos(th)<1.e-12]:
                        y=np.exp(1j*B1*t)
                        v=np.vdot(W@y,W@y).real/(2*len(plus))
                        maxratio=max(maxratio,float(v))
                        assert v<=1+1.e-10
    assert pairs==47 and maxdiff<1.e-10
    print('d=2..16 nonmirror homometric pairs:',pairs,'; orientation/parameter cases:',runs)
    print('max factorization residual %.3g; max directional energy ratio %.5f; max weighted squared transfer ratio %.5f'%
          (maxdiff,maxratio,maxgain))

def grid():
    for d in range(2,258):
        q=(d+1)//2
        theta=np.pi*(np.arange(q)+.5)/q
        c=np.cos(np.outer(np.arange(d),theta))
        assert np.max(abs(c.mean(axis=1)-np.eye(d)[0]))<1.e-11
        assert np.max(abs(c[:q]@c[:q].T/q-np.diag(np.r_[1.,np.full(q-1,.5)])))<1.e-11
        for sign in (1,-1):
            assert np.sum(sign*np.cos(theta)<1.e-12)*2>=q
    print('cosine sign grids d=2..257 passed')


def step_check():
    runs=0
    rng=np.random.default_rng(1712)
    residual=0.
    for d in range(2,41):
        eye=np.eye(d)
        marks=np.arange(d)
        cos=np.cos(np.pi*np.outer(np.arange(2*d),marks)/d)
        for s in (-1,1):
            for k in range(1,d):
                M=np.eye(d)
                for i in range(d):
                    M[i,abs(i-k)]-=s**k/2
                    if i+k<d:
                        M[i,i+k]-=s**k/2
                coeff=np.where(marks==0,1.,np.where(2*marks==k,.25,.5))
                residual=max(residual,float(abs(M*(cos.T@cos/(2*d))-np.diag(coeff)).max()))
                assert np.linalg.matrix_rank(M)==d
                z=rng.normal(size=d)
                dist=abs(marks[:,None]-marks)
                label=np.arange(-k,d)
                distp=abs(label[:,None]-label)
                G=(marks[:,None]==label).astype(float)-s**k*(marks[:,None]-k==label)
                Tplus=np.r_[z,np.zeros(k)][distp]
                assert np.max(abs((M@z)[dist]-G@Tplus@G.T/2))<1.e-10
                C0=np.eye(d)-.5*s*(dist==1)
                assert np.linalg.eigvalsh(4*k*k*C0-G@G.T).min()>=-1.e-9
                if k==1:
                    F=np.eye(d)
                    F[0,1]=s
                    alt=np.diag((-1.)**marks)
                    ref=2*np.eye(d)
                    ref[1,1]-=1
                    assert np.array_equal(M@F+alt@M@F@alt,ref)
                runs+=1
    assert residual<1e-10
    print('all steps d=2..40:',runs,'; max recovery residual %.3g'%residual)

def chi_check():
    examples=[]
    for D0 in list(range(6,160,2))+[256,512,1024]:
        R=np.union1d(np.arange(0,D0,2),np.arange(D0-int(D0**.5),D0))
        A=np.sort(np.concatenate([R,R+D0,R+3*D0]))
        B=np.sort(np.concatenate([R,R+2*D0,R+3*D0]))
        m=counts(A)
        assert min(m)>0 and np.array_equal(m,counts(B))
        assert not np.array_equal(A,4*D0-1-B[::-1])
        chi1,chi2=[max(counts(np.union1d(B,B-k))[:4*D0]/m) for k in (1,2)]
        examples.append((D0,chi1,chi2))
    assert max(y for _,x,y in examples)<=6
    print('step example tables:',len(examples),'; last D0,chi1,chi2:',tuple(map(float,examples[-1])))

if __name__=='__main__':
    matching_check()
    polynomial_check()
    geom()
    grid()
    step_check()
    chi_check()
    print('PASS. Finite identities and bounds only.')
