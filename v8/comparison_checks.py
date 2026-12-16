"""Finite identity checks for comparison.tex. Python >=3.10 and NumPy.
Run 'python comparison_checks.py'. These are not minimax risk simulations.
An angular grid is exact for the quadratic Fisher average, not for the KL.
"""
from collections import defaultdict
from itertools import combinations, product
from math import factorial
import numpy as np

rng = np.random.default_rng(7162026)
total = pairs = runs = projections = sign_sums = ell_checks = 0
max_gap = max_diag = max_kl = max_op = 0.
op = lambda A: np.max(np.abs(np.linalg.eigvalsh(A)))
def same(x,y):
    global max_gap
    gap = float(np.max(np.abs(x-y)) / max(1., np.max(np.abs(x)), np.max(np.abs(y))))
    max_gap = max(max_gap,gap)
    assert gap < 3.e-10, (gap,x,y)

def check(d,S,m):
    global runs,projections,sign_sums,max_diag,max_kl,max_op,ell_checks
    lag = np.arange(d)
    full = np.abs(lag[:,None] - lag)
    dist = np.abs(S[:,None]-S)
    ah = m*np.where(lag,2,1)
    om = (d-lag)*np.where(lag,2,1)
    same(ah,np.bincount(dist.ravel(),minlength=d))
    same(om,np.bincount(full.ravel(),minlength=d))
    z = rng.normal(size=d)
    z /= op(z[full])
    F = np.eye(d)[dist].transpose(2,0,1)
    same(np.einsum('hij,lij->hl',F,F),np.diag(ah))
    same(np.sum(z[full]**2),om@(z*z))
    same(np.sum(z[dist]**2),ah@(z*z))
    # The test statistic, as computed in the observed and lag spaces
    x = rng.normal(size=(3,len(S)))
    gram = x.T@x / len(x)
    pooled = np.einsum('ij,hij->h',gram,F)/ah
    same(np.mean(np.einsum('ki,ij,kj->k',x,z[dist],x)),(z*ah)@pooled)
    # Real cosine projections on all pairs of residue classes
    for mod in (2,3,4,5,7):
        grid = 2*np.pi*np.arange(mod)/mod
        cosine = np.cos(np.outer(grid,lag))
        for j in range(1+mod//2):
            weights = (1 if (2*j)%mod == 0 else 2)*np.cos(j*grid)/mod
            mask = ((lag-j)%mod==0)|((lag+j)%mod==0)
            same(weights@cosine,mask.astype(float))
            assert op((mask*z)[full]) <= np.abs(weights).sum()+1.e-10
            projections += 1
    # Check the even trace moment over every sign pattern on up to four groups.
    blocks = np.stack([(z*(lag%4==j))[full] for j in range(4)])
    powers = np.array([op(X)**2 for X in blocks])
    signs = np.array(list(product([-1,1],repeat=4)),dtype=float)
    eig = np.linalg.eigvalsh(np.einsum('aj,jkl->akl',signs,blocks))
    sign_sums += len(signs)
    for ell in (1,2,3,4):
        pairing = factorial(2*ell)/(2**ell*factorial(ell))
        assert np.mean(np.sum(eig**(2*ell),axis=1)) <= d*pairing*powers.sum()**ell+1.e-8
        ell_checks += 1
    phase = 2*np.pi*np.arange(8*d)/(8*d)
    c = np.cos(np.outer(phase,lag))
    y = c*z
    same(y.T@y/len(c),np.diag(z*z*np.where(lag,.5,1.)))
    max_op = max(max_op,op(y[:,full]))
    assert max_op <= 1+2.e-12
    for a,r in ((0.,1.),(.5,.03),(-.5,.2),(.43,.001)):
        beta = ((1+r)/(1-2*abs(a)+r))**1.5
        H = np.eye(len(S))*(1+r)+a*(dist==1)
        K = np.linalg.inv(H)
        M = K@F
        Fisher = np.einsum('hij,lji->hl',M,M)/2
        max_diag = max(max_diag,float(np.max(np.diag(Fisher)/(2*beta*m))))
        assert max_diag <= 1+1.e-10
        same(np.mean(np.einsum('th,hl,tl->t',y,Fisher,y)),
             (z*z*np.where(lag,.5,1.))@np.diag(Fisher))
        alpha = 1/(4*np.sqrt(beta))
        U = H - np.eye(len(S))*r/4
        W = np.linalg.inv(np.linalg.cholesky(U))
        V = W@(alpha*r*y[:,dist])@W.T
        eig = np.linalg.eigvalsh(V)
        assert np.max(np.abs(eig)) <= 1/3+1.e-10
        kl = np.sum(eig-np.log1p(eig),axis=1)/2
        quad = np.einsum('th,hl,tl->t',y,Fisher,y)*(alpha*r)**2
        assert np.all(kl<=2*quad+1.e-12)
        max_kl = max(max_kl,float(kl.mean()/((alpha*r)**2*beta*(ah@(z*z)))))
        runs += 1

windows = 0
for d in range(3,65):
    theta = 2*np.pi*np.arange(8*d)/(8*d)
    for b in range(1,(d+1)//2):
        def fejer(m):
            return (np.sinc(m*theta/(2*np.pi))/np.sinc(theta/(2*np.pi)))**2*m
        density = -2*np.cos(d*theta)*(2*fejer(2*b)-fejer(b))
        assert 1+np.mean(abs(density)) <= 7+1.e-10
        lag = np.arange(d)
        coeff = 1+np.mean(density[:,None]*np.cos(np.outer(theta,lag)),axis=0)
        same(coeff, np.clip((d-lag-b)/b,0.,1.))
        same(2*(d-lag[lag>d-2*b]).sum(),2*b*(2*b-1))
        windows += 1
print("Fejer windows d=3..64, all positive integer b with 2b<d:",windows)
for d in range(3,17):
    classes = defaultdict(list)
    for bits in range(1<<(d-2)):
        S = (0,)+tuple(1+i for i in range(d-2) if bits>>i&1)+(d-1,)
        hist = [0]*d
        hist[0] = len(S)
        for i,j in combinations(S,2):
            hist[j-i] += 1
        if min(hist)==0:
            continue
        total += 1
        if S <= tuple(d-1-i for i in S[::-1]):
            classes[tuple(hist)].append(S)
    for m,collection in classes.items():
        for A,B in combinations(collection,2):
            pairs += 1
            for S in (A,B):
                check(d,np.array(S),np.array(m))
assert pairs and runs==8*pairs
print("d=3..16; include both endpoints; enumerate all interiors; seed=7162026")
print("complete rulers (including reflections):",total)
print("unordered nonmirror homometric pairs, representatives modulo reflection:",pairs)
print("design / MA center / radius combinations:",runs)
print("cosine projection checks:",projections)
print("signed matrix sums:",sign_sums,"; moment bounds:",ell_checks)
print(f"max normalized residual of equalities: {max_gap:.2e}")
print(f"max phase contraction ratio (zero angle included): {max_op:.9f}")
print(f"max diagonal J_hh/(2 beta m_h): {max_diag:.9f}")
print(f"max grid-average KL/(alpha^2 beta ||r z||_a^2): {max_kl:.9f}")
print("PASS. Only finite identities and inequalities checked, no risk or asymptotic estimates.")
