"""Finite checks for joint.md and full-log.md, not a proof of the asymptotic claims."""
import numpy as np
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits

def count(s):
    L = np.abs(s[:, None] - s)
    return np.bincount(L.ravel())

def gram(s, a, r):
    L = np.abs(s[:, None] - s)
    d = L.max()+1
    inv = np.linalg.inv((1+0.75*r)*np.eye(len(s)) + a*(L == 1))
    basis = (L[None,:,:] == np.arange(d)[:,None,None]).astype(float)
    return (inv @ basis @ inv).reshape(d,-1) @ basis.reshape(d,-1).T

def run():
    checks, worst, exact, ext = 0, 0., 0., 0.
    for D in range(2,11):
        for mask in range(1 << (D-2)):
            R = np.array([0]+[i+1 for i in range(D-2) if (mask >> i) & 1]+[D-1])
            if 0 in count(R):
                continue
            for J, J2 in [([0,1,3],[0,2,3]),([0,1,2,3,5],[0,2,3,4,5])]:
                if len(J)>3 and len(R)==D:
                    continue
                A, B = [(R[None,:]+D*np.array(X)[:,None]).ravel() for X in [J,J2]]
                assert np.all(count(A) == count(B)) and 0 not in count(A)
                for a, r in [(-0.5,1e-5),(-0.47,0.01),(0,1),(0.49,0.4),(0.5,1e-3)]:
                    V = np.linalg.inv((1+0.75*r)*np.eye(len(R))+a*(np.abs(R[:,None]-R)==1))
                    rho = abs(a) * np.sqrt(V[0,0]*V[-1,-1])
                    g = eigh(gram(B,a,r),gram(A,a,r),eigvals_only=True)
                    ratio = max(1/g[0],g[-1])
                    penalty = (1+rho)/(1-rho)
                    if len(J)==3:
                        worst = max(worst,ratio)
                        exact = max(exact, ratio/penalty)
                        assert ratio <= penalty+1e-7
                    else:
                        ext = max(ext, ratio)
                        assert ratio <= penalty**2+1e-7
                    checks+=1
    print('joint: %d design/parameter cases, maximum ratio on triples %.8g, max ratio/bound %.8g, extended %.8g'%(checks,worst,exact,ext))

def fourier():
    xs = np.linspace(-1,1,1201)
    for lam in np.linspace(-0.125,0.125,501):
        P = 1+lam*xs+lam**2*(xs**2-0.5)/2
        assert np.all(P>0)
        assert np.max(np.log(P)-lam*xs+lam**2/8)<1e-14
    gen = np.random.default_rng(31813)
    worst = 0
    for W in range(4,105):
        for f in [gen.random(W),gen.normal(size=W),np.ones(W)]:
            for ell in [1,2]:
                k = np.arange(W)
                moment = np.mean(np.abs(np.fft.fft(f)[ell*k%W]/W)**2)
                bound = 2*np.mean(f*f)/W
                assert moment <= bound+1e-13
                worst = max(worst,moment/bound)
    print('fourier: log-factor inequality on 601701 grid points, 606 Parseval checks, max moment/bound %.9f'%worst)
    # Deliberately small artificial caps exercise removal and rejection, not the asymptotic parameters.
    removed, skipped, pass_steps = 0.,0,0
    W=256
    k=np.arange(W)
    for _ in range(20):
        w=np.ones(W)
        for j in range(160):
            lam=gen.uniform(-0.125,0.125)
            x=np.cos(2*np.pi*gen.integers(1,W+1)*k/W)
            v=w*np.log(np.maximum(w,1e-200))
            delta=.075
            if max(abs((f*xx).mean()) for f in [w,v] for xx in [x,2*x*x-1])>delta:
                skipped+=1
                continue
            P=1+lam*x+lam**2*(x*x-0.5)/2
            nw=w*P
            u=np.mean(nw*(nw>np.exp(.5)))
            removed+=u
            nw[nw>np.exp(.5)]=0
            assert abs(nw.mean()-w.mean()+u)<=2*delta
            assert (nw*np.log(np.maximum(nw,1e-200))).mean()-v.mean() <= 3*delta+2*lam**2*w.mean()-.5*u
            w=nw
            pass_steps+=1
    print('stress trajectories: accepted %d skipped %d sum of deleted masses across 20 runs %.9f'%(pass_steps,skipped,removed))

if __name__ == '__main__':
    with threadpool_limits(limits=1):
        run()
        fourier()
