"""Deterministic finite stress checks. These are not proofs or minimax simulations."""
import numpy as np
import sympy as sp

def require(ok):
    if not ok:
        raise ArithmeticError("check failed")

def norm(A):
    return np.linalg.norm(A, ord=2)

def sub(A, s):
    return A[np.ix_(s, s)]

def cosine():
    count, err = 0, 0.
    rng = np.random.default_rng(20261216)
    for d in range(2, 42):
        ii = np.arange(d)
        lags = abs(ii[:, None] - ii[None, :])
        for p in range(1, d+1):
            q = (d+p-1)//p
            jj = np.arange(q)
            B = np.cos(np.pi/q*np.outer(jj, jj+.5))/q
            E = B@B.T - np.diag([1/q]+[.5/q]*(q-1))
            err = max(err,norm(E))
            for u in (np.ones(q),rng.uniform(-1,1,q),rng.choice([-1.,1.],q)):
                c = np.zeros(d)
                c[::p] = B@u
                T = c[lags]
                require(norm(T) <= 1+1.e-10)
                ix = np.argsort(ii%p,kind='stable')
                ref = np.zeros((d,d))
                lo = 0
                for h in range(p):
                    m = len(ii[h::p])
                    ref[lo:lo+m,lo:lo+m] = c[::p][abs(jj[:m,None]-jj[None,:m])]
                    lo += m
                require(np.allclose(sub(T,ix),ref,atol=1.e-12))
                count += 1
    require(err < 1.e-11)
    print("Embedded cosine priors:",count,"tests; largest Gram error %.2g"%err)

def exact():
    # Every complete ruler in these dimensions, with reflection retained.
    count = isolated = 0
    for d in range(6,10):
        for mask in range(1<<(d-2)):
            s = [0]+[j for j in range(1,d-1) if mask>>(j-1)&1]+[d-1]
            k = len(s)
            bins = [[(x,y) for x in s for y in s if y-x==h] for h in range(d)]
            if not all(bins):
                continue
            D = [sp.Matrix(k,k,lambda i,j: int(abs(s[i]-s[j])==h)) for h in range(d)]
            for a in (sp.Rational(-1,2),sp.Rational(2,5),sp.Rational(1,2)):
                r = sp.Rational(1,7)
                C = (1+r)*D[0]+a*D[1]
                K = C.inv()
                G = [K*X for X in D]
                J = sp.Matrix(d,d,lambda i,j:(G[i]*G[j]).trace()/2)
                require(J.det()>0)
                for h in range(1,d):
                    if all(all(abs(z-w)!=1 for w in s) for pair in bins[h] for z in pair):
                        require(J[h,h]==len(bins[h])/(1+r)**2)
                        isolated += 1
                for h in range(2,d//2+1):
                    z = sp.eye(d)[:,h]+a/(1+r)*(sp.eye(d)[:,h-1]+sp.eye(d)[:,h+1])
                    mass = sum(map(len,bins[h-1:h+2]))
                    require((z.T*J*z)[0] <= 4*mass)
                count += 1
    require(isolated>0)
    print("Exact rational Fisher matrices:",count,"isolated positive lags:",isolated)

def signs():
    trials = 0
    rng = np.random.default_rng(8013)
    for d in (6,7,8,9,12,17,26,35):
        ds = np.arange(d)
        m = abs(ds[:,None]-ds[None,:])
        for a in (-.5,-.45,0,.2,.5):
            T = np.eye(d)+a*(m==1)
            for eps in (1.e-5,.01,.1,.51,.99):
                r = eps/4
                Ps = []
                for j in range(d//2+1):
                    if d*np.sqrt(eps)>1 and 1+2*a*np.cos(2*np.pi*j/d)<eps:
                        continue
                    rank = 1 if j==0 or 2*j==d else 2
                    Ps.append(rank/d*np.cos(2*np.pi*j*m/d))
                P = sum(Ps)
                require(norm(P@P-P)<1.e-10)
                require(np.trace(P)>=d*(1-3*np.sqrt(eps))-1.e-9)
                require(np.linalg.eigvalsh(T-P*eps/2).min()>=-1.e-10)
                for s in (ds,ds[::2],np.unique(np.r_[0,d-1,ds[rng.random(d)<.65]])):
                    K = np.linalg.inv(sub(T,s))
                    tau = [np.trace(K@sub(B,s)) for B in Ps]
                    require(sum(tau)<=min(2*len(s)/eps,4*len(s)/np.sqrt(eps))+1.e-9)
                    signs = rng.choice([-1.,1.],len(Ps))
                    U = T+r*sum(v*B for v,B in zip(signs,Ps))
                    require(norm(U-T)<=r+1.e-10)
                    require(np.linalg.eigvalsh(U-T/2).min()>=-1.e-10)
                    for j,B in enumerate(Ps):
                        C = sub(U-r*(1+signs[j])*B,s)
                        L = np.linalg.inv(np.linalg.cholesky(C))
                        w = np.linalg.eigvalsh(2*r*L@sub(B,s)@L.T)
                        kl = np.sum(w-np.log1p(w))/2
                        require(kl<=4*(r*tau[j])**2+1.e-10)
                        trials += 1
    print("Fourier prior, positivity, compressed trace and one-sign KL:",trials,"tests")

if __name__=="__main__":
    print("NumPy",np.__version__,"SymPy",sp.__version__)
    cosine()
    signs()
    exact()
    print("PASS")
