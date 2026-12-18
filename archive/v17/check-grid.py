"""Finite algebra tests only. Python 3 + NumPy. Row/column indices start at 0."""
import numpy as np
from math import pi, ceil
rng=np.random.default_rng(161218)
def adjoint(A): return A.T.conj()
def label(x): return np.arange(x)[None,:]-np.arange(x)[:,None]
def fro(A): return np.sum(abs(A)**2)
def upper(U,K,tail):
    d=K*U+tail
    b=(3*U+3)//4
    x=rng.normal(size=d)
    T=x[abs(label(d))]
    for angle in rng.random(2)*2*pi:
        W=np.zeros((d,K),complex)
        for k in range(K):
            W[k*U:k*U+b,k]=np.exp(1j*angle*np.arange(b))/np.sqrt(b)
        s=np.arange(-b+1,b)
        v=x[abs(np.arange(K)[:,None]*U+s)]@((1-abs(s)/b)*np.exp(1j*angle*s))
        V=adjoint(W)@T@W
        assert np.max(abs(v-V[0]))<1e-11
        assert np.max(abs(V-np.where(label(K)>=0,v[abs(label(K))],v[abs(label(K))].conj())))<1e-11
    s=np.arange(-b+1,b)
    v=x[abs(np.arange(K)[:,None]*U+s)]*(1-abs(s)/b)
    poly=v@np.exp(2j*pi*np.outer(s,np.arange(2*U))/(2*U))
    inv=np.fft.fft(poly)/(2*U)
    h=np.arange((K-1)*U+U//2+1)
    k=np.minimum((h+U//2)//U,K-1)
    delta=h-U*k
    assert np.max(abs(inv[k,delta]/(1-abs(delta)/b)-x[h]))<1e-10
def lower(U,K,tail,imag):
    d=K*U+tail
    b=U//4-1
    w=np.array([d]+[2*(d-k*U) for k in range(1,K)])
    cols=np.arange(int(imag),K)
    lags=np.arange(d)
    sig=label(d+1)
    # Deliberately stress deletion more than required for the asymptotic theorem.
    J=np.array([rng.integers(-1,2)+k*U for k in range(K)] + [d-1])
    J=np.unique(abs(J))
    keep=np.min(abs(np.arange(d+1)[:,None]-J),axis=1)>1
    frames=[]
    diff=np.eye(d,d+1)-np.eye(d,d+1,k=1)
    for l in range(ceil(b/8),b//4+1):
        phi=2*pi*l/b
        a=np.zeros((d+1,d+b),complex)
        for t in range(b):
            a[np.arange(d+1),np.arange(d+1)+t]=np.exp(1j*phi*t)/b
        trial=rng.normal(size=len(cols))
        c=np.zeros(d+b,complex)
        c[cols*U]=trial/np.sqrt(w[cols])*(1j if imag else 1.)
        offsets=label(d+b)
        T=np.where(offsets>=0,c[abs(offsets)],np.conj(c[abs(offsets)]))
        F=(a@T@adjoint(a)).real
        G=diff@(F*keep[abs(sig)])@diff.T
        s=np.arange(d+1)[:,None]-cols*U
        z=np.maximum(0,1-abs(s)/b)/b*np.exp(1j*s*phi)
        z=(z*(1j if imag else 1)).real/np.sqrt(w[cols])
        assert np.max(abs(F[0]-z@trial))<1e-11
        z*=keep[:,None]
        M=2*z[:-1]-z[1:]-z[np.abs(lags-1)]
        assert np.max(abs(G[0]-M@trial))<1e-11
        assert np.max(abs(M[J]))<1e-11
        M*=np.sqrt(np.r_[d,2*(d-lags[1:])])[:,None]
        frames.append(M)
    whole=np.hstack(frames)
    # Normalizing by the squared lengths of individual rows is exact here
    # because the columns with different k have disjoint supports.
    gram=whole.T@whole
    lo=U*min(np.linalg.eigvalsh(M.T@M)[0] for M in frames)
    hi=U*np.linalg.eigvalsh(gram)[-1]
    er=rng.normal(size=d)
    score=sum(np.linalg.norm(np.linalg.solve(M.T@M,M.T@er))**2 for M in frames)
    assert score <= U*hi/lo**2*fro(er)*(1+1.e-11)
    return lo,hi
out=[]
num=0
for U in [64,67,68,79,96,129]:
    for K in [1,2,3,4]:
        for tail in [0,U-1]:
            upper(U,K,tail)
            num+=1
            for imag in range(min(K,2)):
                out.append(lower(U,K,tail,imag))
print("Block compression and recovery settings:",num)
print("Erased-window settings:",len(out))
print("Minimum individual / maximum joint scaled Gram eigenvalues:",np.min(out,0)[0],np.max(out,0)[1])
assert np.min(out,0)[0]>0
print("All grid checks passed.")
