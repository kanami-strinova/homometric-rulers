"""Finite independent algebra checks for the post-v6 notes. Python 3.10+, NumPy."""
from itertools import product
from math import ceil, pi, sqrt
import numpy as np

def check(v):
    if not v:
        raise ArithmeticError("inequality or identity failed")

def carry():
    labels = [1, 2, 5, 15, 17]
    high = {}
    for i,x in enumerate(labels):
        for y in labels:
            for j0 in range(60):
                high.setdefault((x-y-21*j0)%1260, []).append((i,x,y,j0))
    check(len(high)==1260 and high[48]==[(1,2,17,57)])
    count = comps = overflow = 0
    for M in [10,20,30]:
        D=6*M+6
        p=100*D
        F=range(0,5*D,D)
        G=(0,3)
        matches=[]
        for red in range(4,M+1,2):
            for f,g in product(F,G):
                blue=red+f-g
                if 0<=blue<=4*D+M and blue%5==0:
                    matches.append((red,blue,f,g))
        check(len(matches)==M-2)
        check(set(range(3,M-1))<={red-g for red,_,_,g in matches})
        for q in [1,2,3,7,19]:
            K=q*M**4
            N=p*K
            lam=60*N
            T=1260*lam
            v=29031431*N+3
            for k,rho,t in product(range(60),[0,20,21,48,1259],
                                    sorted(j for j in {0,1,K-q,K-q+1,K-1} if 0<=j<K)):
                count+=1
                a0=p*t
                target=a0+N*k
                groups=[[],[]]
                for alpha in range(q):
                    u=(a0+p*alpha)//N
                    e=-((k+u)//60)
                    i,j=divmod(k+u+60*e,12)
                    check(0<=i<5 and 0<=j<12)
                    ix,x,y,j0=high[(rho-e)%1260][0]
                    A1=lam*y
                    B1=lam*7581*j0
                    B2=lam*(x+7560*(60+ix))
                    diff=B2-A1-B1+target+lam*e
                    check((diff-target-lam*rho)%T==0)
                    overflow+=int(e==-1)
                    for red,blue,f,g in matches:
                        b=p*alpha+red
                        s=(a0+p*alpha)%N+blue
                        l=A1+b
                        h=s+12*N*i
                        vl=B1+f
                        vh=B2+N*j+g
                        check((h+vh)-(l+vl)==diff)
                        check((h+v-vl)-(l+v-vh)==diff)
                        check(l+v-vh==A1+v-B2-N*j+p*alpha+(red-g))
                        comps+=1
                    groups[u].append((diff,A1+v-B2-N*j+p*alpha+M//2))
                best=max(groups,key=len)
                check(2*len(best)>=q and len(set(t[0] for t in best))==1)
                check(all(z2-z1>=p for (_,z1),(_,z2) in zip(best,best[1:])))
    print("integer lag cases, matched endpoint pairs, nonzero carries:", count,comps,overflow)

def sharp():
    # The last column compares the integral, not the unknown minimax value.
    print("ell, d, d*(1-B), rigorous upper bound on d*(1-normalized risk)")
    target=8*sqrt(2)/(15*pi)
    for ell in [3,6,15,50,150,500]:
        d=ell**2+1
        r=d**-2
        check(2/(d+1)**2>=4*r/3)
        s=set(range(ell))|set(range(ell,ell**2+1,ell))
        check(len(s)==2*ell)
        check({j-i for i in s for j in s if i<=j}==set(range(d)))
        t=(np.arange(100000)+.5)*pi/sqrt(2)/100000
        g=2*(d*np.sin(t/(2*d)))**2
        val=np.mean(1-np.minimum(1,(1+g)/2)**2)/sqrt(2)
        print(ell,d,'%.10f'%val,'%.9g'%(4*sqrt(2)*r*len(s)**2))
    check(abs(val-target)<1e-8)
    print("theoretical limit %.10f"%target)

def displacement():
    rng=np.random.default_rng(43)
    tested=0
    for d in (6,9,19,36,79):
        z=np.arange(d)
        lag=abs(z[:,None]-z)
        for a,r in product([-.5,-.35,.49,.5],[.07,.3,.6,1.]):
            H=(1+r)*np.eye(d)+a*(lag==1)
            lam,U=np.linalg.eigh(H)
            cut=np.searchsorted(lam,2*r,side="right")
            if cut==0 or cut==d:
                continue
            base=lam[cut-1]
            shifts=lam[cut:]-base
            groups=np.maximum(0,np.ceil(np.log2(2*r/shifts)).astype(int))
            for _ in range(4):
                Z=rng.normal(size=d)[lag]
                A=r*(np.eye(d)+Z/np.linalg.norm(Z,2))*.5
                check(np.linalg.matrix_rank(A@H-H@A,tol=1e-10)<=4)
                Z=U.T@A@U
                G=np.diag(np.minimum(lam,2*r))
                check(np.linalg.norm(Z-G/2)**2<=np.trace(G@G)/4+2*np.linalg.norm(Z[:cut,cut:])**2+1e-10)
                for val in set(groups):
                    B=Z[:cut,cut:][:,groups==val]
                    D=shifts[groups==val]
                    C=lam[:cut]-base
                    if val==0:
                        Dhat=B*C[:,None]/D[None,:]
                    else:
                        s=2*r*2.**(-val)
                        Dhat=B*(D[None,:]-2*s)/(C[:,None]-2*s)
                    check(np.linalg.matrix_rank(B-Dhat,tol=1e-9)<=4)
                    check(np.linalg.norm(Dhat)<=np.linalg.norm(B)/2+1e-10)
                    check(np.linalg.norm(B)<=6*np.linalg.norm(B,2)+1e-10)
                    tested+=1
    print("spectral displacement block checks:",tested)

def inverse_average():
    # Enumerate all mixtures on small matrix-valued examples for (5).
    rng=np.random.default_rng(314159)
    trials=0
    for k,m in product([2,4,8],[2,4,6,8]):
        A=rng.normal(size=(k,k))
        G=np.eye(k)+A.T@A
        T=np.linalg.inv(G)
        Ws=[]
        for i in range(m):
            A=rng.normal(size=(k,k))
            W=A.T@A
            Ws.append(W*(.48/np.trace(T@W)))
        C=G+sum(Ws)
        for j in range(m):
            V=Ws[j]
            D=C-V
            mixtures=np.zeros_like(D)
            for signs in product([-1,1],repeat=m-1):
                P=D+sum(t*w for t,w in zip(signs,Ws[:j]+Ws[j+1:]))
                pinv=np.linalg.inv(P)
                dt=P-D
                di=np.linalg.inv(D)
                check(np.linalg.norm(pinv-(di-di@dt@di+di@dt@pinv@dt@di))<1.e-10)
                check(np.trace(pinv@V)<=.48+1e-10)
                mixtures+=pinv/2**(m-1)
                trials+=1
            check(np.linalg.eigvalsh(4*np.linalg.inv(C)-mixtures).min()>=-1e-10)
    print("conditional inverse comparisons:",trials)

if __name__=="__main__":
    print("NumPy",np.__version__)
    carry()
    displacement()
    inverse_average()
    sharp()
    print("PASS")
