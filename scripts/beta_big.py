import numpy as np, sys
from math import lgamma, exp
out=open(sys.argv[1],'w',encoding='utf-8')
def run(beta,N):
    k=np.arange(N+1)
    la=np.array([lgamma(beta+2+i)-lgamma(beta+2)-lgamma(i+2) for i in k])
    a=np.exp(la)
    E=np.zeros(N+1)
    for n in range(1,N+1):
        w=a[:n]*a[n-1::-1]          # w[kk]=a_k a_{n-1-k}, kk = left size
        Z=w.sum(); p=w/Z
        # right size m=n-1-k ; right empty when k=n-1
        E[n]=p[n-1]*(E[n-1]+1)+np.dot(p[:n-1],E[n-1:0:-1])
    return a,E
for beta in [-1.9,-1.75,-1.5,-1.25]:
    N=6000 if beta<-1.6 else 3000
    a,E=run(beta,N)
    row=' '.join(f'n={n}:{E[n]:.4f}' for n in [100,500,1000,2000,3000,6000] if n<=N)
    out.write(f'beta={beta}: {row}\n')
    # heuristic limit (my derivation): E_inf = (1+sum_{m>=1} a_m E_m)/(A-1), A=1/(-1-beta)
    A=1/(-1-beta); M=N
    s=np.dot(a[1:M+1],E[1:M+1]); tail=A-a[:M+1].sum()
    # solve E_inf = (1+s+tail*E_inf)/(A-1)
    Einf=(1+s)/(A-1-tail)
    out.write(f'   A=1/(-1-β)={A:.4f}, 部分和 Σa_k(k<=N)={a[:M+1].sum():.4f}, 推測の極限 E_inf≈{Einf:.4f}\n')
