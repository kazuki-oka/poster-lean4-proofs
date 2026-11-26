from fractions import Fraction as F
from math import lgamma, exp, comb
import itertools, sys
out=open(sys.argv[1],'w',encoding='utf-8')
def P(*a): out.write(' '.join(str(x) for x in a)+'\n')

def a_seq(beta, K):
    a=[F(1)]  # a_0 = 1/1!
    for k in range(1,K+1):  # a_k = a_{k-1} * (beta+2+k-1)/(k+1)
        a.append(a[-1]*(beta+1+k)/(k+1))
    return a
def q(a,N,k):
    Z=sum(a[j]*a[N-1-j] for j in range(N)); return a[k]*a[N-1-k]/Z

# --- trees: None or (l,r)
def trees(n):
    if n==0: yield None; return
    for k in range(n):
        for l in trees(k):
            for r in trees(n-1-k): yield (l,r)
def size(t): return 0 if t is None else 1+size(t[0])+size(t[1])
def ip(t,off=0):
    if t is None: return []
    l,r=t; k=size(l); return [off+k+1]+ip(l,off)+ip(r,off+k+1)
def h_rlmax(s):
    m=0;c=0
    for x in reversed(s):
        if x>m: m=x;c+=1
    return c
def h_path(t):  # poster: go right if exists else left; count left moves +1
    c=1
    while True:
        l,r=t
        if r is not None: t=r
        elif l is not None: t=l; c+=1
        else: return c
def weight(a,t):
    if t is None: return F(1)
    l,r=t; N=1+size(l)+size(r); return q(a,N,size(l))*weight(a,l)*weight(a,r)

# 1. poster's path description of h == right-to-left maxima, n<=10
ok=True; cnt=0
for n in range(1,11):
    for t in trees(n):
        cnt+=1
        if h_rlmax(ip(t))!=h_path(t): ok=False
P('[1] h(右から左の最大値の個数) == ポスターの道の説明, n<=10, 木', cnt, '本:', ok)

# 2. Aldous (4) vs a_k: q from a_k equals Aldous q_n(i) with n=N+1, i=k+1 (float, irrational-ish beta)
def aldous_q(beta,n,i):
    w=[exp(lgamma(beta+j+1)+lgamma(beta+n-j+1)-lgamma(j+1)-lgamma(n-j+1)) for j in range(1,n)]
    return w[i-1]/sum(w)
def ak_float(beta,K):
    return [exp(lgamma(beta+k+2)-lgamma(k+2)-lgamma(beta+2)) for k in range(K+1)]
mx=0
for beta in [-1.9,-1.5,-1.2,-0.7,0,0.37,1,2.5,10]:
    a=ak_float(beta,40)
    for N in range(1,31):
        Z=sum(a[j]*a[N-1-j] for j in range(N))
        for k in range(N):
            mx=max(mx,abs(a[k]*a[N-1-k]/Z-aldous_q(beta,N+1,k+1)))
P('[2] 節点数の分裂則 q(N,k) と Aldous 式(4) q_{N+1}(k+1) の最大差 (N<=30, 9つのβ):', mx)

# 3. recurrence E_N[h] vs brute force over trees, and special values
def Eh(a,Nmax):
    E=[F(0)]
    for N in range(1,Nmax+1):
        E.append(q(a,N,N-1)*(E[N-1]+1)+sum(q(a,N,k)*E[N-1-k] for k in range(N-1)))
    return E
bad=0
for beta in [F(-3,2),F(0),F(1),F(-1),F(-7,4),F(3)]:
    a=a_seq(beta,20); E=Eh(a,8)
    for n in range(1,9):
        tot=sum(weight(a,t) for t in trees(n)); eh=sum(weight(a,t)*h_rlmax(ip(t)) for t in trees(n))
        if tot!=1 or eh!=E[n]: bad+=1
P('[3] 漸化式の E[h] と全木の重み付き和の不一致 (n<=8, 6つのβ):', bad)
a0=a_seq(F(0),40); E0=Eh(a0,30)
from math import factorial
P('    β=0: E_n[h]=Σ1/m! (n<=30):', all(E0[n]==sum(F(1,factorial(m)) for m in range(1,n+1)) for n in range(1,31)))
def cat(n): return comb(2*n,n)//(n+1)
au=a_seq(F(-3,2),40); Eu=Eh(au,30)
P('    β=-3/2: C_n E_n[h]=C_{n+1}-C_n (n<=30):', all(cat(n)*Eu[n]==cat(n+1)-cat(n) for n in range(1,31)))
P('    n=3: E[A_M] β=-3/2 ->', 8-Eu[3], ', β=0 ->', 8-E0[3])

# 4. E[h] and E[A_M]=3n-1-E[h] across beta (float)
P('[4] βごとの E_n[h]（小数）')
betas=[F(-19,10),F(-7,4),F(-3,2),F(-5,4),F(-1),F(-1,2),F(0),F(1),F(3),F(10)]
P('    n  ' + '  '.join(f'{float(b):>6}' for b in betas))
tabs={b:Eh(a_seq(b,210),200) for b in betas}
for n in [3,10,30,100,200]:
    P(f'    {n:<3}' + '  '.join(f'{float(tabs[b][n]):6.3f}' for b in betas))
