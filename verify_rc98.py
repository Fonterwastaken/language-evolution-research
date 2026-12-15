"""Independent exact regression checks of statements encoded in RC98.
These are finite rational tests, not Lean proof verification.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from random import Random
from collections import Counter
rng=Random(98)
counts=Counter()
def ck(name, result):
    if not result: raise AssertionError(name)
    counts[name]+=1

def prob(n):
    a=[F(rng.randrange(1,10)) for _ in range(n)]; s=sum(a)
    return [x/s for x in a]

def matvec(p,K):
    return [sum(x*row[j] for x,row in zip(p,K)) for j in range(len(K[0]))]

def stationary(K):
    # exact row-stationary solve with normalization; all models tested have unique stationary law
    n=len(K); A=[[K[j][i]-(i==j) for j in range(n)]+[F(0)] for i in range(n-1)]+[[F(1)]*n+[F(1)]]
    for i in range(n):
        pivot=next(j for j in range(i,n) if A[j][i]); A[i],A[pivot]=A[pivot],A[i]
        v=A[i][i]; A[i]=[x/v for x in A[i]]
        for j in range(n):
            if j!=i:
                c=A[j][i]; A[j]=[x-c*y for x,y in zip(A[j],A[i])]
    return [r[-1] for r in A]

# P1: risk for independent trials from actual four-outcome distributions.
for A in (F(1,2),F(2,3),F(3,4),F(9,10),F(1)):
  for n in range(1,6):
    prev=None
    for d in (F(0),F(1,10),F(1,4),F(1,2),F(3,4),F(9,10),F(1)):
      p=[(1-d)*A,(1-d)*(1-A),d*A,d*(1-A)];q=p[:2]+p[2:][::-1]
      ck('cue normalization',sum(p)==sum(q)==1)
      @lru_cache(None)
      def e(k):
        return sum(min(A**sum(seq)*(1-A)**(k-sum(seq)),(1-A)**sum(seq)*A**(k-sum(seq))) for seq in product((0,1),repeat=k))/2
      @lru_cache(None)
      def mix(m,k):
        return e(k) if not m else (1-d)*mix(m-1,k)+d*mix(m-1,k+1)
      actual=F(0)
      for seq in product(range(4),repeat=n):
        x=y=F(1)
        for j in seq:x*=p[j];y*=q[j]
        actual+=min(x,y)/2
      ck('recursive risk matches joint likelihood',mix(n,0)==actual)
      ck('agreement lower bound',actual>=(1-d)**n/2)
      if prev is not None:
        ck('distance monotonicity',actual<=prev)
        if A>F(1,2):ck('strict distance monotonicity',actual<prev)
      prev=actual
      if n==1:ck('single-trial risk',actual==(1-d)/2+d*(1-A))

# P2: finite full-support observation channels, MAP output support, exact stationary law.
for _ in range(180):
    n=rng.randrange(2,6); m=rng.randrange(2,6); C=set(rng.sample(range(n),rng.randrange(1,n)))
    L=[prob(m) for i in range(n)];prior=prob(n)
    E=[sum(prior[i]*L[i][y] for i in range(n)) for y in range(m)]
    T=[[prior[i]*L[i][y]/E[y] for i in range(n)] for y in range(m)]
    K=[[sum(L[i][y]*T[y][j] for y in range(m)) for j in range(n)] for i in range(n)]
    ck('posterior prior stationary',matvec(prior,K)==prior)
    ratios=[max(L[i][y] for i in range(n) if i not in C)/max(L[i][y] for i in C) for y in range(m)]
    lam=max(ratios)
    for R in (lam/2,lam,lam*2,F(2)):
      T=[]
      for y in range(m):
        vals=[L[i][y]*(R if i in C else 1) for i in range(n)];top=max(vals);k=vals.count(top)
        T.append([F(1,k) if v==top else F(0) for v in vals])
      K=[[sum(L[i][y]*T[y][j] for y in range(m)) for j in range(n)] for i in range(n)]
      p=stationary(K); ck('MAP stationarity',matvec(p,K)==p and sum(p)==1 and min(p)>=0)
      ck('MAP threshold including ties',all(p[i]==0 for i in range(n) if i not in C)==(R>lam))
      for j in range(n):
        ck('stationary column support',(p[j]>0)==any(row[j]>0 for row in T))
    a=F(rng.randrange(2,8)); Lr=F(rng.randrange(2,8)); s=F(rng.randrange(2,8));e=1/(Lr+1)
    u=(1-e)*a*s/(a*s+1)+e*a/(a+s);v=e*a*s/(a*s+1)+(1-e)*a/(a+s)
    pi=v/(1-u+v);t=a/(a+1)
    ck('orbit stationary sign',(pi>t)==(s<Lr) and (pi<t)==(s>Lr))

# P3: finite weighted price laws, clipping integration, harmonic fee and attainment.
for _ in range(500):
    n=rng.randrange(2,9);w=prob(n);x=F(rng.randrange(1,30),32);y=F(rng.randrange(1,30),32)
    r=[x*F(rng.randrange(11),10) for _ in range(n)];s=[y*F(rng.randrange(11),10) for _ in range(n)]
    D0=sum(a*b for a,b in zip(w,r));D2=sum(a*b for a,b in zip(w,s));D=min(D0,D2)
    g=2*x*y/(x+y);c=g/2
    c0=sum(a*min(b,c) for a,b in zip(w,r));c2=sum(a*min(b,c) for a,b in zip(w,s))
    ck('integrated clipping',c0>=D0*c/x and c2>=D2*c/y)
    ck('harmonic fee upper',c0+c2>=D)
    ck('harmonic geometry',g<=(x+y)/2)
    k=1/(1/x+1/y+1/F(rng.randrange(1,30),32))
    ck('midpoint crossing',k/x*min(x,c)+k/y*min(y,c)==k)
    B=F(rng.randrange(2,10));G=B/2;H=F(rng.randrange(1,8));M=H+1;delta=(B-G)*H/2;R=B*H+1;loss=R-G*H
    ck('boundary fee inequality',G<=B-delta/M and H>=delta/(B-G))

# Bridge: full finite joint posterior and recurrence.
for _ in range(300):
    n=rng.randrange(2,10);m=rng.randrange(2,10);w=prob(m);P=[prob(n) for _ in range(m)]
    S=sum(wy*max(py) for wy,py in zip(w,P));alpha=sum(wy*sum(p*p for p in py) for wy,py in zip(w,P))
    ck('posterior collision bridge',S*S<=alpha<=S)
    b=rng.randrange(2,12);a=F(rng.randrange(0,20),20);p=F(1)
    for t in range(12):
      ck('recovery recurrence',p==F(1,b)+(1-F(1,b))*((b*a-1)/(b-1))**t)
      p=a*p+(1-a)/(b-1)*(1-p)
print('RC98 exact rational checks (not Lean):')
for k,v in sorted(counts.items()):print(f'{k}: {v}')
print('TOTAL',sum(counts.values()))
