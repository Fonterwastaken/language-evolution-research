"""Finite exact checks with fractions; not an automated proof of theorems."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import comb
from functools import lru_cache
from pathlib import Path
import csv
checks=Counter()
def ck(ok,key):
    assert ok,key
    checks[key]+=1

def project(x,mask): return x&mask

def linear_codes(n):
    spaces={frozenset([0])}
    for x in range(1,1<<n):
        spaces |= {c|frozenset(v^x for v in c) for c in list(spaces)}
    return sorted(spaces,key=lambda c:(len(c),tuple(sorted(c))))

def solve(A,b):
    A=[list(map(F,row))+[F(x)] for row,x in zip(A,b)]; n=len(b)
    for i in range(n):
        pivot=next(j for j in range(i,n) if A[j][i]); A[i],A[pivot]=A[pivot],A[i]
        d=A[i][i]; A[i]=[x/d for x in A[i]]
        for j in range(n):
            if i!=j:
                d=A[j][i]; A[j]=[x-d*y for x,y in zip(A[j],A[i])]
    return [row[-1] for row in A]

def stationary(K):
    n=len(K); A=[[K[j][i]-int(i==j) for j in range(n)] for i in range(n-1)]+[[1]*n]
    return solve(A,[0]*(n-1)+[1])

def quotient_kernel(n,C,masks,q,R,verify_full=True):
    V=range(1<<n); r=q/(1-q); rep={x:min(x^c for c in C) for x in V}; W=sorted(set(rep.values())); ix={w:i for i,w in enumerate(W)}; K=[[F(0) for _ in W] for _ in W]; D=0
    for mask,weight in masks.items():
        if not weight:continue
        Ys=sorted({x&mask for x in V}); Cs={c&mask for c in C}; Z={y:min(y^c for c in Cs) for y in Ys}; d={z:min((z^c).bit_count() for c in Cs) for z in set(Z.values())}; D=max(D,max(d.values())); lift=len(C)//len(Cs); J=2**(n-mask.bit_count()); fibers={z:[w for w in W if Z[w&mask]==z] for z in d}
        T={}
        for y in Ys:
            z=Z[y]; t=d[z]; M=sum((z^c).bit_count()==t for c in Cs)
            tau=F(1) if R>r**t else F(0) if R<r**t else F(M*lift,M*lift+J)
            calc=[(tau if w==0 else F(0))+((1-tau)/len(fibers[z]) if w in fibers[z] else F(0)) for w in W]
            T[y]=calc
            if verify_full:
                scores=[(R if x in C else 1)*r**(-(y^(x&mask)).bit_count()) for x in V]; best=max(scores); winners=[x for x,s in zip(V,scores) if s==best]; brute=[F(sum(rep[x]==w for x in winners),len(winners)) for w in W]
                ck(calc==brute,'MAP projected class and tie probabilities')
            ck(sum(calc)==1,'conditional stochasticity')
        for w in W:
            for y in Ys:
                e=(y^(w&mask)).bit_count(); p=q**(mask.bit_count()-e)*(1-q)**e
                for j,v in enumerate(T[y]):K[ix[w]][j]+=weight*p*v
    for row in K:ck(sum(row)==1 and row[0]>0,'quotient row normalization and reset')
    return K,D

def mass_formula(K):
    n=len(K); a=K[0][1:]; Q=[row[1:] for row in K[1:]]; h=solve([[F(i==j)-Q[i][j] for j in range(n-1)] for i in range(n-1)],[1]*(n-1))
    return 1/(1+sum(x*y for x,y in zip(a,h)))

# Exhaust all proper subspaces for n<=3, all masks individually plus mixed fixed-budget schedules.
for n in range(1,4):
    V=range(1<<n)
    schedules=[{s:F(1)} for s in V]
    for b in range(1,n):
        masks=[s for s in V if s.bit_count()==b];schedules.append({s:F(1,len(masks)) for s in masks})
    for C in linear_codes(n):
        if len(C)==1<<n:continue
        for masks in schedules:
            for q in (F(3,4),F(4,5)):
                r=q/(1-q); ratios=sorted({F(2),r,r*r,r**3,r+1,r*r+1,r**3+1}); prev=F(0)
                for R in ratios:
                    K,D=quotient_kernel(n,C,masks,q,R)
                    stat=stationary(K); p=mass_formula(K)
                    ck(stat[0]==p and all(x>=0 for x in stat) and sum(stat)==1,'exact stationary formula')
                    ck((p==1)==(R>r**D),'covering-radius threshold')
                    ck(p>=prev,'prior-ratio monotonicity');prev=p

# Matched schedules for a 4-bit even-parity-on-first-pair code: A includes the
# parity pair or its complement, B always splits the pair, both p_i=1/2.
n=4; C=frozenset(x for x in range(16) if (x&3).bit_count()%2==0)
A={3:F(1,2),12:F(1,2)};B={5:F(1,2),10:F(1,2)}
prev=F(0)
for eta in [F(i,10) for i in range(11)]:
    masks={s:(1-eta)*A.get(s,0)+eta*B.get(s,0) for s in A|B};K,D=quotient_kernel(4,C,masks,F(9,10),F(2));p=mass_formula(K)
    ck(p>=prev,'matched-reset monotonicity');prev=p
    K1,_=quotient_kernel(4,C,A,F(9,10),F(2),False);a=K1[0][1];Q=K1[1][1]
    ck(p==1/(1+(1-eta)*a/(1-(1-eta)*Q)),'matched-reset resolvent')

# Original rectangle family, exact quotient and RC95 closed-form agreement.
rows=[]
for k in (2,3):
    n=4*k;C=frozenset(x for x in range(1<<n) if len({((x>>j)^(x>>(j+2*k)))&1 for j in range(2*k)})==1)
    A={sum(1<<j for j in (2*i,2*i+1,2*k+2*i,2*k+2*i+1)):F(1,k) for i in range(k)}
    # Forest masks: exactly one row for each of four distinct columns, uniformly.
    Bs=[sum(1<<(j+2*k*r) for j,r in zip(cols,rs)) for cols in combinations(range(2*k),4) for rs in product((0,1),repeat=4)]
    # A and B have same marginals; actual B induces quotient reset, so no need to evaluate all masks individually.
    for i in range(n):ck(sum(w for s,w in A.items() if s>>i&1)==F(sum(bool(s>>i&1) for s in Bs),len(Bs)),'rectangle matched mask marginals')
    for q in (F(3,4),F(9,10)):
        r=q/(1-q);z=(1-(2*q-1)**4)/2
        for R in (F(2),r,r+1):
            tau=F(0) if R<r else F(1,1+2**(2*k-4)) if R==r else F(1)
            a=(1-tau)*z;b=1-(1-tau)*(z+(1-2*z)*F(k+1,2*k));p0=b/(a+b)
            # k=2,3 quotient dimension 3,5, cheap but brute full map not necessary here.
            K,_=quotient_kernel(n,C,A,q,R,False);ck(mass_formula(K)==p0,'RC95 generalized formula recovered')
            for eta in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
                mixed=[[(1-eta)*v+(eta if j==0 else 0) for j,v in enumerate(row)] for row in K]
                p=mass_formula(mixed);ref=(b+eta*(1-b))/(b+eta*(1-b)+(1-eta)*a)
                ck(p==ref,'rectangle reset closed form');rows.append([k,str(q),str(R),str(eta),str(p),float(p)])
with open(Path(__file__).with_name('map_interpolation.csv'),'w') as f:
    w=csv.writer(f);w.writerow(['k','q','R','eta','exact_regular_mass','regular_mass']);w.writerows(rows)

# Multiclass identification: formula vs brute product binomial scores, then RC95 pairwise formula.
def binpmf(L,k,p):return F(comb(L,k))*p**k*(1-p)**(L-k)
def success(B,L,A):
    out=F(0)
    for k in range(L+1):
        u=sum(binpmf(L,j,F(1,2)) for j in range(k));v=binpmf(L,k,F(1,2));out+=binpmf(L,k,A)*((u+v)**B-u**B)/(B*v)
    return out
for B in range(1,5):
    for L in range(0,6):
        for A in (F(3,4),F(2,3),F(1)):
            brute=F(0)
            for scores in product(range(L+1),repeat=B):
                if scores[0]!=max(scores):continue
                p=binpmf(L,scores[0],A)
                for s in scores[1:]:p*=binpmf(L,s,F(1,2))
                brute+=p/scores.count(scores[0])
            ck(success(B,L,A)==brute,'multiway Bayes success')
            if B==2:
                error=sum(F(comb(L,j),2**L)*sum(comb(j,l)*min(A**l*(1-A)**(j-l),(1-A)**l*A**(j-l)) for l in range(j+1))/2 for j in range(L+1))
                ck(success(B,L,A)==1-error,'RC95 pairwise formula recovered')
with open(Path(__file__).with_name('identification_design.csv'),'w') as f:
    w=csv.writer(f);w.writerow(['blocks','known_meaning_accuracy','trials_for_90pct_block_success'])
    for B in (2,4,8,16,32):
        for A in (F(2,3),F(3,4),F(9,10)):
            L=0
            while success(B,L,A)<F(9,10):L+=1
            w.writerow([B,str(A),L])
print(dict(checks));print('TOTAL',sum(checks.values()))
