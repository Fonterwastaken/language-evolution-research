"""Independent exact adversarial tests. All fixtures synthetic; no human inference."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import comb
import json, random
rng=random.Random(106)
checks=Counter()
def ck(b,key):
    assert b,key
    checks[key]+=1

def metrics(rows,p):
    J=[(p*a,(1-p)*b) for a,b in rows]
    return sum(max(a,b) for a,b in J),sum((a*a+b*b)/(a+b) for a,b in J if a+b)
def channel(parts,mask1,mask2,e):
    rows=[]
    for cells in parts:
        for cell in cells:
            a=sum((mask1>>x)&1 for x in cell);b=sum((mask2>>x)&1 for x in cell);l=len(cell)
            u=F(l)*e+(1-2*e)*a;v=F(l)*e+(1-2*e)*b
            rows.extend([(u/12,v/12),((l-u)/12,(l-v)/12)])
    return rows
A=[[(0,),(1,),(2,3)],[(0,1),(2,3)],[(0,),(1,2),(3,)]]
B=[[(0,),(1,2),(3,)],[(0,1),(2,3)],[(0,1),(2,),(3,)]]
# Direct finite Bayes calculations with general meaning prior and symmetric label noise.
for i in range(1,40):
    p=F(i,40)
    for j in range(21):
        e=F(j,40);z=e+(1-2*e)*p
        a=metrics(channel(A,6,10,e),p);b=metrics(channel(B,6,10,e),p)
        ck(b[0]-a[0]==max(F(0),min(p,1-p)-e)/6,'noisy_witness_MAP')
        ck(b[1]-a[1]==p*p*(1-p)**2*(1-2*e)**2/(3*z*(1-z)),'noisy_witness_return')
        ck(b[1]>a[1] if e<F(1,2) else b==a,'noisy_witness_strict')
# General noisy full-scene bound, tested by enumerating the actual joint likelihood pairs.
def err(rows,n,p):
    vals=Counter({(F(1),F(1)):1})
    for _ in range(n):
        nxt=Counter()
        for (u,v),w in vals.items():
            for a,b in rows:
                nxt[u*a,v*b]+=w
        vals=nxt
    return sum(w*min(p*a,(1-p)*b) for (a,b),w in vals.items())
def bsc_error(k,e,p):
    return sum(comb(k,j)*min(p*(1-e)**j*e**(k-j),(1-p)*e**j*(1-e)**(k-j)) for j in range(k+1))
for _ in range(50):
    w=[rng.randint(1,8) for _ in range(4)];mu=[F(x,sum(w)) for x in w];a=[rng.randrange(2) for _ in w];b=[rng.randrange(2) for _ in w];p=F(rng.randint(1,9),10);e=F(rng.randint(0,5),10)
    Q=[]
    for x in w:
        h=[rng.randint(0,5) for _ in range(3)];h[0]+=1;Q.append([F(y,sum(h)) for y in h])
    full=[(mu[i]*(1-e if a[i]==l else e),mu[i]*(1-e if b[i]==l else e)) for i in range(4) for l in (0,1)]
    coarse=[tuple(sum(full[2*i+l][t]*Q[i][y] for i in range(4)) for t in (0,1)) for y in range(3) for l in (0,1)]
    hidden=[tuple(sum(full[2*i+l][t] for i in range(4)) for t in (0,1)) for l in (0,1)]
    D=sum(mu[i] for i in range(4) if a[i]!=b[i])
    for n in range(5):
        lo=sum(comb(n,k)*D**k*(1-D)**(n-k)*bsc_error(k,e,p) for k in range(n+1))
        ck(err(full,n,p)==lo,'noisy_full_exact')
        ck(lo<=err(coarse,n,p)<=err(hidden,n,p),'noisy_garbling_bounds')
# General channel posterior kernel, direct enumeration.
def kernel(prior,Q):
    n=len(prior);m=len(Q[0]);w=[sum(prior[i]*Q[i][y] for i in range(n)) for y in range(m)]
    return [[sum(Q[i][y]*prior[j]*Q[j][y]/w[y] for y in range(m) if w[y]) for j in range(n)] for i in range(n)]
def act(K,f):return [sum(a*b for a,b in zip(row,f)) for row in K]
def tv(p,q):return sum(abs(x-y) for x,y in zip(p,q))/2
# Fair product features with arbitrary mask-dependent correlated noise (not product noise).
for _ in range(60):
    n=rng.randint(2,4);xs=list(product((-1,1),repeat=n));masks=[tuple(i for i in range(n) if mask>>i&1) for mask in range(1<<n)];weight=[rng.randint(1,7) for m in masks];schedule=[F(w,sum(weight)) for w in weight];noise=[];out=[]
    for m in masks:
        es=list(product((-1,1),repeat=len(m)));ww=[rng.randint(0,7) for _ in es];ww[0]+=1;noise.append(dict(zip(es,[F(w,sum(ww)) for w in ww])));out.extend((m,y) for y in es)
    q=[[schedule[masks.index(m)]*noise[masks.index(m)][tuple(x[i]*v for i,v in zip(m,y))] for m,y in out] for x in xs]
    K=kernel([F(1,len(xs))]*len(xs),q)
    for S in masks:
        def char(x,S):
            v=1
            for i in S:v*=x[i]
            return v
        f=[char(x,S) for x in xs]
        lam=F(0)
        for m,w,law in zip(masks,schedule,noise):
            if set(S)<=set(m):lam+=w*sum(prob*char(e,[m.index(i) for i in S]) for e,prob in law.items())**2
        ck(act(K,f)==[lam*v for v in f],'correlated_noise_eigenvector')
# Independent biased features, independent arbitrary observation channels conditional on mask.
for _ in range(50):
    n=rng.randint(2,3);xs=list(product((0,1),repeat=n));ps=[F(rng.randint(1,9),10) for _ in range(n)];prior=[]
    for x in xs:
        a=F(1)
        for xi,p in zip(x,ps):a*=p if xi else 1-p
        prior.append(a)
    masks=[tuple(i for i in range(n) if mask>>i&1) for mask in range(1<<n)];ww=[rng.randint(1,5) for _ in masks];weights=[F(w,sum(ww)) for w in ww];channels=[];Q=[[] for x in xs];rhos=[]
    for m,w in zip(masks,weights):
        C={i:[F(rng.randrange(11),10),F(rng.randrange(11),10)] for i in m};rr={}
        for i in m:
            p=ps[i];a,b=C[i];z=(1-p)*a+p*b
            rr[i]=p*(1-p)*(b-a)**2/(z*(1-z)) if z not in (0,1) else F(0)
        rhos.append(rr)
        for y in product((0,1),repeat=len(m)):
            for j,x in enumerate(xs):
                z=w
                for i,yi in zip(m,y):z*=C[i][x[i]] if yi else 1-C[i][x[i]]
                Q[j].append(z)
    K=kernel(prior,Q)
    for S in masks:
        f=[]
        for x in xs:
            a=F(1)
            for i in S:a*=x[i]-ps[i]
            f.append(a)
        lam=F(0)
        for m,w,r in zip(masks,weights,rhos):
            if set(S)<=set(m):
                a=w
                for i in S:a*=r[i]
                lam+=a
        ck(act(K,f)==[lam*v for v in f],'biased_product_eigenvector')
# Same fixed mask and exact same marginal error rates, different correlation of errors.
xs=list(product((-1,1),repeat=2));noise_results={}
for q in [F(1,2),F(3,5),F(3,4),F(9,10),F(1)]:
    rho=2*q-1; lower=max(0,2*rho-1)
    vals=[]
    for t in [lower,1]:
        probs=[(1-2*rho+t)/4,(1-t)/4,(1-t)/4,(1+2*rho+t)/4]
        law=dict(zip(xs,probs));Q=[[law[tuple(a*b for a,b in zip(x,y))] for y in xs] for x in xs];K=kernel([F(1,4)]*4,Q);f=[x[0]*x[1] for x in xs]
        ck(act(K,f)==[t*t*z for z in f],'correlated_noise_endpoints');ck(sum(probs)==1 and min(probs)>=0,'correlated_noise_feasible');vals.append(t*t)
    noise_results[str(q)]=list(map(str,vals))
# Exogenous vs informative fixed-budget mask, even the same full mask law.
# Output (mask, observed bit); in endogenous case mask itself reveals first feature.
ind=[[F(1,2) if x[m]==y else F(0) for m in (0,1) for y in (-1,1)] for x in xs]
endo=[[F(1) if m==(0 if x[0]==1 else 1) and x[m]==y else F(0) for m in (0,1) for y in (-1,1)] for x in xs]
f=[x[0] for x in xs];Ki=kernel([F(1,4)]*4,ind);Ke=kernel([F(1,4)]*4,endo)
ck(act(Ki,f)==[v/2 for v in map(F,f)],'exogenous_mask');ck(act(Ke,f)==f,'endogenous_mask');ck(all(sum(row[m*2]+row[m*2+1] for row in Q)==2 for Q in (ind,endo) for m in (0,1)),'same_mask_marginals')
# Prior-weighted posterior-pair stability: TV(J_P,J_Q) <= 3 TV(P,Q)
for _ in range(200):
    n=3;m=4;P=[rng.randint(1,20) for _ in range(n*m)];Q=[rng.randint(1,20) for _ in range(n*m)];P=[F(x,sum(P)) for x in P];Q=[F(x,sum(Q)) for x in Q]
    def augmented(A):
        return [A[i*m+y]*A[j*m+y]/sum(A[k*m+y] for k in range(n)) for i in range(n) for j in range(n) for y in range(m)]
    ck(tv(augmented(P),augmented(Q))<=3*tv(P,Q),'posterior_joint_stability')
# Exact architecture gap from all previously independently enumerated policies.
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'rc105'))
from audit import invs,policies,gross,S
front={key:set() for key in ('injective','noninjective','cuts','noncuts')}
for inv in invs:
    inj=len({tuple((b>>x)&1 for b in inv) for x in S})==4
    cut=len(inv)==2 and set(inv)<={8,12,14}
    for trip in product(policies(inv),repeat=3):
        row=(sum(gross(part,t) for (part,_),t in zip(trip,(1,3,5))),sum(r[1] for r in trip))
        front['injective' if inj else 'noninjective'].add(row);front['cuts' if cut else 'noncuts'].add(row)
front={k:sorted((r,p) for r,p in v if not any(s<=r and t<=p and (s,t)!=(r,p) for s,t in v)) for k,v in front.items()}
ck(front['injective']==front['noncuts']==[(0,4),(1,2),(2,0)],'architecture_frontier');ck(front['noninjective']==front['cuts']==[(1,0)],'architecture_frontier')
for i in range(1,97):
    g=F(i,576)
    cost=lambda k:min(F(r,72)+g*F(p,12) for r,p in front[k])
    if g<F(1,24):ck(cost('noninjective')-cost('injective')==F(1,72)-g/3,'architecture_margin')
    if g>F(1,24):ck(cost('noncuts')-cost('cuts')==min(g/3-F(1,72),F(1,72)),'architecture_margin')
print(json.dumps({'checks':dict(checks),'total_checks':sum(checks.values()),'noise_pair_eigenvalue_ranges':noise_results,'architecture_pareto_frontiers':front,'scope':'exact synthetic finite tests, not empirical observations'},indent=2))
