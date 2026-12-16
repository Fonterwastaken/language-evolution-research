"""Exact sharp containment bounds with arbitrary coordinate inclusion marginals.
Constructs actual rational schedules attaining both bounds, not only an LP optimum.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
import random,json

def interval(p,b,S):
    n=len(p);s=len(S);T=[i for i in range(n) if i not in S];m=len(T);k=b-s
    if s>b:return F(0),F(0)
    L=max(F(0),sum(p[i] for i in S)-s+1)
    a=sorted(p[i] for i in T);c=sorted(1-p[i] for i in T)
    U=min([min(p[i] for i in S)]+[sum(a[:h])/(h-m+k) for h in range(m-k+1,m+1)]+[sum(c[:h])/(h-k) for h in range(k+1,m+1)])
    return L,U

def decompose(x,S,cap):
    """Convex decomposition into integral fixed-budget subsets respecting cap.
    Integer total, integer cap, exact arithmetic; choose two fractional coordinates.
    """
    x=tuple(x);S=set(S);assert sum(x[i] for i in S)<=cap
    fr=[i for i,v in enumerate(x) if 0<v<1]
    if not fr:return {tuple(i for i,v in enumerate(x) if v):F(1)}
    pair=next(((i,j) for i,j in combinations(fr,2) if (i in S)==(j in S)),None)
    if pair is None:
        assert len(fr)==2;pair=tuple(fr)
    i,j=pair;d=int(i in S)-int(j in S); slack=cap-sum(x[t] for t in S)
    plus=min(1-x[i],x[j]);minus=min(x[i],1-x[j])
    if d>0:plus=min(plus,slack)
    if d<0:minus=min(minus,slack)
    assert plus>0 and minus>0
    y=list(x);y[i]+=plus;y[j]-=plus
    z=list(x);z[i]-=minus;z[j]+=minus
    out=defaultdict(F)
    for t,w in decompose(y,S,cap).items():out[t]+=w*minus/(plus+minus)
    for t,w in decompose(z,S,cap).items():out[t]+=w*plus/(plus+minus)
    return dict(out)

def witness(p,b,S,d):
    n=len(p);S=set(S);s=len(S);T=[i for i in range(n) if i not in S];k=b-s
    if s>b:return decompose(p,set(),0)
    a=[F(0)]*n
    for i in S:a[i]=d
    for i in T:a[i]=max(F(0),p[i]-(1-d))
    rem=k*d-sum(a[i] for i in T)
    assert rem>=0
    for i in T:
        v=min(rem,min(p[i],d)-a[i]);a[i]+=v;rem-=v
    assert rem==0
    out=defaultdict(F)
    if d:
        for t,w in decompose([v/d for v in a],set(),0).items():
            assert S<=set(t);out[t]+=d*w
    if d<1:
        for t,w in decompose([(x-y)/(1-d) for x,y in zip(p,a)],S,s-1).items():
            assert not S<=set(t);out[t]+=(1-d)*w
    assert sum(out.values())==1 and all(w>=0 and len(t)==b for t,w in out.items())
    assert [sum(w for t,w in out.items() if i in t) for i in range(n)]==p
    assert sum(w for t,w in out.items() if S<=set(t))==d
    return dict(out)

def run():
    rng=random.Random(1052);cases=0;extrema=0;uniform=0;examples=[]
    for n in range(2,9):
        for b in range(1,n):
            p=[F(b,n)]*n
            for s in range(2,b+1):
                L,U=interval(p,b,set(range(s)));ell=max(0,b-n+s)
                assert L==max(F(0),s*p[0]-s+1) and U==(s*p[0]-ell)/(s-ell)
                uniform+=1
            for _ in range(20):
                # Any convex combination of b-subsets gives an admissible marginal vector.
                subsets=[tuple(sorted(rng.sample(range(n),b))) for j in range(6)]
                weights=[rng.randrange(1,8) for j in subsets];p=[F(sum(w for t,w in zip(subsets,weights) if i in t),sum(weights)) for i in range(n)]
                S=set(rng.sample(range(n),rng.randrange(1,n+1)))
                L,U=interval(p,b,S);assert 0<=L<=U<=1
                for d in set([L,U,(L+U)/2]):witness(p,b,S,d);extrema+=1
                cases+=1
    p=[F(9,10),F(3,5),F(2,5),F(1,10)];S={0,1};b=2
    L,U=interval(p,b,S);examples.append({'marginals':p,'budget':b,'S':sorted(S),'range':[L,U],'low':[(t,w) for t,w in witness(p,b,S,L).items()],'high':[(t,w) for t,w in witness(p,b,S,U).items()]})
    return {'random_marginal_fixtures':cases,'exact_schedule_constructions':extrema,'uniform_formula_regressions':uniform,'examples':examples}
if __name__=='__main__':print(json.dumps(run(),default=str,indent=2))
