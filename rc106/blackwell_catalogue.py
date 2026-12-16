"""All-prior exact Blackwell classification and rational garbling certificates."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'rc105'))
from audit import invs,policies,gross,metrics,sig

def canonical(counts):
    out=Counter()
    for u,v in counts:
        if u+v:out[F(u,u+v)]+=F(u+v,24)
    return tuple(sorted(out.items()))
def error(counts,p):return sum(min(p*u,(1-p)*v)/12 for u,v in counts)

def interval_take(source,a,w):
    taken=[];x=F(0)
    for z,b in source:
        taken.append(max(F(0),min(x+b,a+w)-max(x,a)));x+=b
    return taken

def construct(source,target):
    # Coupling is found by quantile-interval allocation. Only its exact verified
    # marginals and conditional moments are used as the certificate.
    source=list(source);remaining=[w for z,w in source];G=[[F(0) for z,w in target] for z,w in source]
    for j,(y,w) in enumerate(target):
        rows=[(z,m) for (z,_),m in zip(source,remaining)];T=sum(remaining);cums=[F(0)];
        for m in remaining:cums.append(cums[-1]+m)
        starts=sorted({F(0),T-w}|{a for x in cums for a in (x,x-w) if 0<=a<=T-w})
        moments=[sum(z*t for (z,_),t in zip(rows,interval_take(rows,a,w))) for a in starts]
        dest=w*y;start=None
        for i,a in enumerate(starts):
            if moments[i]==dest:start=a;break
            if i+1<len(starts) and moments[i]<dest<moments[i+1]:
                start=a+(starts[i+1]-a)*(dest-moments[i])/(moments[i+1]-moments[i]);break
        assert start is not None, (source,target,j,dest,moments)
        t=interval_take(rows,start,w)
        for i,m in enumerate(t):G[i][j]=m;remaining[i]-=m
    assert all(v==0 for v in remaining)
    # G is the joint law under a common fair hypothesis prior. Dividing by fine
    # category mass yields a stochastic kernel independent of the hypothesis.
    for i,(x,w) in enumerate(source):assert sum(G[i])==w and min(G[i])>=0
    for j,(y,w) in enumerate(target):
        assert sum(G[i][j] for i in range(len(source)))==w
        assert sum(source[i][0]*G[i][j] for i in range(len(source)))==w*y
    # Explicitly reconstruct both rows of the binary likelihood after garbling.
    R=[[a/w for a in row] for row,(z,w) in zip(G,source)]
    for i,row in enumerate(R):assert min(row)>=0 and sum(row)==1
    for j,(y,w) in enumerate(target):
        for h in (0,1):
            assert sum(2*sw*(x if h else 1-x)*R[i][j] for i,(x,sw) in enumerate(source))==2*w*(y if h else 1-y)
    return R

def run():
    low=[]
    for inv in invs:
        for trip in product(policies(inv),repeat=3):
            p=tuple(r[0] for r in trip)
            if sum(r[1] for r in trip)==4 and sum(gross(part,t) for part,t in zip(p,(1,3,5)))==0:low.append((inv,p))
    groups=defaultdict(list)
    for inv,parts in low:
        for b,d in combinations(range(1,15),2):
            _,_,counts=metrics(parts,b,d);groups[(b,d,sig(parts,b),sig(parts,d))].append(counts)
    eq=strict=incomp=ties=0;certs=Counter();breakchecks=0
    for rows in groups.values():
        for a,b in combinations(rows,2):
            breaks=sorted({F(0),F(1)}|{F(v,u+v) for u,v in a+b if u+v})
            diffs=[error(a,p)-error(b,p) for p in breaks];breakchecks+=len(breaks)
            signs={int(v>0)-int(v<0) for v in diffs}
            if signs=={0}:
                eq+=1;assert canonical(a)==canonical(b);continue
            if {-1,1}<=signs:incomp+=1;continue
            strict+=1;ties+=int(error(a,F(1,2))==error(b,F(1,2)))
            src,dst=(canonical(b),canonical(a)) if 1 in signs else (canonical(a),canonical(b));certs[(src,dst)]+=1
    assert (eq,strict,incomp,ties)==(404,76,0,32)
    witnesses=[]
    for (a,b),count in sorted(certs.items()):
        R=construct(a,b)
        witnesses.append({'multiplicity':count,'fine_posterior_law':a,'coarse_posterior_law':b,'garbling_matrix':R})
    return {'pairs':eq+strict+incomp,'equivalent':eq,'strict_dominance':strict,'incomparable':incomp,'strict_with_equal_fair_MAP':ties,'exact_risk_breakpoint_checks':breakchecks,'distinct_strict_category_pairs':len(certs),'explicit_certificates':witnesses}
if __name__=='__main__':print(json.dumps(run(),default=str,indent=2))
