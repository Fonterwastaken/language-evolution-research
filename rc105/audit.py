"""Independent exact enumeration of normalized four-scene policies; no imports from earlier project solvers."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict,Counter
import json
from functools import lru_cache

# Build root test / optional branch split directly, instead of recursion.
S=frozenset(range(4)); bits=tuple(range(2,16,2)); invs=[v for n in range(3) for v in combinations(bits,n)]
def split(s,b):return tuple(frozenset(x for x in s if ((b>>x)&1)==v) for v in (0,1))
def partition(cells):return tuple(sorted(tuple(sorted(c)) for c in cells))
def policies(inv):
    out={(partition([S]),0)}
    for b in inv:
        left,right=split(S,b)
        opts=[]
        for cell in (left,right):
            cc=[((cell,),0)]
            for d in inv:
                if b==d:continue
                z=split(cell,d)
                if all(z):cc.append((z,len(cell)))
            opts.append(cc)
        for (c,h),(d,k) in product(*opts):out.add((partition(c+d),h+k))
    return out

def gross(part,t):return sum(min(sum(max(0,2*x-t) for x in cell),sum(max(0,t-2*x) for x in cell)) for cell in part)
def sig(parts,b):
    h=Counter()
    for part in parts:
        for cell in part:h[F(sum((b>>x)&1 for x in cell),len(cell))]+=len(cell)
    return tuple(sorted(h.items()))
def metrics(parts,b,d):
    M=C=F(0);count=[]
    for part in parts:
        for cell in part:
            a=sum((b>>x)&1 for x in cell);z=sum((d>>x)&1 for x in cell)
            for u,v in [(a,z),(len(cell)-a,len(cell)-z)]:
                if u+v:
                    M+=F(max(u,v),24); C+=F(u*u+v*v,24*(u+v));count.append((u,v))
    return M,C,tuple(count)
def exact():
    low=[];high=[];ntrip=0
    # Fee 1/48: denominator 576; gross sum/72, paid sum/12.
    for inv in invs:
        rows=list(policies(inv))
        for trip in product(rows,repeat=3):
            ntrip+=1
            parts=tuple(r[0] for r in trip); paid=sum(r[1] for r in trip);reg=sum(gross(part,t) for part,t in zip(parts,(1,3,5)))
            assert 8*reg+paid>=4
            assert 2*reg+paid>=2 # gamma=1/24: loss=(4? at fee 1/24 => denominator 288,4reg+paid); weaker unused
            # Compare entire low/high optimal affine line by scaled stats; verify from all policies.
            if 8*reg+paid==4:assert (reg,paid)==(0,4);low.append((inv,parts))
            if 2*reg+paid==2:assert (reg,paid)==(1,0);high.append((inv,parts))
    assert low and high
    # all ties in low regime from independent enumeration and published analytic phase proof
    groups=defaultdict(list); globalgroups=defaultdict(list); allrows=0
    labels=tuple(b for b in range(1,15) if b.bit_count()==2)
    for inv,parts in low:
        for b,d in combinations(labels,2):
            m,c,counts=metrics(parts,b,d);allrows+=1
            key=(b,d,sig(parts,b),sig(parts,d));row=(m,c,inv,parts,counts)
            groups[(inv,key)].append(row);globalgroups[key].append(row)
    def analyze(gs):
        bestM=bestC=F(-1);wm=wc=None;pairs=0;rank_reversals=0;ties=0
        for key,rows in gs.items():
            for a,b in combinations(rows,2):
                pairs+=1; dm=b[0]-a[0];dc=b[1]-a[1]
                if dm*dc<0:rank_reversals+=1
                if dm==0 and dc!=0:ties+=1
                if abs(dm)>bestM:bestM=abs(dm);wm=(key,a,b)
                if abs(dc)>bestC:bestC=abs(dc);wc=(key,a,b)
        return {'pairs':pairs,'groups':len(gs),'max_map_gap':bestM,'max_return_gap':bestC,'map_witness':wm,'return_witness':wc,'strict_rank_reversals':rank_reversals,'equal_map_unequal_return':ties}
    return {'inventories':len(invs),'policy_triples':ntrip,'low_optima':len(low),'high_optima':len(high),'balanced_label_pairs':len(list(combinations(labels,2))),'policy_label_rows':allrows,'same_inventory':analyze(groups),'different_inventory_allowed':analyze(globalgroups)}
if __name__=='__main__':print(json.dumps(exact(),default=str,indent=2))
