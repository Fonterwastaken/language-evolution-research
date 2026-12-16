"""Exact constrained inventory frontiers. Gross regret only, full public transcript.
Independent tree partition generator; nonredundant deterministic tests.
"""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
import json, random

def canonical(cells):return tuple(sorted(tuple(sorted(c)) for c in cells))
@lru_cache(None)
def partitions(cell, inv):
    out={canonical([cell])}
    for b in inv:
        l=tuple(x for x in cell if not (b>>x)&1);r=tuple(x for x in cell if (b>>x)&1)
        if l and r:
            sub=tuple(x for x in inv if x!=b)
            out.update(canonical(a+c) for a,c in product(partitions(l,sub),partitions(r,sub)))
    return frozenset(out)

def pairs(part,p,s,t,h):
    r=sum(min(sum(p[x]*max(0,s[x]-t) for x in c),sum(p[x]*max(0,t-s[x]) for x in c)) for c in part)
    v=sum(abs(sum(p[x]*h[x] for x in c)) for c in part)
    return r,v

def hull(points):
    # Dominated points removed, then lower convex envelope. Exact rational slopes.
    by_r={}
    for r,v in points:by_r[r]=min(v,by_r.get(r,v))
    out=[]
    for r,v in sorted(by_r.items()):
        if out and v>=out[-1][1]:continue
        while len(out)>=2 and (out[-1][1]-out[-2][1])*(r-out[-1][0]) >= (v-out[-1][1])*(out[-1][0]-out[-2][0]):out.pop()
        out.append((r,v))
    return out

def mix_hull(hs,ws):
    # Minkowski sum via sorting edge slopes; vertices not Cartesian products.
    start=(sum(w*h[0][0] for w,h in zip(ws,hs)),sum(w*h[0][1] for w,h in zip(ws,hs)))
    steps=[]
    for w,h in zip(ws,hs):
        for (r,v),(r1,v1) in zip(h,h[1:]):steps.append(((v1-v)/(r1-r),w*(r1-r),w*(v1-v)))
    out=[start]
    for _,dr,dv in sorted(steps):
        r,v=out[-1];out.append((r+dr,v+dv))
    return hull(out)

def frontier(p,s,prices,ws,h,m):
    n=len(p);invs=[v for j in range(m+1) for v in combinations(range(2,2**n,2),j)]
    H=[]; checks=0
    for inv in invs:
        parts=partitions(tuple(range(n)),inv)
        rows=[{pairs(part,p,s,t,h) for part in parts} for t in prices]
        ha=mix_hull([hull(r) for r in rows],ws)
        # independently cross-check via every deterministic policy (tiny fixtures).
        direct=hull((sum(w*r for w,(r,v) in zip(ws,z)),sum(w*v for w,(r,v) in zip(ws,z))) for z in product(*rows))
        assert ha==direct,(ha,direct)
        H.append((inv,ha));checks+=1
    return H,checks

def value(H,B):
    out=None
    for inv,h in H:
        if B<h[0][0]:continue
        y=h[-1][1]
        for (r,v),(r1,v1) in zip(h,h[1:]):
            if r<=B<r1:y=v+(v1-v)*(B-r)/(r1-r);break
        if out is None or y<out[0]:out=(y,inv)
    return out

def main():
    p=[F(1,4)]*4;s=[F(i,3) for i in range(4)];t=[F(1,6),F(1,2),F(5,6)];w=[F(1,3)]*3;h=[0,0,1,-1]
    res={};checks=0
    for m in [0,1,2,3]:
        H,c=frontier(p,s,t,w,h,m);checks+=c
        res[str(m)]={'min_regret':min(ha[0][0] for _,ha in H),'zero_budget':value(H,F(0)),'zero_leakage_cost':min(ha[-1][0] for _,ha in H if ha[-1][1]==0),'points':[(str(B),value(H,B)) for B in [F(i,288) for i in range(9)]]}
        if m==2:
            # Exact universal task-minimal leakage obstruction for all pairs at zero regret.
            per_inv=[]
            for inv,ha in H:
                if ha[0][0]:continue
                parts=partitions(tuple(range(4)),inv)
                valid=[[a for a in parts if all(all((s[x]>tt)==(s[c[0]]>tt) for x in c) for c in a)] for tt in t]
                for pol in product(*valid):
                    gaps=[]
                    for i,j in combinations(range(4),2):
                        hh=[int(x==i)-int(x==j) for x in range(4)]
                        full=sum(ww*pairs(a,p,s,tt,hh)[1] for ww,a,tt in zip(w,pol,t));base=sum(ww*sum(abs(sum(p[x]*hh[x] for x in range(4) if (s[x]>tt)==k)) for k in (False,True)) for ww,tt in zip(w,t))
                        gaps.append(full-base)
                    assert max(gaps)>=F(1,6)
                    per_inv.append((max(gaps),inv,pol))
            res['universal_two_bit']={'perfect_policy_count':len(per_inv),'minimum_worst_pair_gap':min(per_inv)[0],'witness':min(per_inv)}
    # Strict gap and discontinuity: balanced meaning base rates, unequal scene masses.
    p=[F(i,5) for i in [1,1,1,2]];h=[0,-1,-1,1]
    H,c=frontier(p,s,t,w,h,2);checks+=c
    # Check every vertex, exact lower bound on each dictionary, and all breakpoints.
    for inv,ha in H:
        injective=len({tuple((b>>x)&1 for b in inv) for x in range(4)})==4
        assert all(v+12*r>=F(2,5) for r,v in ha)
        if injective:assert all(v+12*r>=F(8,15) for r,v in ha)
        else:assert ha[0][0]>=F(1,90)
    assert dict(H)[(6,12)][:2]==[(F(0),F(8,15)),(F(1,30),F(2,15))]
    assert dict(H)[(2,14)]==[(F(1,90),F(4,15)),(F(1,30),F(0))]
    weighted=[]
    for k in range(91):
        B=F(k,2700);y=(F(8,15)-12*B if B<F(1,90) else max(F(0),F(2,5)-12*B))
        assert value(H,B)[0]==y
        if k in [0,15,29,30,45,60,90]:weighted.append([B,y,max(F(0),F(2,5)-12*B)])
    res['weighted_gap']={'weights':[1,1,1,2],'contrast':h,'exact_budget_checks':91,'zero_regret_constrained':F(8,15),'zero_regret_unrestricted':F(2,5),'threshold':F(1,90),'left_limit':F(2,5),'at_threshold':F(4,15),'points_budget_constrained_unrestricted':weighted}
    # Independently test random weights/scores and meaning pair on all two-bit inventories.
    rng=random.Random(109);random_tests=0
    for _ in range(25):
        weights=[rng.randint(1,7) for _ in range(4)];p=[F(a,sum(weights)) for a in weights]
        w0=[rng.randint(1,7) for _ in range(3)];w=[F(a,sum(w0)) for a in w0]
        h=[rng.choice([-1,0,1]) for _ in range(4)]
        H,c=frontier(p,s,t,w,h,2);checks+=c;random_tests+=1
        assert min(ha[0][0] for _,ha in H)==0
    print(json.dumps({'inventory_hull_crosschecks':checks,'random_weight_fixtures':random_tests,'four_scene':res},default=str,indent=2))
if __name__=='__main__':main()
