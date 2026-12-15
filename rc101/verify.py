"""Exact enumeration of the RC101 four-scene shared-channel model.
No external data. Python standard library only. Fees and all probabilities rational.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
import json
from pathlib import Path

S=tuple(range(4)); E=tuple(F(i,3) for i in S); T=(F(1,6),F(1,2),F(5,6))
# Masks modulo complement (scene 0 always excluded); all 7 nonconstant cuts/codes.
BITS=tuple(range(2,16,2)); CUTS={14,12,8}
INV=tuple(i for k in range(3) for i in combinations(BITS,k))

def stop(cell,t):
    return max(F(0),sum((E[i]-t)/4 for i in cell))

@lru_cache(None)
def trees(cell, remaining, t, paid):
    """All (gross payoff, expected paid reads, terminal partition) triples.
    Payoff and read count are weighted by unconditional uniform scene mass.
    Non-splitting reads omitted: zero utility benefit; strictly dominated at positive fee
    when paid; a free non-splitting read cannot improve upon direct next query.
    """
    out={(stop(cell,t),F(0),(cell,))}
    for b in remaining:
        left=tuple(i for i in cell if not (b>>i)&1)
        right=tuple(i for i in cell if (b>>i)&1)
        if not left or not right: continue
        rest=tuple(x for x in remaining if x!=b)
        for u,h,p in trees(left,rest,t,True):
            for v,k,q in trees(right,rest,t,True):
                out.add((u+v,h+k+(F(len(cell),4) if paid else 0),tuple(sorted(p+q))))
    return frozenset(out)


def opt(inventory,t,gamma):
    candidates=trees(S,inventory,t,False)
    best=max(u-gamma*h for u,h,_ in candidates)
    return best,tuple(sorted((u,h,p) for u,h,p in candidates if u-gamma*h==best))


def solve(gamma):
    per={i:tuple(opt(i,t,gamma) for t in T) for i in INV}
    value=max(sum(v for v,_ in a)/3 for a in per.values())
    winners={i:a for i,a in per.items() if sum(v for v,_ in a)/3==value}
    # Under a uniform prior both MAP success and posterior return are number of cells / 4.
    lo=min(sum(min(F(len(p),4) for _,_,p in a) for _,a in rows)/3 for rows in winners.values())
    hi=max(sum(max(F(len(p),4) for _,_,p in a) for _,a in rows)/3 for rows in winners.values())
    return value,winners,(lo,hi)


def kernel(parts):
    return [[sum((F(1,3*len(cell)) for partition in parts for cell in partition if i in cell and j in cell),F(0)) for j in S] for i in S]

def matvec(K,f): return [sum(a*b for a,b in zip(row,f)) for row in K]

def test():
    assert len(INV)==29
    full=sum(sum(max(F(0),e-t)/4 for e in E) for t in T)/3
    checked=0; report=[]
    # Check every intersection of feasible aggregate-policy affine payoff lines,
    # plus a point in every interval. Within intervals optimal line sets cannot change.
    # We keep all feasible policy lines (not just the upper envelope).
    from itertools import product
    lines=set()
    for inv in INV:
        for triple in product(*(trees(S,inv,t,False) for t in T)):
            lines.add((sum(x[0] for x in triple)/3,sum(x[1] for x in triple)/3))
    cross={F(0),F(1,24),F(1,4)}
    for (u,h),(v,k) in combinations(sorted(lines),2):
        if h!=k:
            g=(u-v)/(h-k)
            if g>=0: cross.add(g)
    grid=sorted(cross); grid=sorted(set(grid)|{(a+b)/2 for a,b in zip(grid,grid[1:])}|{grid[-1]+1})
    for g in grid:
        if g==0: continue # costless extra reads can change transcripts
        val,winners,ret=solve(g)
        assert full-val==min(F(1,72),g/3),(g,full-val)
        if g<F(1,24):
            assert all(not set(i)<=CUTS for i in winners)
            assert ret==(F(2,3),F(2,3)),(g,ret)
        elif g>F(1,24):
            assert all(len(i)==2 and set(i)<=CUTS for i in winners)
            assert ret==(F(5,12),F(1,2)),(g,ret)
        else:
            assert any(set(i)<=CUTS for i in winners) and any(not set(i)<=CUTS for i in winners)
            assert ret==(F(5,12),F(2,3))
        checked+=1
        if g in (F(1,48),F(1,24),F(1,12),F(1,4)):
            report.append({'fee':str(g),'loss':str(full-val),'optimal_inventories':len(winners),'return_range':[str(x) for x in ret]})
    # Explicit low-fee optimal policy: adjacent-pair root, reveal ambiguous outer pair.
    P=(((0,),(1,),(2,3)),((0,1),(2,3)),((0,1),(2,),(3,)))
    low_inv=(6,12) # root 12, second 6 splits both pairs
    for t,p in zip(T,P): assert any(q==p for _,_,q in opt(low_inv,t,F(1,48))[1])
    K=kernel(P)
    for f,eig in [([1,1,1,1],F(1)),([1,1,-1,-1],F(1)),([1,-1,0,0],F(1,3)),([0,0,1,-1],F(1,3))]:
        assert matvec(K,f)==[eig*x for x in f]
    assert sum(K[i][i] for i in S)/4==F(2,3)
    # Counterexample: two observation channels of a common fair binary latent state.
    A=[[F(2,5),0,F(3,5)],[0,F(2,5),F(3,5)]]
    B=[[F(3,4),F(1,4)],[F(1,4),F(3,4)]]
    def scores(Q):
        cols=list(zip(*Q)); w=[sum(c)/2 for c in cols]; p=[tuple(x/(2*z) for x in c) for c,z in zip(cols,w)]
        return sum(z*max(c) for z,c in zip(w,p)),sum(z*sum(x*x for x in c) for z,c in zip(w,p))
    assert scores(A)==(F(7,10),F(7,10)); assert scores(B)==(F(3,4),F(5,8))
    return {'inventories':len(INV),'affine_lines':len(lines),'positive_fee_checks':checked,'examples':report,'low_kernel':[[str(x) for x in r] for r in K],'low_spectrum':['1','1','1/3','1/3'],'rank_reversal':{'A':[str(x) for x in scores(A)],'B':[str(x) for x in scores(B)]}}

if __name__=='__main__': print(json.dumps(test(),indent=2))
