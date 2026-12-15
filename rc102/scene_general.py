"""Exhaustive exact dynamic programming for arbitrary positive integer scene weights.
Synthetic finite model only. Score gaps and task prices are equally spaced.
"""
from itertools import combinations
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
import json

def solve(weights,m,fee):
    n=len(weights); total=sum(weights); full=(1<<n)-1; scale=lcm(2*(n-1),fee.denominator)
    # all nonconstant predicates modulo complement, unique inventory at most m
    bits=tuple(range(2,1<<n,2)); invs=[v for k in range(m+1) for v in combinations(bits,k)]
    summaries={v:[0,0,0,F(0),F(0),F(0),F(0)] for v in invs}
    masses=[sum(weights[i] for i in range(n) if (s>>i)&1) for s in range(1<<n)]
    leaf_map=[F(0) if not s else F(max(weights[i] for i in range(n) if (s>>i)&1),total) for s in range(1<<n)]
    leaf_ret=[F(0) if not s else F(sum(weights[i]**2 for i in range(n) if (s>>i)&1),total*masses[s]) for s in range(1<<n)]
    for t in range(n-1):
        reg=[min(sum(weights[i]*max(0,2*i-(2*t+1)) for i in range(n) if (s>>i)&1),sum(weights[i]*max(0,(2*t+1)-2*i) for i in range(n) if (s>>i)&1))*(scale//(2*(n-1))) for s in range(1<<n)]
        @lru_cache(None)
        def opt(s,rem,paid):
            v=[reg[s],1,1,leaf_map[s],leaf_map[s],leaf_ret[s],leaf_ret[s]]
            for b in rem:
                x,y=s&b,s&~b
                if not x or not y:continue
                rr=tuple(a for a in rem if a!=b)
                u,w=opt(x,rr,True),opt(y,rr,True)
                cand=[u[i]+w[i] for i in range(7)]
                if paid:cand[0]+=int(fee*scale)*masses[s]
                if cand[0]<v[0]:v=cand
                elif cand[0]==v[0]:
                    for i in (1,3,5):v[i]=min(v[i],cand[i])
                    for i in (2,4,6):v[i]=max(v[i],cand[i])
            return v
        for inv in invs:
            v=opt(full,inv,False); summaries[inv]=[a+b for a,b in zip(summaries[inv],v)]
    val=min(v[0] for v in summaries.values()); winners=[v for v in summaries.values() if v[0]==val]
    return {'inventories':len(invs),'optimal_inventories':len(winners),'loss':F(val,scale*total*(n-1)), 'cells':(F(min(v[1] for v in winners),n-1),F(max(v[2] for v in winners),n-1)), 'map':(min(v[3] for v in winners)/(n-1),max(v[4] for v in winners)/(n-1)), 'return':(min(v[5] for v in winners)/(n-1),max(v[6] for v in winners)/(n-1))}

def run():
    out=[]
    for weights,m in [((1,1,1,1),2),((1,1,1,1,1),3),((10,10,10,10,11),3),((1,1,1,1,20),3),((1,1,1,1,1,1),3)]:
        n=len(weights); pmin=F(min(weights),sum(weights));pmax=F(max(weights),sum(weights));wmin=F(1,n-1)
        delta=pmin/(2*(n-1)**2); lo=delta/(2*(m-1));hi=F(1,3)
        low=solve(weights,m,lo);high=solve(weights,m,hi)
        bound=(2+wmin)*pmin-2*pmax
        assert low['cells'][0]>=2+wmin and high['cells'][1]<=2
        for k in ('map','return'): assert low[k][0]-high[k][1]>=bound
        out.append({'weights':weights,'m':m,'fees':[str(lo),str(hi)],'guaranteed_gap':str(bound),'low':low,'high':high})
    return out
if __name__=='__main__':print(json.dumps(run(),default=str,indent=2))
