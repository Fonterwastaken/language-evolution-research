"""Independent exact enumeration and piecewise integration of the four-scene example."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
checks=0
def ck(ok):
 global checks
 assert ok
 checks+=1

def eval_tree(e,p,t,inventory,gamma):
 n=len(e)
 @lru_cache(None)
 def opt(S,used):
  loss=min(sum(p[i]*max(F(0),e[i]-t) for i in S),sum(p[i]*max(F(0),t-e[i]) for i in S))
  for j,mask in enumerate(inventory):
   if used>>j&1:continue
   s0=tuple(i for i in S if not(mask>>i&1));s1=tuple(i for i in S if mask>>i&1)
   if s0 and s1:
    cost=(gamma*sum(p[i] for i in S) if used else F(0))+opt(s0,used|(1<<j))+opt(s1,used|(1<<j));loss=min(loss,cost)
  return loss
 return opt(tuple(range(n)),0)

# Compare all inventories with the analytical four-scene formula under several discrete price laws.
for e,p in [([F(i,3) for i in range(4)],[F(1,4)]*4),([F(0),F(1,5),F(1,2),F(1)],[F(1,10),F(2,10),F(3,10),F(4,10)])]:
 n=4;preds=[x for x in range(1,1<<n) if not(x&1)];cuts={((1<<n)-1)^((1<<i)-1) for i in range(1,n)};inventories=list(combinations(preds,2));matchings=[[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
 prices=[(e[i]+e[i+1])/2 for i in range(3)]
 for weights in ([F(1,3)]*3,[F(1,5),F(1,2),F(3,10)]):
  def r(i,j,t):return min(p[i]*max(t-e[i],0),p[j]*max(e[j]-t,0))
  D=min(sum(w*r(i,i+1,t) for t,w in zip(prices,weights)) for i in range(3))
  for g in [F(i,120) for i in range(31)]:
   costs={I:sum(w*eval_tree(e,p,t,I,g) for t,w in zip(prices,weights)) for I in inventories};best=min(costs.values())
   def match(k,t):return sum(min(r(i,j,t),g*(p[i]+p[j])) for i,j in matchings[k])
   C=min(sum(w*min(match(k,t),match(l,t)) for t,w in zip(prices,weights)) for k,l in combinations(range(3),2));ck(best==min(C,D));
   for I,c in costs.items():
    if c==best and C<D:ck(not all(x in cuts for x in I))
    if c==best and C>D:ck(all(x in cuts for x in I))

# Atomless uniform price: independent exact integration of every inventory using
# all deterministic query/action policies, not the matching formula. At a fixed
# price, every tree's utility net of fees is affine in t. Full-info regret is
# piecewise affine; integrate the lower envelope of all trees exactly.
e=[F(i,3) for i in range(4)];p=[F(1,4)]*4;n=4
preds=[x for x in range(1,16) if not(x&1)];cuts={14,12,8};inventories=list(combinations(preds,2))

def lines(I,gamma):
 @lru_cache(None)
 def rec(S,used):
  W=sum(p[i] for i in S);E=sum(p[i]*e[i] for i in S)
  out={(F(0),F(0)),(E,-W)}
  for j,mask in enumerate(I):
   if used>>j&1:continue
   s0=tuple(i for i in S if not(mask>>i&1));s1=tuple(i for i in S if mask>>i&1)
   if s0 and s1:
    cost=gamma*W if used else 0
    for a,b in rec(s0,used|1<<j):
     for c,d in rec(s1,used|1<<j):out.add((a+c-cost,b+d))
  return out
 return rec(tuple(range(n)),0)

def integrate_max(ls):
 # Keep only largest intercept for each slope, then include all interior crossings.
 d={}
 for a,b in ls:d[b]=max(d.get(b,a),a)
 ls=[(a,b) for b,a in d.items()];pts={F(0),F(1)}
 for (a,b),(c,d) in combinations(ls,2):
  x=(c-a)/(b-d)
  if 0<x<1:pts.add(x)
 pts=sorted(pts);out=F(0)
 for x,y in zip(pts,pts[1:]):
  z=(x+y)/2;a,b=max(ls,key=lambda ab:ab[0]+ab[1]*z);out+=a*(y-x)+b*(y*y-x*x)/2
 return out
full=sum(p[i]*e[i]**2/2 for i in range(n));D=F(1,144)
for g in [F(i,240) for i in range(25)]+[F(1,48),F(1,40),F(1,12),F(1,4)]:
 costs={I:full-integrate_max(lines(I,g)) for I in inventories};C=g/3-2*g*g if g<=F(1,12) else F(1,72)
 ck(min(costs.values())==min(C,D))
 for I,c in costs.items():
  if c==min(costs.values()) and C<D:ck(not all(x in cuts for x in I))
  if c==min(costs.values()) and C>D:ck(all(x in cuts for x in I))
print('lexical exact assertions:',checks)
