from fractions import Fraction as F
from itertools import product
from math import comb
checks=0
def ck(ok):
 global checks
 assert ok
 checks+=1
def binpmf(L,k,p):return F(comb(L,k))*p**k*(1-p)**(L-k)
for B,L,A in product(range(2,5),range(1,5),(F(2,3),F(3,4),F(9,10),F(1))):
 alpha=F(0);S=F(0);K=[F(0)]*B;collision=F(0)
 for counts in product(range(L+1),repeat=B):
  # Data counts conditional on teacher block 0. Unconditional mixture is calculated separately.
  def prob(j):
   p=F(1)
   for i,c in enumerate(counts):p*=binpmf(L,c,A if i==j else F(1,2))
   return p
  likelihood=[prob(j) for j in range(B)];den=sum(likelihood)
  if not den:continue
  post=[p/den for p in likelihood];p0=likelihood[0]
  alpha+=p0*post[0];collision+=den/B*sum(x*x for x in post)
  S+=den/B*max(post)
  for i in range(B):K[i]+=p0*post[i]
 ck(alpha==collision);ck(S*S<=alpha<=S);ck(K[0]==alpha and all(k==(1-alpha)/(B-1) for k in K[1:]));lam=(B*alpha-1)/(B-1)
 v=[F(1)]+[F(0)]*(B-1)
 for t in range(1,6):
  v=[sum(v[j]*(K[0] if j==i else K[1]) for j in range(B)) for i in range(B)];ck(v[0]==F(1,B)+(1-F(1,B))*lam**t and sum(v)==1)
print('acquisition-to-transmission exact assertions:',checks)
