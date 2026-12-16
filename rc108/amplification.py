"""Exact likelihood-product calculation (count compressed); numerical exponents only illustrative."""
from fractions import Fraction as F
from collections import defaultdict
from math import gcd,log,exp,ceil,log1p
import json
A=[(2,1,1)]*3+[(2,2,1),(1,0,0),(1,0,0),(1,1,1),(1,0,1)]
B=[(2,1,1)]*3+[(2,2,1),(1,0,0),(1,0,1),(1,0,1),(1,1,0)]
def row(cells,e):
 return [(F(e*s+(1-2*e)*x,12),F(e*s+(1-2*e)*y,12)) for s,x,y in cells]+[(F((1-e)*s-(1-2*e)*x,12),F((1-e)*s-(1-2*e)*y,12)) for s,x,y in cells]
def risk(cells,e,n,p=F(1,2)):
 # Group output likelihood ratios, keeping exact total mass under Q. Exclusive events have zero risk.
 d=defaultdict(F)
 for a,b in row(cells,e):
  if a and b:d[a/b]+=b
 state={F(1):F(1)}
 for _ in range(n):
  nxt=defaultdict(F)
  for ratio,mass in state.items():
   for r,w in d.items():nxt[ratio*r]+=mass*w
  state=nxt
 return sum(w*min(p*r,1-p) for r,w in state.items())
def main():
 checks=0;examples=[]
 for e in [F(0),F(1,20),F(1,10),F(1,4),F(1,2)]:
  for n in range(1,9):
   for p in [F(1,2),F(1,5),F(4,5)]:
    a=risk(A,e,n,p);b=risk(B,e,n,p);assert b<=a;checks+=1
 # exact E values for n=30 (no label noise); product success in independent copies
 a=risk(A,F(0),30);b=risk(B,F(0),30)
 for k in [100,1000,10000,100000]:
  examples.append({'copies':k,'trials_per_copy':30,'A_all_correct':round(exp(k*log1p(-float(a))),9),'B_all_correct':round(exp(k*log1p(-float(b))),9)})
 print(json.dumps({'exact_prior_noise_horizon_comparisons':checks,'noiseless_n30_error_A':str(a),'noiseless_n30_error_B':str(b),'independent_copy_illustration':examples},indent=2))
if __name__=='__main__':main()
