from fractions import Fraction as F
from itertools import product
from pathlib import Path
import csv
checks=0
def ck(ok):
 global checks
 assert ok
 checks+=1
rows=[]
# r and R perfect squares, so rational half-powers are exact.
for r0,R0 in product((2,3,4),(2,3,5)):
 r=F(r0*r0); R=F(R0*R0);q=r/(1+r);eps=2*q*(1-q)
 for twice_beta in (1,2,3,4,6,8):
  beta=F(twice_beta,2);a=F(R0)**twice_beta;rb=F(r0)**twice_beta;s=(rb+1/rb)/2;t=a/(a+1)
  t0=a*s/(a*s+1);t1=a/(a+s);u=(1-eps)*t0+eps*t1;v=eps*t0+(1-eps)*t1
  pA=(v+t)/2/(1-(u-v)/2);pB=t
  ref=F(1,2)/(1-(u-v)/2)*a*(a-1)*(s-1)*(1-eps*(s+1))/((a+1)*(a+s)*(a*s+1));ck(pA-pB==ref)
  ck((pA>pB if beta<1 else pA==pB if beta==1 else pA<pB))
  # Direct enumeration of teacher words, observation words and all 16 powered posterior weights.
  for mask in (3,12,5,10):
   ys=sorted({x&mask for x in range(16)})
   for teacher in range(16):
    p=F(0)
    for y in ys:
     weights=[(a if (x&3).bit_count()%2==0 else 1)*rb**(-(y^(x&mask)).bit_count()) for x in range(16)]
     prob=sum(w for x,w in enumerate(weights) if (x&3).bit_count()%2==0)/sum(weights)
     e=(y^(teacher&mask)).bit_count();p+=q**(2-e)*(1-q)**e*prob
    expected=(u if (teacher&3).bit_count()%2==0 else v) if mask==3 else t;ck(p==expected)
  rows.append([str(q),str(R),str(beta),float(pA),float(pB),float(pA-pB)])
with open(Path(__file__).with_name('soft_reversal.csv'),'w') as f:
 w=csv.writer(f);w.writerow(['q','R','beta','p_A','p_B','p_A_minus_B']);w.writerows(rows)
print('soft posterior exact assertions:',checks)
# D3: exact rational binary symmetric experiments with mixtures of BSC orbits,
# uninformative orbits and perfect-information orbits. Independent direct
# posterior calculation and sign comparison.
checks=0
for R0 in (2,3,5):
 for b2 in (1,2,3,4,6):
  a=F(R0)**b2;t=a/(a+1)
  for L0,L1 in product((1,2,3,4),repeat=2):
   if L0==L1==1:continue
   for perfect in (False,True):
    p0=p1=F(0);delta=F(0)
    # two noisy orbits, each weight 1/4; remaining orbit uninformative or revealing
    for k in (L0,L1):
     L=F(k*k);s=F(k)**b2;h=L/(1+L);ell=1/(1+L)
     a0=a*s/(1+a*s);a1=a/(a+s)
     p0+=(h*a0+ell*a1)/4;p1+=(ell*a0+h*a1)/4
     delta+=a*(a-1)*(s-1)*(L-s)/((L+1)*(a+1)*(a+s)*(a*s+1))/4
    p0+=(F(1) if perfect else t)/2;p1+=(F(0) if perfect else t)/2
    p=p1/(1-p0+p1)
    ck(p-t==delta/(1-p0+p1));ck(p>t if b2<2 else p==t if b2==2 else p<t)
print('binary-channel exact assertions:',checks)
