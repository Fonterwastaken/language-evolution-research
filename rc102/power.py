"""Numerically enumerate binomial sampling outcomes for the two-sided pooled z test.
One independent Bernoulli outcome per participant; no human observations.
"""
from math import comb, sqrt
from statistics import NormalDist
import json

def power(n,a,b):
    p=[comb(n,k)*a**k*(1-a)**(n-k) for k in range(n+1)]
    q=[comb(n,k)*b**k*(1-b)**(n-k) for k in range(n+1)]
    z=NormalDist().inv_cdf(.975)
    result=0.0
    for i,pi in enumerate(p):
        for j,qj in enumerate(q):
            pool=(i+j)/(2*n)
            if 0<pool<1 and abs(j-i)/n > z*sqrt(2*pool*(1-pool)/n): result+=pi*qj
    return result
if __name__=='__main__':
    print(json.dumps([{'per_arm':n,'ideal_power':round(power(n,7/12,2/3),4),'half_effect_power':round(power(n,7/12,7/12+1/24),4),'null_rejection':round(power(n,7/12,7/12),4)} for n in (400,500,550,600,700)],indent=2))
