from moments_check import cyclotomic,inverse_period,isprime
from math import gcd
import numpy as np
for m,r in [(465,31),(885,59),(915,61),(903,43)]:
    a=cyclotomic(m)
    h=np.array(inverse_period(m))
    def flat(s):
        v=np.zeros(m,dtype=int)
        for j,b in enumerate(a[:-1]):
            v=np.roll(v,s)+b*h
            if max(abs(v[:s]))>1:return False
        return True
    print(m,[s for s in range(1,m) if gcd(m,s)==1 and flat(s+m)],
          [s for s in range(r+1,m) if isprime(s) and flat(s)])
