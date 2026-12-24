"""Verify an odd dependency using only support data below x=4679."""
from collections import Counter
from two_check import series
M=3*5*31*929
pairs=[(0,1,1,0),(0,1,17,16),(0,3,20,17),(0,3,33,30),
       (4645,4646,1,0),(4645,4649,20,16),(4646,4649,33,30)]
a=series((3,5,31,929),4680)
g=series((3,5,31,929),4680,True)
left,right=Counter(),Counter()
for j,l,i,h in pairs:
    x=j+i
    assert x==l+h
    events=[b for b in range(x+1) for _ in range(abs(a[b]*g[x-b]))]
    assert (j,l) in list(zip(events[::2],events[1::2]))
    left.update([j,l])
    right.update([i,h])
assert len(pairs)%2 and all(v%2==0 for v in [*left.values(),*right.values()])
print("Verified seven pairs, with even incidence at every label.")
