"""Recompute the emitted witnesses from the reciprocal series using Python integers."""
from collections import defaultdict
from sys import stdin

r=133571
m=95*r
s=8*m-1
D=72*(r-1)
M=m*s
# P is the first difference of the binary semigroup indicator below pq.
rep={i+j for i in range(0,73,5) for j in range(0,73,19)}
P=[int(i in rep)-int(i-1 in rep) for i in range(73)]
C={i:1 for i in range(5)} | {i:-1 for i in range(19,24)}
H={b*r+i:c*h for b,c in C.items() for i,h in enumerate(P) if h}
def a(e):
    return sum(P[j]*C.get((e-j*r)%95,0) for j in range(e//r+1))
# Use a slightly wider range than 160. This avoids a large dense array.
indices=[j*r+d for j in range(73) for d in range(-200,201) if 0<=j*r+d<=D]
support={e:a(e) for e in indices if a(e)}
small=[a(i) for i in range(19)]
def coefficient(t,w,n):
    val=0
    for e,b in support.items():
        i=(n-e)*w%s
        j=(n-e-i*t)//s
        while j>=0:
            h=H.get(i%m)
            if h:
                val+=b*h*sum(small[k]*H.get((j-k*t)%m,0) for k in range(j//t+1))
            i+=s
            j-=t
    return val
seen=defaultdict(set)
for line in stdin:
    if not line.startswith('W '):continue
    y,w,t,k,I,J,z=map(int,line.split()[1:])
    assert t>s and (t-y)%m==0 and w*t%s==1 and 1<=w<s and y in (-1,1)
    assert 0<=k<=16 and 0<=I<m and 0<=J<m and I%r<=72 and J%r<=72
    assert abs(z)>=2 and coefficient(t,w,k*s*t+I*t+J*s)==z
    seen[y,w].add(t)
for y in (-1,1):
    keys=[w for v,w in seen if v==y]
    assert len(keys)==(1351 if y==-1 else 1221)
    assert y%s not in keys
    for w in keys:
        t=y+m*((pow(w,-1,s)-y)*pow(m,-1,s)%s)
        if t<=s:t+=M
        assert seen[y,w]==({t,t+M} if t<M else {t})
    print(y, len(keys), 'inverse classes checked by direct expansion plus one sign class')
