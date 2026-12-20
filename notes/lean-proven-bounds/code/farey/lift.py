"""Lift a maximizing Farey pattern at (p,q)=(3,13) to a new prime r."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "quaternary"))
from check_witnesses import isprime as prime, check

M, D, R, S = 39, 24, 14, 14
A, h, k0, m = 0, 11, 11, 11
a, b = 21, 44
r = M*D*(D+2)+1
while not (prime(r) and R*r%M==1):
    r += 1
sigma = S+M*((2*(r*(A*b+a)-S*b)+M*b)//(2*M*b))
d = sigma % r
# Original cell has beta just above 0. Only j=0 and j=23
# have fractional parts below the cutoff.
residue = (r*(h-k0))%M
e = residue or M
assert e < min(j*d%r for j in range(1,D+1))
frac = sorted(((e-j*d)%r,j) for j in range(D+1))
assert {j for _,j in frac[:2]}=={0,23}
s = pow(sigma,-1,M*r)+M*r
while not prime(s):
    s += M*r
n0=m*r*s+s*frac[1][0]
n=n0+(s*(k0*r+e)-n0)%(M*r)
assert n < m*r*s+s*frac[2][0]
print('r, s, n, sigma, e =',r,s,n,sigma,e)
check(3, 13, r, s, n, 26)
