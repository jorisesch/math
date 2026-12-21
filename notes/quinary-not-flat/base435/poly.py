from sympy import cyclotomic_poly
a=list(map(int,cyclotomic_poly(435,polys=True).all_coeffs()[::-1]))
h=[1]
for n in range(1,435):
    h.append(-sum(a[i]*h[n-i] for i in range(1,min(n,224)+1)))
assert len(a)==225 and max(map(abs,a))==max(map(abs,h))==1
assert all(sum(a[i]*h[k-i] for i in range(225) if 0<=k-i<435)==int(k==0)-int(k==435) for k in range(659))
for sign,b,c in [(1,3,7),(-1,4,16)]:
    assert -sum(a[n]*a[j]*h[(b+c-n+(5-j)*sign)%435] for n in range(c) for j in range(6))==2
print(*a)
print(*h)
