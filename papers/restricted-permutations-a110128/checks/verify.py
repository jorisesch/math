"""Exact verification of the recurrence for OEIS A110128 (permutations with |p(i+2)-p(i)| != 2).
Needs python-flint (pip install python-flint). Run: python3 verify.py   (about 2 minutes)
Files: derivatives.json, certificates.json(.gz), relations.json, recurrence.json."""
import json, gzip, os, sys, time
from fractions import Fraction
from itertools import permutations
from math import factorial, gcd
from flint import fmpq_poly, fmpq, fmpz_poly

HERE = os.path.dirname(os.path.abspath(__file__))
def load(name):
    p = os.path.join(HERE, name)
    if os.path.exists(p): return json.load(open(p))
    return json.load(gzip.open(p + '.gz', 'rt'))
T0 = time.time()
def ok(msg): print(f'ok  {msg}  ({time.time()-T0:.0f} s)', flush=True)

# ---------- polynomials in t (Laurent), x, y, k as dicts {(a,b,c,e): int} ----------
def padd(*ps):
    r = {}
    for p in ps:
        for m, c in p.items(): r[m] = r.get(m, 0) + c
    return {m: c for m, c in r.items() if c}
def pmul(p, q):
    r = {}
    for m, c in p.items():
        for n, d in q.items():
            z = (m[0]+n[0], m[1]+n[1], m[2]+n[2], m[3]+n[3]); r[z] = r.get(z, 0) + c*d
    return {m: c for m, c in r.items() if c}
def psc(p, s): return {m: c*s for m, c in p.items() if c*s}
def pdiff(p, v):
    i = 'txyk'.index(v); r = {}
    for m, c in p.items():
        if m[i]:
            z = list(m); z[i] -= 1; r[tuple(z)] = r.get(tuple(z), 0) + c*m[i]
    return {m: c for m, c in r.items() if c}
def psub_k(p, s):  # p(k -> k+s)
    r = {}
    for (a, b, c, e), q in p.items():
        for j in range(e+1):
            z = (a, b, c, j); r[z] = r.get(z, 0) + q*factorial(e)//(factorial(j)*factorial(e-j))*s**(e-j)
    return {m: c for m, c in r.items() if c}
def mono(a=0, b=0, c=0, e=0, q=1): return {(a, b, c, e): q}
def fromjson(P): return padd(*[{tuple(m): q} for m, q in P]) if P else {}
def mat(M): return [[fromjson(q) for q in row] for row in M]
def mmul(A, B): return [[padd(*[pmul(A[i][l], B[l][j]) for l in range(len(B))]) for j in range(len(B[0]))] for i in range(len(A))]
def madd(A, B): return [[padd(a, b) for a, b in zip(r, s)] for r, s in zip(A, B)]

der = load('derivatives.json')
L = fromjson(der['L']); C = mat(der['C']); U0 = [fromjson(q) for q in der['U0']]
N = {v: mat(der['N'][v]) for v in 'txy'}

# ---------- 1. the generating function, C and U0 ----------
t_, x_, y_, z1 = mono(1), mono(0, 1), mono(0, 0, 1), {(0, 0, 0, 0): 1}
# Sum F_s z^s = (1+tz)(1+z)/Den(z), Den = (1+tz)(1+z) - x tz(1-tz)(1+z) - y z(1-z)(1+tz)
# as a polynomial in z with coefficients d_i in t,x,y:
d = [z1,
     padd(t_, z1, psc(pmul(x_, t_), -1), psc(y_, -1)),
     padd(t_, psc(pmul(x_, t_), -1), pmul(pmul(x_, t_), t_), psc(pmul(y_, t_), -1), y_),
     padd(pmul(pmul(x_, t_), t_), pmul(y_, t_))]
numz = [z1, padd(t_, z1), t_]
# check Den by expanding the definition with z as the 4th variable slot (reuse slot k as z here)
Z = mono(0, 0, 0, 1)
Den_def = padd(pmul(padd(z1, pmul(t_, Z)), padd(z1, Z)),
               psc(pmul(pmul(pmul(x_, t_), Z), pmul(padd(z1, psc(pmul(t_, Z), -1)), padd(z1, Z))), -1),
               psc(pmul(pmul(y_, Z), pmul(padd(z1, psc(Z, -1)), padd(z1, pmul(t_, Z)))), -1))
assert Den_def == padd(*[pmul(d[i], {(0, 0, 0, i): 1}) for i in range(4)])
# g(u) = u(1-u)/(1+u): 1 - x g(tz) - y g(z) = Den / ((1+tz)(1+z)), checked via the series below
def Fseries(S):
    F = []
    for s in range(S+1):
        f = numz[s] if s < 3 else {}
        for i in range(1, 4):
            if s-i >= 0: f = padd(f, psc(pmul(d[i], F[s-i]), -1))
        F.append(f)
    return F
F = Fseries(20)
# independent: F_s = sum over compositions of s into blocks, block of length l has weight w(l) and is
# marked x t^l or y; w(1) = 1, w(l) = 2(-1)^(l-1)   [g(u) = sum w(l) u^l = u(1-u)/(1+u)]
def w(l): return 1 if l == 1 else 2*(-1)**(l-1)
G = [z1]
for s in range(1, 15):
    f = {}
    for l in range(1, s+1):
        f = padd(f, psc(pmul(padd(pmul(x_, mono(l)), y_), G[s-l]), w(l)))
    G.append(f)
assert F[:15] == G
expC = [[{}, z1, {}], [{}, {}, z1], [psc(d[3], -1), psc(d[2], -1), psc(d[1], -1)]]
assert C == expC and U0 == F[:3]
ok('generating function, companion matrix C and U_0 = (F_0, F_1, F_2)')

# ---------- 2. derivative matrices: L dU_k/dv = N_v(k) U_k for all k ----------
for v in 'txy':
    Nk1 = [[psub_k(q, 1) for q in r] for r in N[v]]
    Nk0 = [[{m: c for m, c in q.items() if m[3] == 0} for q in r] for r in N[v]]
    lhs = [padd(*[pmul(Nk0[i][j], U0[j]) for j in range(3)]) for i in range(3)]
    assert lhs == [pmul(L, pdiff(u, v)) for u in U0], v
    assert mmul(Nk1, C) == madd([[pmul(L, pdiff(q, v)) for q in r] for r in C], mmul(C, N[v])), v
ok('L dU/dv = N_v(k) U for v = t, x, y (induction: base case and step)')

# ---------- 3. b(n) = < [t^h] F_h F_(n-h) >, h = ceil(n/2), <x^a y^b> = a! b! ----------
def bracket(P, T):
    return sum(c*factorial(b)*factorial(cc) for (a, b, cc, e), c in P.items() if a == T)
def a_formula(n):
    if n < 2: return 1
    h = (n+1)//2; return bracket(pmul(F[h], F[n-h]), h)
def brute(n): return sum(all(abs(p[i+2]-p[i]) != 2 for i in range(n-2)) for p in permutations(range(n)))
A = [a_formula(n) for n in range(25)]
assert all(A[n] == brute(n) for n in range(10))
ok(f'formula matches a direct count for n <= 9: {A[:10]}')

# ---------- 4. zero expressions, as L * Q in the free module with basis w_e = U_i U_j ----------
PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]; PI = {p: i for i, p in enumerate(PAIRS)}
# elements: dict (T, a, b, e) -> coefficient polynomial in k as list [c0, c1] (affine)
Lm = [(m[0], m[1], m[2], c) for m, c in L.items()]
Nm = {v: [[[(m[0], m[1], m[2], m[3], c) for m, c in q.items()] for q in r] for r in N[v]] for v in 'txy'}
def put(R, z, c0, c1=0):
    a, b = R.get(z, (0, 0)); R[z] = (a+c0, b+c1)
def Ltimes(R, T, a, b, e, c0, c1=0):          # add (c0 + c1 k) * L * t^T x^a y^b w_e
    for (p, q, r, c) in Lm: put(R, (T+p, a+q, b+r, e), c*c0, c*c1)
def zero_expr(lab):
    v, e, T, a, b = lab; i, j = PAIRS[e]; R = {}
    if v == 's':     # Q = t^T x^a y^b w - t^(2-T-i-j) x^b y^a w     (symmetry t -> 1/t, x <-> y)
        Ltimes(R, T, a, b, e, 1); Ltimes(R, 2-T-i-j, b, a, e, -1)
    else:            # Q = d/dv (t^T x^a y^b w) - (extra term);  L dw/dv = (N U)_i U_j + U_i (N U)_j
        for A_, B_ in ((i, j), (j, i)):
            for l in range(3):
                e2 = PI[tuple(sorted((l, B_)))]
                for (p, q, r, kk, c) in Nm[v][A_][l]:
                    put(R, (T+p, a+q, b+r, e2), c if kk == 0 else 0, c if kk == 1 else 0)
                    assert kk <= 1
        if v == 't':   # Q = d/dt P - (k+2) P / t  :  [t^(k+1)] of it is 0
            Ltimes(R, T-1, a, b, e, T-2, -1)
        if v == 'x':   # Q = d/dx P - P, with 1 <= a :  <d/dx P> = <P>
            assert a >= 1; Ltimes(R, T, a-1, b, e, a); Ltimes(R, T, a, b, e, -1)
        if v == 'y':
            assert b >= 1; Ltimes(R, T, a, b-1, e, b); Ltimes(R, T, a, b, e, -1)
    return {z: c for z, c in R.items() if c != (0, 0)}
def L_mono(T, a, b, e):
    R = {}; Ltimes(R, T, a, b, e, 1); return R
def L_shifted(T, a, b, e):
    """L * t^(T-1) x^a y^b (C U)_i (C U)_j : the same monomial at k+1, written at k"""
    i, j = PAIRS[e]; R = {}
    for l in range(3):
        for l2 in range(3):
            for m1, q1 in C[i][l].items():
                for m2, q2 in C[j][l2].items():
                    Ltimes(R, T-1+m1[0]+m2[0], a+m1[1]+m2[1], b+m1[2]+m2[2], PI[tuple(sorted((l, l2)))], q1*q2)
    return {z: c for z, c in R.items() if c != (0, 0)}

cf = load('certificates.json')
LABS = [tuple(l) for l in cf['zero_expressions']]; MAST = [tuple(m) for m in cf['masters']]; OBS = [tuple(o) for o in cf['observables']]
CERT = cf['certificates']; NR = len(LABS); del cf
for (v, e, T, a, b) in LABS: assert v in 'txys' and (v != 'x' or a >= 1) and (v != 'y' or b >= 1)
ROWS = [zero_expr(l) for l in LABS] + [L_mono(*m) for m in MAST]
TARGETS = [L_shifted(*m) for m in MAST] + [L_mono(*o) for o in OBS]
ok(f'{NR} zero expressions built')

# ---------- 5. the 44 certificates:  D(k) * target = sum_r c_r(k) * (zero expr r) + sum_m S_m(k) * master m ----------
def Q(cs): return fmpq_poly([fmpq(Fraction(c).numerator, Fraction(c).denominator) for c in cs])
ZP = fmpq_poly([])
def aff(c): return fmpq_poly([c[0], c[1]])
SD, SE = [], []
for j, t in enumerate(CERT):
    Dj = Q(t['D']); acc = {}
    for z, c in TARGETS[j].items(): acc[z] = Dj*aff(c)
    for key, cs in t['E'].items():
        e = Q(cs)
        for z, c in ROWS[int(key)].items(): acc[z] = acc.get(z, ZP) - e*aff(c)
    assert all(v == 0 for v in acc.values()), ('certificate', j)
    SD.append(Dj); SE.append({int(key)-NR: Q(cs) for key, cs in t['E'].items() if int(key) >= NR})
del CERT, ROWS
ok('44 certificate identities hold in Q[k]')

# ---------- 6. relations, invariance and the recurrence, over Q(k) ----------
rel = load('relations.json'); BOUND, FREE = rel['bound'], rel['free']
assert sorted(BOUND+FREE) == list(range(42))
BD = [Q(t['D']) for t in rel['B']]
def lcm(a, b): return a*(b//a.gcd(b))
ONE = fmpq_poly([1]); LS = ONE; dB = ONE
for p in SD: LS = lcm(LS, p)
for p in BD: dB = lcm(dB, p)
Sn = [[ZP]*42 for _ in range(44)]
for i in range(44):
    for m, e in SE[i].items(): Sn[i][m] = e*(LS//SD[i])
Xn = [[ZP]*22 for _ in range(42)]              # dB * X,  V = X W
for i, c in enumerate(BOUND): Xn[c] = [Q(cs)*(dB//BD[i]) for cs in rel['B'][i]['E']]
for j, c in enumerate(FREE): Xn[c] = [dB if l == j else ZP for l in range(22)]
Y = [[sum((Sn[i][l]*Xn[l][j] for l in range(42) if Sn[i][l] != 0 and Xn[l][j] != 0), ZP) for j in range(22)] for i in range(44)]
h = LS*dB                                     # S(k) X(k) = Y(k) / h(k)
def sh(p, s): return p(fmpq_poly([s, 1]))
dB1 = sh(dB, 1)
for i in range(20):
    Bi1 = [sh(Xn[BOUND[i]][l], 1) for l in range(22)]
    for j in range(22):
        assert Y[BOUND[i]][j]*dB1 == sum((Bi1[l]*Y[FREE[l]][j] for l in range(22)), ZP), ('invariance', i, j)
ok('relations are invariant: (S X)_bound(k) = B(k+1) (S X)_free(k)')
K = load('recurrence.json'); assert len(K) == 25
def operator_row(parity):
    """n = 2k + parity; returns prod_j h(k+j) * Phi(k), Phi = the recurrence applied, as a row on W_k"""
    cs = [Q(c)(fmpq_poly([parity, 2])) for c in K]
    acc = [ZP]*22; H = ONE; cache = {}
    def Ys(s):
        if s not in cache: cache[s] = [[sh(q, s) for q in r] for r in Y]
        return cache[s]
    for s in range(12, -1, -1):
        Yss = Ys(s)
        if s < 12: acc = [sum((acc[l]*Yss[FREE[l]][j] for l in range(22)), ZP) for j in range(22)]
        for i in range(25):
            m = parity+i          # a(2k+m): m odd -> b(2(k+s)+1) = row 43 at s=(m-1)/2; m even -> row 42 at s=(m-2)/2
            si, r = ((m-1)//2, 43) if m % 2 else ((m-2)//2, 42)
            if si == s: acc = [x + cs[i]*H*y for x, y in zip(acc, Yss[r])]
        H = H*sh(h, s)
    return acc
for par in (1, 2):
    assert all(v == 0 for v in operator_row(par)), ('recurrence', par)
ok('the recurrence annihilates every vector of the invariant subspace, n = 2k+1 and n = 2k+2')

# ---------- 7. poles, base case, small n ----------
def to_z(p):
    den = 1
    for c in p.coeffs(): den = den*int(c.q)//gcd(den, int(c.q))
    return fmpz_poly([int(c*den) for c in p.coeffs()])
def int_roots(zp):
    rs = []
    for f, e in zp.factor()[1]:
        if f.degree() == 1 and abs(int(f.coeffs()[1])) == 1: rs.append(-int(f.coeffs()[0])*int(f.coeffs()[1]))
    return rs
roots = sorted(set(int_roots(to_z(h))))
K0 = max(roots)+1
assert K0 <= 4, roots
ok(f'integer roots of all denominators: {roots}; everything holds for 4 <= k')
k0 = 4
U = [U0]
for _ in range(k0): U.append([padd(*[pmul(C[i][j], U[-1][j]) for j in range(3)]) for i in range(3)])
def Lam(T, a, b, e, k):
    i, j = PAIRS[e]; return bracket(pmul(pmul(U[k][i], U[k][j]), mono(T, a, b)), k+1)
V = [Lam(*m, k0) for m in MAST]
assert [Lam(*o, k0) for o in OBS] == [A[2*k0+2], A[2*k0+1]]
for i, c in enumerate(BOUND):
    Bi = [Fraction(int(Q(cs)(k0).p), int(Q(cs)(k0).q)) for cs in rel['B'][i]['E']]
    dv = Q(rel['B'][i]['D'])(k0); dv = Fraction(int(dv.p), int(dv.q))
    assert V[c] == sum(bb/dv*V[f] for bb, f in zip(Bi, FREE)), ('base relation', i)
ok(f'relations hold at k = {k0} (computed from the definition)')
ev = lambda c, n: sum(a*n**e for e, a in enumerate(c))
A = [a_formula(n) for n in range(2*k0+1+25)]
for n in range(2*k0+1):
    assert sum(ev(K[i], n)*A[n+i] for i in range(25)) == 0, n
ok(f'recurrence holds for n <= {2*k0} on the values a(0..{2*k0+24})')
print('ALL CHECKS PASSED: the recurrence holds for every n >= 0')
