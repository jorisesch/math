"""Column certificates. Exact integers only. Run with Python 3.10+ and NumPy."""
from math import prod
from collections import Counter
import numpy as np


def parents(P):
    """Phi_{m*s}=Phi_m(X^s)/Phi_m(X), H_{m*s}=Phi_m H_m(X^s).
    At the final level use the periodic convolution in the two blocks.
    """
    from check_weights import poly
    m, s = prod(P[:-1]),P[-1]
    A,H = poly(P[:-1]),poly(P[:-1],True)
    M = m*s
    d = prod(v-1 for v in P)
    a,h = np.zeros(M,np.int64), np.zeros(M,np.int64)
    for j in H.nonzero()[0]:
        h[j*s:j*s+min(m,M-j*s)] += H[j]*A[:min(m,M-j*s)]
    for i in A.nonzero()[0]:
        a[i*s:i*s+min(m,M-i*s)] += A[i]*H[:min(m,M-i*s)]
    a = a.reshape(s,m).cumsum(0).ravel()
    assert a[d]==1 and not a[d+1:].any()
    assert h[M-d]==-1 and not h[M-d+1:].any()
    return a,h


def column(a,h,j,u):
    M = len(a)
    i = a.nonzero()[0]
    b = (j-u*i)%M
    pick = h[b]!=0
    i,b = i[pick],b[pick]
    z = a[i]*h[b]
    assert z.sum()==0
    C,J = -int(i@z),int(b@z)
    assert (u*C-J)%M==0
    return i,b,z,C,J


def signed(i,z,sign=1):
    widths = np.diff(i)
    jumps = sign*z
    loss = int(widths@np.maximum(0,np.maximum(-jumps[:-1],jumps[1:])))
    T = int(widths@jumps.cumsum()[:-1])
    assert T == -int(i@jumps)
    if (abs(jumps)==1).all():
        assert widths.sum()-loss == widths@((jumps[:-1]==1)&(jumps[1:]==-1))
    return T,loss


def class_two():
    P = (3,11,67,4421)
    M,D = prod(P),prod(v-1 for v in P)
    a,h = parents(P)
    # Twice C = product of (v I - line_sum_v) applied to Phi_M(-X).
    twice = a.copy()
    twice[1::2] *= -1
    for v in P:
        y = twice.reshape(v,-1)
        S = y.sum(axis=0)
        twice *= v
        y -= S
    assert not (twice%2).any()
    top = int(abs(twice).max()//2)
    j = 1534891
    i,b,z,C,J = column(a,h,j,2)
    assert C == int(twice[j]//2) == top == 5559408 < D
    assert (len(i),i.min(),i.max(),J)==(330,426676,5641274,1343985)
    U,V=int(np.ptp(i)),int(np.ptp(b))
    assert C>U and (C-U)*17>abs(J)+M-D
    ir,br,zr,Cr,Jr = column(a,h,M-D-j,-2)
    assert np.array_equal(ir,i) and np.array_equal(br,M-D-b)
    assert np.array_equal(zr,-z) and Cr==-C and Jr==J
    assert signed(i,z) == signed(ir,zr,-1) == (C,4923858)
    assert C+4923858-2*U == 54070
    walk = z.cumsum()
    hits = np.flatnonzero(walk==5)
    assert np.diff(i)[hits].sum()==255 and abs(walk).max()==5
    a0 = hits[0]
    assert (i[a0], b[a0], br[a0])==(3835295,3639132,301299)
    assert zr.cumsum()[a0]==-5
    print('rows at five, first index, two offsets =',255,i[a0],b[a0],br[a0])
    print('positive capacity, excess over twice the span after loss =',U-4923858,54070)
    print('M, D, max |C|, j =',M,D,top,j)
    print('events, first, last, span, excess =',len(i),i.min(),i.max(),U,C-U)
    print('C, J, V =',C,J,V)


def signs_only():
    P = (5,7,13,37)
    a,h = parents(P)
    i,b,z,C,J = column(a,h,65,1)
    assert np.ptp(i)==65 and signed(i,z)==(48,46) and abs(z).max()==1
    print('sign example, C, span, signed capacity =',C,65,65-46)


def short():
    P = (5,7,11,13)
    M,D = prod(P),prod(v-1 for v in P)
    t,j = 17,274
    a,h = parents(P)
    i,b,z,C,J = column(a,h,j,t)
    events = Counter()
    for v,w,y in zip(i,b,z):
        n = t*int(v)+int(w)
        assert n%M == j
        events[n] += int(y)
    support = [n for n,y in events.items() if y]
    span = (max(support)-min(support))//M
    S = (t*C-J)//M
    cap = ((t-1)*D-j)//M+1
    assert (C,J,S,span,cap)==(-2610,5680,-10,9,10)
    print('short example, j, C, J, S, occupied span, capacity =',j,C,J,S,span,cap)
    print('grouped jumps =',[events[j+i*M] for i in range(cap+1)])


if __name__ == '__main__':
    class_two()
    short()
    signs_only()
