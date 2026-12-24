"""Exact integer checks for the grouping theorem. Python 3.9+, no dependencies."""
from collections import Counter
from itertools import product
from math import gcd, prod

from check import direct, prime


def coefficients(base, length, inverse=False):
    """Truncated divisor product for Phi or (1-X^M)/Phi. Requires length <= M."""
    assert length <= prod(base)
    out = [1] + [0] * (length - 1)
    for bits in product((0, 1), repeat=len(base)):
        d = prod(x for x, b in zip(base, bits) if b)
        if (len(base) - sum(bits) + inverse) % 2:
            for j in range(d, length):
                out[j] += out[j-d]
        else:
            for j in range(length-1, d-1, -1):
                out[j] -= out[j-d]
    return out


def count(base):
    assert all(map(prime, base)) and sorted(set(base)) == list(base)
    M = prod(base)
    D = prod(x-1 for x in base)
    E = M-D
    A = coefficients(base, D+1)
    H = coefficients(base, M, True)
    assert H[E] == -1 and not any(H[E+1:])
    print(f"Base {base}   M={M}   D={D}   E={E}")
    large = [v for v in range(1, (M+1)//2) if gcd(v, M) == 1]
    small = [t for t in range(base[-1]+1, E+1) if prime(t)]
    assert 2*len(large) == D
    print(f"Opposite pairs above E: {len(large)}. Individual primes through E: {len(small)}.")
    support = [(i, h) for i, h in enumerate(H) if h]
    bad = next((x for x, y in enumerate(H) if abs(y) > 1), None)
    # A single violation in row zero excludes every prime larger than its offset.
    if bad is not None:
        print(f"H[{bad}]={H[bad]}. All pairs fail in row 0.")
        left = [t for t in small if t <= bad]
        print(f"Small primes failing in row 0: {len(small)-len(left)}.")
        large, small = [], left
    else:
        # At fixed z = x+kv, accumulate row k in place. Between nonzero
        # updates the value is constant. Check each change immediately.
        nz = [(i, a) for i, a in enumerate(A) if a]

        def passes(v):
            data = [0]*M
            for k, a in nz:
                for x, h in support:
                    z = (x+k*v) % M
                    data[z] += a*h
                    if abs(data[z]) > 1:
                        return False
            return True

        large = [v for v in large if passes(v)]
    print(f"Surviving opposite pairs (smaller representative): {large}")
    if len(base) == 4:
        print(f"Individual primes after row 0: {small}")
    failures, survivors = Counter(), []
    for t in small:
        # Sparse ordinary series A(X^t) H(X) / (1-X^M). Only coefficients
        # through the current row have received all their contributions.
        acc = {}
        stop = D*(t-1)//2 + 1  # reciprocity
        for k in range((stop-1)//t+1):
            # Store a cyclic sum at index i mod M. Each added term repeats
            # with period M from the degree jt where it first enters.
            if A[k]:
                for x, h in support:
                    z = (k*t+x) % M
                    acc[z] = acc.get(z, 0) + A[k]*h
            i = next((i for i in range(k*t, min((k+1)*t, stop))
                      if abs(acc.get(i % M, 0)) > 1), None)
            if i is not None:
                value = acc[i % M]
                assert value == sum(A[j]*H[(i-j*t) % M] for j in range(k+1))
                if len(base) == 4:
                    assert value == direct((*base, t), i)
                    print(f"  t={t}   first failure degree={i}   value={value}")
                failures[k] += 1
                break
        else:
            survivors.append(t)
    print("Small primes failing after row 0, grouped by first row:", sorted(failures.items()))
    print("Surviving small primes:", survivors)
    return large, survivors


if __name__ == "__main__":
    assert __debug__
    assert count((5, 11, 37, 53)) == ([], [])
    print()
    # A genuine flat four-prime case provides a positive control.
    assert count((5, 19, 191)) == ([1], [])
