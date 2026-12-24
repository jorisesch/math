#!/usr/bin/env python3
"""How far the column reduction behind 7/30 can go.

For odd primes p < q this evaluates the right side of the reduction theorem of
notes/seven-thirty (Theorem "reduction"),

    2 A(pqrs) <= p * max_b ( u J(b, a) + (p - u) J(p - b, q - a) ),

exactly, with the best admissible selection in every J (the positions with the
largest deficits), and prints its maximum over B, d and b divided by 2 p^3 q.
No choice of selections can give a smaller constant than the value printed.

    python3 reduction_limit.py            # p = 3 .. 61, the first 25 primes q > p each
"""
import sys


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def A(p, q, t):
    return (q * max(0, (p - 1) // 2 - t) + (p + 1) // 2) // p


def J(p, q, B, d, b, W):
    L = max(b, B)
    h = abs(b - B)
    M = min(L, p - B)
    H = max(h, abs(p - b - B))
    C1 = min(2 * M, p - d + 2 * h)
    C0 = min(2 * d, p - d + 2 * H)

    def cnt(w):
        return sum(A(p, q, lam - 1 - w) for lam in (b, B) if w < lam)

    deficits = sorted((max(0, W - cnt(w)) for w in range(L)), reverse=True)
    return min(W * max(C0, C1), W * (L + M) - sum(deficits[: L + M - C0]))


def limit(p, q):
    u = pow(q, -1, p)
    a = (p * q + 1 - u * q) // p
    best = (0, 0, 0, 0)
    for B in range(1, p // 2 + 1):
        for d in range(1, B + 1):
            for b in (u, p - u):
                v = p * (u * J(p, q, B, d, b, a) + (p - u) * J(p, q, B, d, p - b, q - a))
                best = max(best, (v, B, d, b))
    v, B, d, b = best
    return v / (2 * p**3 * q), B, d, b


if __name__ == "__main__":
    ps = [int(x) for x in sys.argv[1:]] or [3, 5, 7, 11, 13, 17, 23, 31, 41, 61]
    print(" p    q   max/(p^3 q)   B   d   b")
    for p in ps:
        qs = [q for q in range(p + 2, 100 * p, 2) if is_prime(q)][:25]
        v, q, B, d, b = max((limit(p, q)[0], q) + limit(p, q)[1:] for q in qs)
        print(f"{p:2d} {q:4d}   {v:.4f}      {B:3d} {d:3d} {b:3d}")
