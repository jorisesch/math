"""Checks for equal-sign-d1.md (evidence only; the proofs are in the note).

Line sum of the Cafe #649/#652 framework with step d = 1:
    S(i, j, I, y) = sum_z b[i - z l] b[j + z] F_I(y + z h),  h = l - 1,
b = coefficients of Phi_pq, F_I(u) = sum_{a <= I} b_a chi(u - a),
chi(u) = [u mod n < p] - [q <= u mod n < q + p], n = pq.

1. Theorem A (l = 1 mod p, q <= (p-1) l, l < q): the witness built in the note.
2. Theorem B (l = 0 mod p, q < l <= g - 1): (i, j) = (1, 1), I and y as in the note.
3. Obstruction scan (l = 1 mod p, 2q < l < g): no (i, j) with i, j <= g reaches |S| = 2.
"""
import numpy as np

def setup(p, q):
    n, g = p * q, (p - 1) * (q - 1)
    sg = {a * p + c * q for a in range(q + 1) for c in range(p + 1)}
    B = lambda e: 1 if (e >= 0 and e in sg) else 0
    b = np.array([B(e) - B(e - 1) for e in range(g + 1)])
    chi = np.array([(u < p) - (q <= u < q + p) for u in range(n)])
    F = np.zeros((g, n), dtype=np.int64)
    cur = np.zeros(n, dtype=np.int64)
    for I in range(g):
        cur = cur + b[I] * np.roll(chi, I)
        F[I] = cur
    return n, g, b, F, sg

def terms(b, g, l, i, j):
    return [(z, int(b[i - z * l] * b[j + z])) for z in range(-j, i // l + 1)
            if 0 <= i - z * l <= g and 0 <= j + z <= g and b[i - z * l] * b[j + z]]

def line_sum(P, l, i, j, I, y):
    n, g, b, F, _ = P
    return sum(c * F[I][(y + z * (l - 1)) % n] for z, c in terms(b, g, l, i, j))

def free_row(sg, lo, hi):
    return min(x for x in range(lo, hi + 1) if x not in sg)

def witness_A(P, p, q, l):
    n, g, b, F, sg = P
    v = lambda k: k + (k * l) // q
    for k in range(2, p):
        if v(k) in (p - 1, p):
            break
    M = p - k
    t = 0 if v(k) == p else (M * q - k * l) // p
    i = p * t
    j = next(x for x in range(max((M - 1) * q, k), M * q) if (x - 1 + M) % p == 0)
    hp = (l - 1) // p
    m1, m2 = (-k * hp) % q, (k * hp) % q
    m, y = (m1, 0) if m1 <= m2 else (m2, m2 * p)
    A = m * p
    I = free_row(sg, A - p, A - 1)
    return i, j, I, y

def witness_B(P, p, q, l):
    n, g, b, F, sg = P
    h = l - 1
    if l == q + 1:
        return 1, 1, 0, q
    return 1, 1, free_row(sg, h - p, h - 1), h

BASES = [(5, 19), (5, 29), (5, 59), (5, 89), (5, 149), (7, 13), (7, 41), (7, 83),
         (7, 139), (11, 43), (11, 109), (13, 103), (17, 67), (19, 37)]

if __name__ == "__main__":
    bad = 0
    for p, q in BASES:
        P = setup(p, q)
        n, g = P[0], P[1]
        nA = nB = 0
        for l in range(p + 1, q, p):
            if (p - 1) * l < q:
                continue
            i, j, I, y = witness_A(P, p, q, l)
            nA += 1
            if abs(line_sum(P, l, i, j, I, y)) != 2:
                bad += 1; print("A fails", p, q, l)
        for l in range(q + 1, g, p):
            i, j, I, y = witness_B(P, p, q, l)
            nB += 1
            if abs(line_sum(P, l, i, j, I, y)) != 2:
                bad += 1; print("B fails", p, q, l)
        print(f"({p},{q}): Theorem A {nA} values of l, Theorem B {nB} values of l")
    for p, q, ls in [(5, 19, [41, 46, 51, 56, 61, 66]), (7, 41, [141, 176, 211])]:
        P = setup(p, q)
        n, g, b, F, _ = P
        for l in ls:
            hit = False
            for i in range(g + 1):
                for j in range(g + 1):
                    T = terms(b, g, l, i, j)
                    if len(T) < 2:
                        continue
                    S = sum(c * np.roll(F, -z * (l - 1), axis=1) for z, c in T)
                    if (np.abs(S) == 2).any():
                        hit = True; break
                if hit:
                    break
            print(f"obstruction scan ({p},{q}) l={l}: {'witness found' if hit else 'no witness with i, j <= g'}")
            bad += hit
    print("OK" if bad == 0 else f"{bad} FAILURES")
