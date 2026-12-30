"""Independent finite checks for the four existing entries in Section 2.

Pass a directory with the three coefficient b-files. No network access is used.
"""
import argparse
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
ANC = ROOT / "checks"


def read_table(folder, number, offset):
    data = []
    for line in (folder / f"b{number}.txt").read_text().splitlines():
        row = line.partition("#")[0].strip()
        if row:
            i, value = map(int, row.split())
            assert i == offset + len(data)
            data.append(value)
    return data


def check_means():
    head, *data = (ANC / "intervals.txt").read_text().splitlines()
    scale = 2**66
    assert head == f"scale {scale}" and len(data) == 5040
    rows = [None] + [list(map(int, s.split())) for s in data]
    for i, row in enumerate(rows[1:], 1):
        n, a, b, c, d = row
        assert i == n and a <= b and c <= d
    assert all(2*r[2] <= scale for r in rows[1:5040])
    assert 2*rows[5040][1] > scale
    assert all(r[1] > 0 for r in rows[2:3076]) and rows[3076][2] < 0
    assert rows[2836][1] > 0 > rows[2836][4]
    assert rows[3004][1] > 0 > rows[3004][4]
    tex = (ROOT / "two-sided.tex").read_text()
    bounds = {int(n): (Fraction(lo), Fraction(hi)) for lo, n, hi in
              re.findall(r"(-?\d+\.\d+)&<e_\{(\d+)\}<(-?\d+\.\d+)", tex)}
    assert bounds.keys() == {3076, 5040}
    records = (ANC / "witnesses.txt").read_text().splitlines()
    assert [int(row.split()[0]) for row in records] == [3076, 5040]
    for record in records:
        degree, raw, integer = record.split()
        n = int(degree)
        a, b = map(int, re.fullmatch(r"(-?\d+)/\((\d+)\*pi\^2\)", raw).groups())
        primes = (p for p in range(2, n+1)
                  if all(p % d for d in range(2, isqrt(p)+1)))
        D = n * prod(p+1 for p in primes)
        assert Fraction(a, 6*b) == Fraction(int(integer), D)
        lo, hi = bounds[n]
        assert lo < Fraction(int(integer), D) < hi
        assert rows[n][1]*D <= int(integer)*scale <= rows[n][2]*D
        assert (n == 3076 and int(integer) < 0) or (n == 5040 and 2*int(integer) > D)
    print("A086811  Exact witnesses verify both printed bounds. First crossings verified.")
    # Check every displayed decimal in the source, using both interval endpoints.
    table = tex.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    pi_lo = Fraction("3.14159265358979323846264338327950288")
    pi_hi = pi_lo + Fraction(1, 10**35)
    seen = []
    for line in table.strip().splitlines():
        cells = re.findall(r"\$\s*(-?[\d.]+)\$", line)
        n = int(cells[0])
        seen.append(n)
        _, a, b, c, d = rows[n]
        means = [Fraction(v, scale) for v in (a, b)]
        ordinary = [6*y/pi**2 for y in means for pi in (pi_lo, pi_hi)]
        squarefree = [Fraction(v, scale) for v in (c, d)]
        assert len(cells) == 4
        for cell, interval in zip(cells[1:], (means, ordinary, squarefree)):
            assert all(abs(x - Fraction(cell)) < Fraction(1, 2*10**8) for x in interval)
    assert seen == [2836, 3004, 3076, 4920, 4996, 5040]
    print("Section 2  All 18 printed means checked against the saved enclosures.")


def check_tables(folder):
    forward = read_table(folder, "013595", 0)
    reversed_rows = read_table(folder, "013596", 0)
    column = [0] + read_table(folder, "086823", 1)
    size = min(len(forward), len(reversed_rows))
    assert size >= 10001 and len(column) >= 65540
    assert forward[:4] == [0, 1, -1, 1] and reversed_rows[:4] == [1, 0, 1, -1]
    assert forward[4:size] == reversed_rows[4:size]
    mu = [0, 1] + [0]*(len(column)-2)
    for d in range(1, len(mu)):
        for n in range(2*d, len(mu), d):
            mu[n] -= mu[d]
    index = 2
    order = 1
    while index < len(reversed_rows):
        degree = sum(mu[d] * (order//d) for d in range(1, order+1) if order % d == 0)
        row = reversed_rows[index:index+degree+1]
        if len(row) < degree+1:
            break
        assert order == 1 or row == row[::-1]
        assert row[1] == -mu[order]
        assert (row[2] if degree >= 2 else 0) == column[order]
        index += len(row)
        order += 1
    assert order >= 386
    print(f"A013595/A013596  Equal at indices 4..{size-1}. Checked rows 1..{order-1}.")
    Q, F, total = [0], [0], 0
    for n, a in enumerate(column[1:], 1):
        Q.append(Q[-1] + (n % 2) * mu[n]**2)
        F.append(F[-1] + (n % 2) * (mu[n] == -1))
        assert a == (mu[n]**2 - mu[n])//2 - (mu[n//2] if n % 2 == 0 else 0)
        total += a
        assert total == Q[n//4] + 2*(F[n//2]-F[n//4]) + F[n]-F[n//2]
        assert (total == 0 if n < 3 else total > 0)
        if n >= 6:
            assert total >= Q[n//4] + 3
        if n == 6:
            assert total == Q[n//4] + 3
    print(f"A086823  Exact identity and lower bounds verified through {n}. Sum = {total}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?")
    args = parser.parse_args()
    check_means()
    if args.folder:
        check_tables(args.folder)
