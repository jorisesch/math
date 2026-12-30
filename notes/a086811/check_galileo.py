"""Time native Galileo on A086811(3076) and check both outputs.

Usage: python3 check_galileo.py /path/to/galileo --runs 3
Run each query in a fresh process. The timed interval includes reading the
command and writing the answer. Compilation and Python checks are excluded.
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import re
from statistics import median
from subprocess import run
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parent / "checks"
N = 3076
PI = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406286")


def scale(n):
    def prime(p):
        return all(p % k for k in range(2, isqrt(p) + 1))
    return n * prod(p + 1 for p in range(2, n + 1) if prime(p))


def recover(result, d):
    # Galileo prints the exact mean as a rational multiple of 1/pi^2.
    if result == "0":
        return 0
    m = re.fullmatch(r"(-?\d+)/\((\d+)\*pi\^2\)", result)
    if m:
        ratio = Fraction(int(m[1]), int(m[2]))
    elif (m := re.fullmatch(r"(-?\d+)/pi\^2", result)):
        ratio = Fraction(int(m[1]))
    else:
        raise ValueError(f"Unexpected exact output: {result[:120]}")
    value = ratio * d / 6
    if value.denominator != 1:
        raise ValueError("Scaling the mean did not give an integer")
    return value.numerator


def query(exe, command):
    start = perf_counter_ns()
    proc = run([exe], input=command + "\n", capture_output=True, text=True, check=True)
    elapsed = (perf_counter_ns() - start) / 1e9
    answers = [s.strip() for s in proc.stdout.splitlines()
               if s.strip() and not s.lstrip().startswith("//")]
    if len(answers) != 1 or answers[0].startswith("Error:"):
        raise ValueError(f"Unexpected Galileo output: {proc.stdout[:200]}")
    return answers[0], elapsed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("galileo", type=Path)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--save-exact", type=Path, help="save the first exact response")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    exe = args.galileo.resolve()
    version = run([exe, "--version"], text=True, capture_output=True, check=True).stdout.strip()
    print(version.split(" (")[0], flush=True)
    n, saved = (ROOT / "A086811-3076.txt").read_text().split()
    if int(n) != N or int(saved) >= 0 or len(saved[1:]) != 1307:
        raise ValueError("Unexpected reference value")
    expected = int(saved)
    d = scale(N)
    parts = (ROOT / "A086811-parts.txt").read_text().splitlines()
    if 2 * expected != sum(int(line.split()[1]) for line in parts):
        raise ValueError("Reference disagrees with the six divisor contributions")
    with localcontext() as ctx:
        ctx.prec = 60
        mean = Decimal(6 * expected) / Decimal(d) / (PI * PI)
    scan = (ROOT / "A086811-1-3076.txt").read_text().splitlines()
    for k in (1, 2, 3, 12, 35):
        result, _ = query(exe, f"cyclomean({k})")
        if recover(result, scale(k)) != int(scan[k - 1].split()[1]):
            raise ValueError(f"Small case failed at {k}")
    print("Small exact cases passed at 1, 2, 3, 12 and 35.")
    print("Reference mean:", mean)
    for cmd in (f"eval(cyclomean({N}))", f"cyclomean({N})"):
        times = []
        for i in range(1, args.runs + 1):
            result, elapsed = query(exe, cmd)
            if cmd.startswith("eval"):
                error = abs(Decimal(result) - mean)
                if not error.is_finite() or error > Decimal("1e-14"):
                    raise ValueError(f"Floating-point discrepancy: {error}")
                detail = f"{result}, absolute error {error:.4E}"
            else:
                if i == 1 and args.save_exact:
                    args.save_exact.write_text(result + "\n")
                value = recover(result, d)
                if str(value) != saved:
                    raise ValueError("Exact signed integer disagrees with the reference")
                detail = f"sign and all {len(saved) - 1} digits match"
            print(f"{cmd} run {i}: {elapsed:.6f} s, {detail}", flush=True)
            times.append(elapsed)
        print(f"{cmd} median: {median(times):.6f} s", flush=True)
    print("SHA-256 of signed decimal without newline:", sha256(saved.encode("ascii")).hexdigest())


if __name__ == "__main__":
    main()
