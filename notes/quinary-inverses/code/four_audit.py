"""Optional second arithmetic check. Requires z3-solver.
Recheck every linear infeasibility used to force a comparison without
rounding, normalizing or eliminating any of its input rows.
"""
from functools import lru_cache
import z3
import four_cover as proof

u, v, w = z3.Ints("u v w")
solver = z3.SolverFor("QF_LIA")


@lru_cache(None)
def constraint(row):
    i, j, k, c = row
    return i*u+j*v+k*w+c >= 0


@lru_cache(None)
def recheck(domain, extra):
    rows = (*domain, extra)
    if solver.check(*map(constraint, rows)) != z3.unsat:
        raise ArithmeticError("unconfirmed exclusion", rows)


original = proof.Region.ask


def audited_ask(self, family, row):
    known = (family, row) in self.known
    result = original(self, family, row)
    if not known and any(row[:3]):
        extra = tuple(-a for a in row[:3])+(-row[3]-1,) if result else row
        recheck(self.domains[family], extra)
    return result


if __name__ == '__main__':
    print("z3", z3.get_version_string())
    proof.Region.ask = audited_ask
    proof.main()
    print("distinct infeasibilities rechecked", recheck.cache_info().misses)
