"""Symbolic case check for the exceptional residues in inverse-four.tex.

Python 3.9+ standard library. Run python3 four_cover.py. No prime search.
Every path either supplies a coefficient, reaches the final hand lemma,
or contradicts the input conditions. A failed search is a hard error.
"""
from collections import Counter
from functools import cmp_to_key, lru_cache
from itertools import product
from math import gcd


def require(ok):
    if not ok:
        raise ArithmeticError("incomplete case or invalid witness")


# A row (a,b,c,d) means ax+by+cz+d >= 0 for integer unknowns.
def opposite(row):
    a, b, c, d = row
    return -a, -b, -c, -d-1


def reduce_rows(rows):
    bounds = {}
    for a, b, c, d in rows:
        g = gcd(a, b, c)
        if g == 0:
            if d < 0:
                return None
            continue
        v = a//g, b//g, c//g
        if v not in bounds or d//g < bounds[v]:
            bounds[v] = d//g
    return tuple(sorted((*v, d) for v, d in bounds.items()))


@lru_cache(100000)
def possible(rows):
    """Only False discards a region. Exact integer Fourier-Motzkin cuts."""
    if rows is None:
        return False
    if not rows:
        return True
    pos = [t for t in rows if t[0] > 0]
    neg = [t for t in rows if t[0] < 0]
    nxt = [(b, c, 0, d) for a, b, c, d in rows if not a]
    for a, b, c, d in pos:
        for i, j, k, l in neg:
            nxt.append((a*j-i*b, a*k-i*c, 0, a*l-i*d))
    return possible(reduce_rows(nxt))


class Split(Exception):
    pass


class Region:
    def __init__(self, domains):
        self.domains = domains
        self.known = {}

    def child(self, family, row, truth):
        domains = list(self.domains)
        constraint = row if truth else opposite(row)
        domains[family] = reduce_rows((*domains[family], constraint))
        result = Region(domains)
        result.known = self.known.copy()
        result.known[family, row] = truth
        result.known[family, opposite(row)] = not truth
        return result

    def ask(self, family, row):
        if not any(row[:3]):
            return row[3] >= 0
        if (family, row) in self.known:
            return self.known[family, row]
        domain = self.domains[family]
        if not possible(reduce_rows((*domain, opposite(row)))):
            answer = True
        elif not possible(reduce_rows((*domain, row))):
            answer = False
        else:
            raise Split(family, row)
        self.known[family, row] = answer
        self.known[family, opposite(row)] = not answer
        return answer


# Form(h,a,b,c,x,y,d) denotes (h*H+a*A+b*B+c)*p + x*X+y*Y+d.
# H,A,B are integer quotients, X,Y are remainders. See the paper.
class Form(tuple):
    def __new__(cls, h=0, a=0, b=0, c=0, x=0, y=0, d=0):
        return tuple.__new__(cls, (h, a, b, c, x, y, d))

    @lru_cache(100000)
    def __add__(self, other):
        if isinstance(other, int):
            return Form(*self[:6], self[6]+other)
        return Form(*(a+b for a, b in zip(self, other)))

    __radd__ = __add__

    @lru_cache(100000)
    def __mul__(self, n):
        return Form(*(n*i for i in self))

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return (-1)*self + other


p, Q, R, S = Form(c=1), Form(h=1), Form(a=1), Form(b=1)
X, Y = Form(x=1), Form(y=1)
r, s = R+X, S+Y
SHIFTS = [t for t in product(range(4), repeat=3) if sum(t) <= 3]


class Cover:
    def __init__(self, eps, x4, y4):
        self.eps, self.x4, self.y4 = eps, x4, y4
        self.q = Q+eps
        self.a2, self.b2 = (1-x4) % 2, (1-y4) % 2
        self.parts = lru_cache(50000)(self.decompose)

    def decompose(self, v):
        # H=2h, A=2a+a2, B=2b+b2. X=4x+x4, Y=4y+y4, p=4l+eps.
        # First tuple acts on (a,b,h), second on (x,y,l).
        h, a, b, c, x, y, d = v
        return ((2*a, 2*b, 2*h, c+a*self.a2+b*self.b2),
                (4*x, 4*y, 0, d+x*self.x4+y*self.y4))

    def initial(self):
        lower = 2 if self.eps == 1 else 4
        qrows = [self.parts(t)[0] for t in (Q-lower*p, R-Q-p, S-R-p)]
        rrows = []
        for t in (X-1, Y-1, p-1-X, p-1-Y, p-(13 if self.eps == 1 else 7)):
            f, g = self.parts(t)
            rrows.append((g[0], g[1], 4*f[3], g[3]+f[3]*self.eps))
        return Region((reduce_rows(qrows), reduce_rows(rrows)))

    def ge(self, v):
        """Decide v >= 0 by reducing p*f+g to two separate linear tests."""
        f, g = self.parts(v)
        x, y, d = v[4:]
        lo = min(0, x)+min(0, y)+min(0, d//7)
        hi = max(0, x)+max(0, y)+max(0, (d+6)//7)
        # lo*p <= g <= hi*p holds throughout the region.
        ask = self.region.ask

        def at_least(k):
            return ask(0, (*f[:3], f[3]-k))

        if at_least(-lo):
            return True
        if not at_least(-hi):
            return False
        for k in range(-lo-1, -hi-1, -1):
            if at_least(k):  # now f=k
                return ask(1, (g[0], g[1], 4*k, g[3]+k*self.eps))
        raise ArithmeticError("unreachable")

    def residue(self, v):
        require(not any(v[:3]))
        return (v[3]*self.eps + v[4]*self.x4 + v[5]*self.y4 + v[6]) % 4

    def events(self, center, low, high):
        """All contributions at offsets in [low,high] from center, below 4q."""
        ge = self.ge
        require(ge(low+5*p) and ge(5*p-high) and ge(4*self.q-1-center-high))
        terms = Counter()
        for i, j, k in SHIFTS:
            start = i*Q+j*R+k*S
            off = i*self.eps+j*X+k*Y
            if not ge(center+high-start-off):
                continue
            # The p-multiple in center+n*p-start must be nonnegative.
            for n in range(-9, 6):
                if not ge(center+n*p-start):
                    continue
                w = n*p+off
                if not ge(high-w):
                    break
                if not ge(w+1-low):
                    continue
                if ge(w-low):
                    terms[w] += 1
                if ge(high-w-1):
                    terms[w+1] -= 1
        return [list((w, c) for w, c in terms.items()
                     if c and self.residue(w) == lane) for lane in range(4)]

    def ordered(self, lane):
        def cmp(a, b):
            return 1 if self.ge(a[0]-b[0]-1) else -1 if self.ge(b[0]-a[0]-1) else 0
        row = []
        for w, c in sorted(lane, key=cmp_to_key(cmp)):
            if row and self.ge(row[-1][0]-w):
                row[-1][1] += c
            else:
                row.append([w, c])
        return [(w, c) for w, c in row if c]

    def verify(self, center, start, end):
        """Recount the proposed sum directly, without the sorted event list."""
        ge = self.ge
        left, right = center+start, center+end
        require(ge(left) and ge(end-start) and ge(4*p-4+start-end))
        require(ge(4*self.q-1-left-4*p+4) and self.residue(end-start) == 0)
        require(ge(start+5*p) and ge(5*p-end))
        total = 0
        for i, j, k in SHIFTS:
            shift = i*self.q+j*r+k*s
            if not ge(right-shift):
                continue
            for bit in (0, 1):
                off = i*self.eps+j*X+k*Y+bit
                # An aligned progression has step 4p. At most one hit.
                first = -9+((self.residue(end-off)*self.eps+9) % 4)
                for n in range(first, 6, 4):
                    w = n*p+off
                    if ge(w-start) and ge(end-w) and ge(center+w-shift-bit):
                        total += 1-2*bit
        require(abs(total) >= 2)
        return True

    def block(self, center, low, high, final=False):
        ge = self.ge
        if ge(center+low-4*self.q):
            return False
        if ge(center+high-4*self.q):
            high = 4*self.q-1-center
        lanes = self.events(center, low, high)
        for j, lane in enumerate(lanes):
            previous = None
            value = 0
            for w, c in self.ordered(lane):
                if final:
                    value += c
                    if abs(value) >= 2:
                        return self.verify(center, low+j, w)
                elif abs(c) >= 2 and ge(4*self.q-4*p+3-center-w):
                    return self.verify(center, w, w)
                elif (previous is not None and value*c > 0 and
                      ge(4*p-4+previous-w) and ge(4*self.q-4*p+3-center-previous)):
                    return self.verify(center, previous, w)
                if not final:
                    previous, value = w, c
        return False

    def classify(self):
        ge, q = self.ge, self.q
        if not ge(r-q-p-1) or not ge(s-r-p-1):
            return 0
        if not ge((4*q-3*p-4 if self.eps == 1 else 3*q)-r):
            return 0
        if (ge(r-3*q) and ge(3*q-r)) or (ge(s-3*q) and ge(3*q-s)):
            return 0
        if self.eps == 1 and ge(R-3*Q-3*p) and ge(X-p+1):
            return 8
        for label, (center, low, high) in enumerate([
                (R, X-4*p, X+p-1), (R, X-2*p, X+4*p-1),
                (2*Q, -3*p, 3*p), (3*Q, -3*p, 3*p),
                (R+Q, -3*p, 4*p), (S, Y-4*p, Y+2*p),
                (4*Q, 4*self.eps-4*p, 4*self.eps-1)], 1):
            if self.block(center, low, high, label == 7):
                return label
        raise ArithmeticError("uncovered region", self.region.domains)

    def run(self):
        counts = Counter()
        pending = [self.initial()]
        while pending:
            self.region = pending.pop()
            try:
                counts[self.classify()] += 1
            except Split as split:
                for value in (True, False):
                    pending.append(self.region.child(*split.args, value))
        self.parts.cache_clear()
        return counts


def main():
    print("eps X%4 Y%4 : outside I II III IV V VI VII terminal")
    total = Counter()
    for e in (1, -1):
        subtotal = Counter()
        for m, n in product(range(4), repeat=2):
            counts = Cover(e, m, n).run()
            subtotal.update(counts)
            print(e, m, n, ":", *(counts[k] for k in range(9)), flush=True)
        print("subtotal", e, ":", *(subtotal[k] for k in range(9)), flush=True)
        total.update(subtotal)
    print("total :", *(total[k] for k in range(9)))
    print("recounted", sum(total[k] for k in range(1, 8)))


if __name__ == "__main__":
    main()
