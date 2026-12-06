"""Verify the mixed-sign quartic crossing for restarted Hermitian GMRES and MINRES.

Run python -B check_mixed_hopf.py from this directory. Python standard library.
Arithmetic for every pass/fail test uses integers and rational intervals.
"""
from fractions import Fraction as Q
from math import prod

SCALE = 2**180


def lower(x):
    return Q((x * SCALE).__floor__(), SCALE)


def upper(x):
    return Q((x * SCALE).__ceil__(), SCALE)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = lower(Q(lo))
        self.hi = upper(Q(hi if hi is not None else lo))
        if self.lo > self.hi:
            raise ValueError("reversed endpoints")

    @property
    def mid(self):
        return (self.lo + self.hi) / 2

    def __add__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        ends = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval meets zero")
        return Interval(1/self.hi, 1/self.lo)

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        return self * interval(other).reciprocal()

    def __rtruediv__(self, other):
        return other * self.reciprocal()

    def inside(self, a, b):
        return Q(a) < self.lo <= self.hi < Q(b)


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


class Jet:
    """An enclosure of a function and its first partials in a and q."""

    def __init__(self, v, da=0, dq=0):
        self.v, self.da, self.dq = map(interval, (v, da, dq))

    def __add__(self, other):
        other = jet(other)
        return Jet(self.v + other.v, self.da + other.da, self.dq + other.dq)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.da, -self.dq)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = jet(other)
        return Jet(self.v*other.v, self.da*other.v + self.v*other.da,
                   self.dq*other.v + self.v*other.dq)

    __rmul__ = __mul__

    def reciprocal(self):
        inv = self.v.reciprocal()
        return Jet(inv, -self.da*inv*inv, -self.dq*inv*inv)

    def __truediv__(self, other):
        return self * jet(other).reciprocal()

    def __rtruediv__(self, other):
        return other * self.reciprocal()


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def poly(roots, t):
    return prod(t-r for r in roots)


def log_derivative(roots, t):
    return sum(1/(t-r) for r in roots)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


FIXED = list(map(Q, ["-3.8", "-2.3", "-1.85", "-0.34", "0.67", "1.5", "2.2"]))
P_INDICES = (0, 3, 5, 6)
CORE = (0, 2, 3, 4, 5, 7)
EXTERNAL = (2, 5)


def level_nodes(q, level):
    """Eight disjoint brackets, endpoint signs, simple roots and their q-derivatives."""
    roots = FIXED + [q.mid]
    fences = [Q(-5)] + [(x+y)/2 for x, y in zip(roots, roots[1:])] + [Q(5)]
    nodes = []
    for left, right in zip(fences, fences[1:]):
        fl = poly(roots, left)-level
        require(fl*(poly(roots, right)-level) < 0, "missing bracket at centre")
        lo, hi = left, right
        for _ in range(145):
            mid = (lo+hi)/2
            if fl*(poly(roots, mid)-level) <= 0:
                hi = mid
            else:
                lo = mid
        rad = 2*(q.hi-q.lo) + Q(1, 2**142)
        lo, hi = lo-rad, hi+rad
        require(left < lo < hi < right, "overlapping root brackets")
        def value(t):
            return poly(FIXED, t)*(t-q)-level
        vl, vr = value(lo), value(hi)
        require(vl.hi < 0 < vr.lo or vr.hi < 0 < vl.lo, "root not enclosed for all q")
        node = Interval(lo, hi)
        # For F(t,q)=prod(t-r_i)(t-q), dr/dq=prod(t-r_i)/F_t.
        first = poly(FIXED, node)
        slope = first + (node-q)*sum(poly(FIXED[:i]+FIXED[i+1:], node)
                                     for i in range(len(FIXED)))
        nodes.append(Jet(node, 0, first/slope))
    return nodes


def equations(a_box, q_box):
    a, q = Jet(a_box, da=1), Jet(q_box, dq=1)
    phase_roots = [jet(r) for r in FIXED] + [q]
    p = [phase_roots[i] for i in P_INDICES]
    r = [x for i, x in enumerate(phase_roots) if i not in P_INDICES]
    positive = level_nodes(q.v, 1)
    negative = level_nodes(q.v, -1)
    core = [positive[i] for i in CORE]
    gs = [negative[i] for i in EXTERNAL]

    def x_column(g, t, diagonal=False):
        pg, rg = poly(p, g), poly(r, g)
        if diagonal:
            divided = log_derivative(p, g) - log_derivative(r, g)
        else:
            divided = (pg/poly(p,t) - rg/poly(r,t))/(g-t)
        return 4*pg*poly(core,t)*divided

    m = [[x_column(g, h, i == j) for j,g in enumerate(gs)] for i,h in enumerate(gs)]
    det = m[0][0]*m[1][1] - m[0][1]*m[1][0]
    c = [((gs[0]-a)*m[1][1] - (gs[1]-a)*m[0][1])/det,
         ((gs[1]-a)*m[0][0] - (gs[0]-a)*m[1][0])/det]
    x = [x_column(g, a) for g in gs]
    xp = []
    for g, xg in zip(gs, x):
        pg, rg = poly(p,g), poly(r,g)
        change = -pg/poly(p,a)*log_derivative(p,a) + rg/poly(r,a)*log_derivative(r,a)
        xp.append(xg*(log_derivative(core,a)+1/(g-a)) + 4*pg*poly(core,a)*change/(g-a))
    f = sum(u*v for u,v in zip(x,c))
    t = sum(u*v for u,v in zip(xp,c))
    j = [[2*t, 2*x[0]*c[0], 2*x[1]*c[1]]]
    for i, g in enumerate(gs):
        j.append([2*(1-t)/(g-a)] + [2*(m[i][k]-x[k])*c[k]/(g-a) for k in range(2)])
    tau = sum(j[i][i] for i in range(3)) - 2
    k = sum(j[i][i]*j[h][h]-j[i][h]*j[h][i]
            for i in range(3) for h in range(i+1,3)) - 2*tau
    disc = tau*tau - 4*k
    hopf = tau/2 - disc/4
    # Check the signs relative to the pivot zero, in both phases.
    for i, node in enumerate(core):
        den = poly(core[:i]+core[i+1:], node)
        for phase in (p, r):
            mass = (node-a)*poly(phase,node)/den
            require((mass.v*node.v).hi < 0, "core sign mismatch")
    for g, mass in zip(gs,c):
        require((g.v*mass.v).hi < 0, "external sign mismatch")
    return [f,hopf], (tau.v, disc.v, c[0].v, c[1].v)


def check():
    centre = list(map(Q, ["13.569991992795430612331174557944",
                          "3.854467231771937956458402849651"]))
    y = [list(map(Q, row)) for row in (("-5.46804170","-3.25506354"),
                                        ("-0.35850033","-0.23310253"))]
    require(y[0][0]*y[1][1] != y[0][1]*y[1][0], "singular preconditioner")
    radius = Q("1e-23")
    box = [Interval(x-radius, x+radius) for x in centre]
    values, info = equations(*box)
    at_centre, _ = equations(*(Interval(x) for x in centre))
    jac = [[f.da,f.dq] for f in values]
    for i in range(2):
        drift = -sum(y[i][j]*at_centre[j].v for j in range(2))
        bound = Q(0)
        for k in range(2):
            defect = int(i==k)-sum(y[i][j]*jac[j][k] for j in range(2))
            bound += max(abs(defect.lo),abs(defect.hi))
        require(bound < Q("1e-4"), "fixed point map is not a contraction")
        require(max(abs(drift.lo),abs(drift.hi)) < Q("1e-26"), "centre displacement too large")
        require(max(abs(drift.lo),abs(drift.hi))+radius*bound < radius,
                "fixed point map does not preserve the box interior")
    f, hopf = values
    branch_derivative = hopf.dq-hopf.da*f.dq/f.da
    bounds = [("a",box[0],"13.56999","13.57000"), ("q",box[1],"3.85446","3.85448"),
              ("tau",info[0],"-13.81","-13.80"), ("discriminant",info[1],"-27.62","-27.60"),
              ("c_minus",info[2],"0.00107","0.00108"), ("c_plus",info[3],"-1.24","-1.23"),
              ("Hopf derivative along branch",branch_derivative,"-5","-3")]
    for name, enclosure, lo, hi in bounds:
        require(enclosure.inside(lo,hi), f"failed bound for {name}")
        print(f"{lo} < {name} < {hi}")
    print("Verified a unique transverse crossing in the contraction box and both phase signs.")


if __name__ == "__main__":
    check()

