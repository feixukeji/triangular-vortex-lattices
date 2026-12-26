"""Common radial Fourier interpolation algebra. All real numbers are Arb balls."""

from math import comb, factorial
from flint import arb, acb, arb_mat, acb_mat, arb_poly, fmpz_poly, ctx
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
ctx.prec = 192
ctx.threads = 1
R = (0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31)
CORE = R[1:11]
P = 36
PI = arb.pi()
H = arb("0.54")
H0 = arb("0.34")
B2 = arb(3) / 4
B = B2.sqrt()
Z = PI / P
I = acb(0, 1)
QUAD = 56
GAP = arb("0.69")
AMP = arb("3.4")
RATE = arb(14)
MASS = arb(120)
MOMENT = arb(320)
DECAY = PI * (1 / B - H0)
TAIL_CURV = (MOMENT + MASS * AMP * RATE**2) / 2


def check(condition, label):
    if not condition:
        raise ValueError(label)


def up(x):
    return x.abs_upper()


def norm(x):
    return up(sum((up(v) for v in x), arb(0)))


def jet_nodes(end):
    return [n for n in range(1, end + 1) if n % P in R]


def factor(n):
    v = acb(-arb(n) / 18).exp_pi_i()
    return {-1: -v.conjugate(), 0: acb(2), 1: -v}


def product(exclude=None):
    coeff = {0: acb(1)}
    for n in R:
        if n == exclude:
            continue
        res = {}
        for i, x in coeff.items():
            for j, y in factor(n).items():
                res[i + j] = res.get(i + j, acb(0)) + x * y
        coeff = res
    return coeff


BASE = product()
FREQUENCIES = [arb(k) / 18 for k in range(1, len(R) + 1)]
FCOEF = [2 * BASE[k] for k in range(1, len(R) + 1)]


def node_data(n):
    w, d = 4 * Z**2, arb(0)
    for j in R:
        if j != n % P:
            z = Z * (n % P - j)
            w *= (2 * z.sin()) ** 2
            d += 2 * Z * z.cot()
    return w, d


NODE = {r: node_data(r) for r in R}


def transform_rate(z):
    return 1 / (B * z), -PI * (1 / (B2 * z) - H0)


def terms(coef, width, zero_rate=False):
    out = []
    for k, c in sorted(coef.items()):
        if k < 0:
            continue
        y = arb(k) / 18
        if k:
            c *= 2
        m, a = transform_rate(width - I * y)
        d = acb(0, PI * y) if zero_rate else acb(-PI * (width - H0), PI * y)
        out += [(c, d), (-c * m, a)]
    return out


BASE_TERMS = terms(BASE, H0, True)
CORE_TERMS = []
for n in CORE:
    q = product(n)
    first = {k: 4 * Z**2 * v for k, v in q.items()}
    alpha = -I * Z * acb(-arb(n) / 18).exp_pi_i()
    second = {
        k: alpha * q.get(k - 1, 0) + alpha.conjugate() * q.get(k + 1, 0) for k in BASE
    }
    CORE_TERMS += [terms(first, H), terms(second, H)]


class Poles:
    def __init__(self, pole_nodes, end, subdivisions=2, quad=QUAD):
        self.nodes = pole_nodes
        tau = FREQUENCIES[-1]
        divisor = arb(18 * subdivisions)
        self.error_R = 1 / divisor
        self.end = end
        disk_u = (H0 - self.error_R, H0 + self.error_R)
        disk_y = tau + self.error_R
        check(
            all(u / (B2 * (u * u + disk_y**2)) > H0 for u in disk_u),
            "quadrature disk decay",
        )
        self.disk_direct = up(PI * disk_y)
        self.disk_lam = up(1 / (B * disk_u[0]))
        self.disk_dual = up(PI * (1 / (B2 * disk_u[0]) + H0))
        self.amp = norm(FCOEF) * (PI + PI**2 * (tau + self.error_R))
        self.radius_growth = PI * self.error_R * max(pole_nodes)
        self.qerr_dual = (
            4 * tau * self.amp * self.radius_growth.exp() * arb(4) ** (-quad)
        )
        self.qerr_direct = self.qerr_dual * (PI * self.error_R * end).exp()
        xs = [arb.legendre_p_root(quad, j, weight=True) for j in range(quad)]
        self.rates = []
        matrix_rows = []
        weighted = [
            [c * (I * PI * f * n).exp() for c, f in zip(FCOEF, FREQUENCIES)]
            for n in self.nodes
        ]
        suffixes = []
        for coef in weighted:
            suffixes.append(
                [
                    (
                        sum(coef[k:]),
                        sum(v * f for v, f in zip(coef[k:], FREQUENCIES[k:])),
                    )
                    for k in range(len(R))
                ]
            )
        for j in range(subdivisions * len(R)):
            y0 = arb(j) / divisor
            rows = [s[j // subdivisions] for s in suffixes]
            for x, weight in xs:
                y = y0 + (x + 1) / (2 * divisor)
                w = weight / (2 * divisor)
                row = []
                for n, (a0, a1) in zip(self.nodes, rows):
                    ph = w * (-I * PI * y * n).exp()
                    row.extend((-(PI**2) * (a1 - y * a0) * ph, I * PI * a0 * ph))
                lam, rate = transform_rate(H0 - I * y)
                matrix_rows.append(row)
                self.rates.append((I * PI * y, lam, rate))
        self.weights = acb_mat(matrix_rows)

    def error(self, order, dual_only=False):
        return up(
            self.qerr_dual * self.disk_lam * self.disk_dual**order
            + (0 if dual_only else self.qerr_direct * self.disk_direct**order)
        )

    def transformed_rows(self, nodes):
        ev = []
        for n in nodes:
            row = [-lam * (a * n).exp() for _, lam, a in self.rates]
            ev.append(row)
            ev.append([z * a for z, (_, _, a) in zip(row, self.rates)])
        val = acb_mat(ev) * self.weights
        return [
            [
                val[j, k].real + arb(0, self.error(j % 2, True))
                for k in range(val.ncols())
            ]
            for j in range(val.nrows())
        ]


def evaluate(exps, n, order):
    return sum((c * a**order * (a * n).exp()).real for c, a in exps)


def majorant(exps, s, order):
    return sum(up(c) * up(a) ** order * (a.real * s).exp() for c, a in exps)


def remote_exp(exps, n):
    total = arb(0)
    for c, a in exps:
        r = a.real
        check(r < 0, "remote exponential rate")
        total += up(c) * (up(a) + 4) * (r * n).exp() / (1 - r.exp())
    return 7 * total


def remote_pole(n):
    v = (-GAP * n).exp()
    return 7 * MASS * AMP * (RATE + 4) * v / (1 - (-GAP).exp())


def scalar_checks():
    check(
        {(i * i + i * j + j * j) % P for i in range(P) for j in range(P)} <= set(R),
        "coverage",
    )
    early_shells = {
        i * i + i * j + j * j for i in range(-10, 11) for j in range(-10, 11)
    }
    check(set(jet_nodes(39)) <= early_shells, "first false shell")
    epsilon = arb("0.001")
    mass = 28 * epsilon * (-arb(40)).exp() / (1 - (-arb(1)).exp())
    loss = 2 * mass * 1380000 * 40145
    check(
        loss < arb("3e-8")
        and B2 * (arb("8e-7") - loss) > arb("5e-7")
        and B2 * epsilon * (-arb(3)).exp() / 9 > arb("5e-7"),
        "true-shell loss",
    )
    check(TAIL_CURV < 40145, "pole curvature")
    check(
        all(w > arb(1) / 7 and up(d) < 3 for w, d in NODE.values()), "jet denominator"
    )
    check(1 / (B * H0) < AMP and PI * (1 / (B2 * H0) + H0) < RATE, "pole multiplier")
    check(PI * (H0 / (B2 * (H0**2 + FREQUENCIES[-1] ** 2)) - H0) > GAP, "pole rate")
    for j in (1, 2):
        check(
            sum(up(c) * (PI * y) ** j for c, y in zip(FCOEF, FREQUENCIES)) / j < MASS,
            "pole mass",
        )
        check(
            sum(up(c) * (PI * y) ** (j + 2) for c, y in zip(FCOEF, FREQUENCIES)) / j
            < MOMENT,
            "pole curvature",
        )
    for n, m in zip(R, R[1:] + (P,)):
        x = arb(n + m) / 2
        prod = arb(1)
        for j in R:
            prod *= (2 * (Z * (x - j)).sin()) ** 2
        check(prod > arb(".05") * (x - n) ** 2, "periodic midpoint")
    check(all(w > arb(".05") for w, _ in NODE.values()), "periodic removable endpoint")


def min_interval(fn, left, right, target, depth=0):
    mid = (left + right) / 2
    rad = (right - left) / 2
    value = fn(arb(mid, rad))
    if value > target:
        return value.lower()
    check(depth < 27, f"interval lower bound on [{left}, {right}]: {value}")
    return min(
        min_interval(fn, left, mid, target, depth + 1),
        min_interval(fn, mid, right, target, depth + 1),
    )


NODES = jet_nodes(86)
FAR = 88
assert FAR == jet_nodes(90)[len(NODES)]
ORIGIN_TERMS = terms({k: 4 * Z**2 * v for k, v in product(0).items()}, H)
LPOL = arb_poly([(-2 * PI / B) ** i * comb(10, i) / factorial(i) for i in range(11)])
PLOW = [arb(j) / 10000 for j in (1825, 680, 240, 120)]
EXTRA = {"+": [162, 163, 399, 1180, 1190], "-": [350, 736, 800, 3950]}
ZERO = arb(0)
ONE = arb(1)


def parity(ts, sg):
    return [(c if j % 2 == 0 else -sg * c, a) for j, (c, a) in enumerate(ts)]


def jet(n):
    w, d = NODE[n % P]
    f = PI * (H - H0) if n in CORE else ZERO
    return (n * f).exp() / w, f - d


class System:
    def __init__(self):
        scalar_checks()
        self.poles = Poles([0] + NODES[len(CORE) :], NODES[-1])
        self.trans = self.poles.transformed_rows(NODES)
        self.blocks = {}
        for sg in (-1, 1):
            self.blocks[sg] = self.assemble(sg)

    def assemble(self, sg):
        cols = [parity(ts, sg) for ts in CORE_TERMS]
        rows = []
        coupling = ZERO
        for i, n in enumerate(NODES):
            k, l = jet(n)
            v, d = [
                [evaluate(ts, n, j) for ts in cols]
                + [-sg * x for x in self.trans[2 * i + j][2:]]
                for j in range(2)
            ]
            a = [k * x for x in v]
            b = [k * (y + l * x) for x, y in zip(v, d)]
            if n not in CORE:
                a[2 * i] += 1
                b[2 * i + 1] += 1
            rows.extend([a, b])
            coupling += k * MASS * AMP * (1 + RATE + up(l)) * (-GAP * n).exp()
        inv = arb_mat(rows).inv()
        invnorm = max(
            norm(inv[i, j] for i in range(len(rows))) for j in range(len(rows))
        )
        e = remote_pole(FAR)
        c = max(up(e), *(up(remote_exp(ts, FAR)) for ts in cols))
        schur = e + c * invnorm * coupling
        check(schur < arb("1e-12") and invnorm < 20, "Schur")
        right = invnorm + (1 + invnorm * coupling) * (1 + c * invnorm) / (1 - schur)
        check(right < (424000 if sg < 0 else 1380000), "right inverse")
        for j in (0, 2):
            check(
                all(
                    majorant(ts, ZERO, j) / (1 if j == 0 else 2) < 40145 for ts in cols
                ),
                "core",
            )
        print("parity", sg, "inverse", right.str(7), "Schur", schur.str(6), flush=True)
        return inv, cols, invnorm * coupling, schur

    def column(self, i, j, sg):
        # free columns: P, two origin poles, -L10 G, periodic double at zero
        n = NODES[i]
        return [
            evaluate(parity(BASE_TERMS, sg), n, j),
            *[-sg * x for x in self.trans[2 * i + j][:2]],
            -lag(n, j),
            evaluate(parity(ORIGIN_TERMS, sg), n, j),
        ]

    def solve(self, sg, target, free):
        rhs = []
        for i, n in enumerate(NODES):
            k, l = jet(n)
            u, v = [
                target[2 * i + j] + arb_mat([self.column(i, j, sg)]) * free
                for j in range(2)
            ]
            rhs.extend([(-k * u).entries(), (-k * (v + l * u)).entries()])
        return self.blocks[sg][0] * arb_mat(rhs)


def lag(t, j):
    return (LPOL(t) if not j else LPOL.derivative()(t) - DECAY * LPOL(t)) * (
        -DECAY * t
    ).exp()


def exactdiv(num, den):
    q, r = divmod(num, den)
    assert not r
    return q


class Target:
    # (C(s)+(1+z) R(t)/(t+z))*amp*exp(-decay*t)
    def __init__(self, kind, K=1):
        self.kind = kind
        self.K = K
        A = fmpz_poly([1, 1])
        z = fmpz_poly([0, 1])
        self.decay = PI * (K / B - H0)
        D = A**3
        for n in NODES:
            D *= (n + z) ** 2
        for n in EXTRA.get(kind, []):
            D *= n + 100 * z
        self.D = D
        self.w = list(map(arb, D.coeffs()))
        self.size = len(self.w)
        self.amp = ONE
        self.rat = arb_poly([0, 1])
        self.c = [ZERO] * self.size
        self.s = [arb(x) / w for x, w in zip((exactdiv(D, A) * z).coeffs(), self.w)]
        if K == 1:
            if kind == "+":
                self.rat = arb_poly([1, -2, 1])
                for i, p in enumerate(PLOW):
                    row = exactdiv(D, A**i) * z**i
                    self.c = [
                        c - p * arb(row[j]) / w
                        for j, (c, w) in enumerate(zip(self.c, self.w))
                    ]
            else:
                assert kind == "-"
        else:
            assert K in (3, 4, 7)
            # Scaled by the slope at the first shell.
            if kind == "upper":
                self.rat = arb_poly([1, -1])
                self.c = [ONE / 4] * self.size
                self.amp = NODE[1][0] * self.decay.exp() / (self.decay / 4 + 1)
            else:
                assert kind == "lower"
                self.c = [ONE / 20] * self.size
                self.amp = NODE[1][0] * self.decay.exp() / (self.decay * 21 / 20)
        self.jets = [arb_mat([v]) for n in NODES for v in self.rows(n)]

    def rows(self, n, d=1):
        # n/d is either a jet node or an additional calibration point.
        x = arb(n) / d
        z = fmpz_poly([0, 1])
        p = exactdiv(self.D * (1 + z) * d, n + d * z)
        g = self.amp * (-self.decay * x).exp()
        R = self.rat(x)
        val = [
            g * (c + R * arb(p[j]) / w) for j, (w, c) in enumerate(zip(self.w, self.c))
        ]
        yield val
        if d == 1:
            dp = exactdiv(p, n + z)
            yield [
                g * (self.rat.derivative()(x) * arb(p[j]) - R * arb(dp[j])) / w
                - self.decay * v
                for j, (w, v) in enumerate(zip(self.w, val))
            ]

    def free_multi(self):
        scale = (
            [ONE] * self.size
            if self.kind == "upper"
            else [1 - 20 * s / (21 * self.decay) for s in self.s]
        )
        for sg in (1, -1):
            yield (
                sg,
                arb_mat(
                    [
                        [(arb(".006") - sg * arb(".006")) * s for s in scale],
                        *[[ZERO] * self.size] * 3,
                        [arb("-.44") * (1 + sg) * s for s in scale],
                    ]
                ),
            )


class Large:
    # All K>=9. First jet normalized to Q1*(u,-1), 0<=u<=1/30.
    size = 2
    K = 9
    kind = "large"
    amp = ONE

    def __init__(self):
        w = NODE[1][0]
        d = arb(31)
        assert PI * (9 / B - H0) > d and w < ONE / 3
        assert (d / 4).exp() / (21 * (d + 4)) > 3
        assert (5 * d * d / 16 - 3 * d / 2 - 2) / (d + 4) > 5
        assert (d * d / (2 + arb(".08") * d) - d - 1) / (d + 4) > 5
        assert 4 * w * (-d / 4 - 1).exp() / (d * (d + 4)) < arb("1e-6")
        # For x=t-1>=1, max through order 2 <= 100*D*x*exp(-D*x).
        assert 100 * d * (-d).exp() < arb("2e-10")
        q = (-d + 1).exp()
        jets = 42 * 100 * d * ONE.exp() * q**2 * (2 / (1 - q) + q / (1 - q) ** 2)
        assert jets * 1380000 * 40145 < arb("1e-8")
        print("large-K remote jet correction", jets * 1380000 * 40145)
        self.jets = [arb_mat([[ZERO, w / 30]]), arb_mat([[-w, -w]])] + [
            arb_mat(1, 2)
        ] * (2 * len(NODES) - 2)

    def free_multi(self):
        for sg in (1, -1):
            yield (
                sg,
                arb_mat(
                    [
                        [arb(".006") * (1 - sg)] * 2,
                        *[[ZERO] * 2] * 3,
                        [arb("-.44") * (1 + sg)] * 2,
                    ]
                ),
            )
