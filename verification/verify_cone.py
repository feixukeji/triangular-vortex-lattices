"""Read-only, joint Arb verification of all the half-line inequalities."""

import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from radial import *

END = 69
MARGIN = arb("1e-6")


def maximum(xs):
    return max(up(x) for x in xs)


def colnorm(m):
    return max(norm(row) for row in m.transpose().tolist())


def solutions(s, T):
    if T.K == 1:
        data = json.loads((ROOT / "certificates" / "cone.json").read_text())[T.kind]
        assert len(data) == len(EXTRA[T.kind]) - 1
        free = arb_mat(
            [[arb(v) for v in row] for row in data]
            + [[ZERO] * T.size] * (5 - len(data))
        )
        assert free.ncols() == T.size and all(x >= 0 for x in free.tolist()[3])
        pairs = [(-1, free)]
    else:
        pairs = list(T.free_multi())
    coeff = {}
    loss = ZERO
    for sg, F in pairs:
        X = s.solve(sg, T.jets, F)
        # layout: background, periodic double at zero, core, origin poles, tail poles
        X = X.tolist()
        f = F.tolist()
        j = 2 * len(CORE)
        V = arb_mat([f[0], f[4]] + X[:j] + f[1:3] + X[j:])
        inv, cols, amp, delta = s.blocks[sg]
        c = max(up(remote_exp(ts, FAR)) for ts in cols + [parity(ORIGIN_TERMS, sg)])
        e = remote_pole(FAR)
        bg = remote_exp(BASE_TERMS[1::2], FAR)
        # Direct background has exact zero jets. Target incl. Laguerre has
        # |g|,|g'|,|g''| <= exp(-t) for t>=66 (checked below).
        assert maximum(f[3]) < 1
        residual = 35 * (-arb(FAR)).exp() / (1 - (-ONE).exp()) + bg * maximum(f[0])
        residual += c * colnorm(arb_mat([f[4]] + X[:j])) + e * colnorm(
            arb_mat(f[1:3] + X[j:])
        )
        loss += 40145 * (1 + amp) * residual / (1 - delta) / len(pairs)
        coeff[sg] = V
    print(T.K, T.kind, "correction", loss.str(6), flush=True)
    assert loss < arb("2e-9")
    if T.K == 1:
        yield coeff[-1], -coeff[-1], free.tolist()[3], True
    else:
        a, b = coeff[1], coeff[-1]
        yield (a + b) / 2, (a - b) / 2, [ZERO] * T.size, True
        yield (b - a) / 2, (-a - b) / 2, [ZERO] * T.size, False


def slow_bound():
    # |(C+(1+z)R/(t+z))^(j)| <= 10 t², j<=2 and t>=66.
    # Laguerre term with coefficient <=1. Include any scaling in this file.
    t = arb(66)
    assert PI * (7 / B - H0) < 25 and DECAY > arb("2.55")
    a = 10 * 10**14 * 26**2 * t**2
    b = sum(up(v) * 14**2 * t**i for i, v in enumerate(LPOL.coeffs()))
    assert (a + b) * ((1 - DECAY) * t).exp() < 1


def tail(T, V, W):
    d = V.tolist()
    m = 2 + 2 * len(CORE)
    assert all(x > 0 for x in d[0])
    pnodes = [0] + NODES[len(CORE) :]
    kept = sum(1 for n in pnodes if n <= 57)
    bg = min(x.lower() for x in d[0])
    rest = ZERO
    for i, n in enumerate(pnodes[:kept]):
        rest += maximum(d[m + 2 * i]) / (END - n) ** 2 + maximum(d[m + 2 * i + 1]) / (
            END - n
        )
    floor = bg - rest
    if not floor > bg / 8:

        def floor_one(row):
            def rat(x):
                total = row[0]
                for i, n in enumerate(pnodes[:kept]):
                    r = x / (1 - x * n)
                    total += r * (row[m + 2 * i + 1] + r * row[m + 2 * i])
                return total

            return min_interval(rat, ZERO, ONE / END, bg / 8)

        floor = min(floor_one(row) for row in V.transpose().tolist())
    lo = arb(66)
    c = max(up(majorant(ts, lo, 2)) for ts in CORE_TERMS + [ORIGIN_TERMS])
    loss = c * (colnorm(arb_mat(d[1:m])) + colnorm(arb_mat(W.tolist()[1:m])))
    loss += majorant(BASE_TERMS[1::2], lo, 2) * maximum(W.tolist()[0])
    loss += MOMENT * colnorm(arb_mat(d[m + 2 * kept :]))
    loss += MASS * AMP * RATE**2 * (-GAP * lo).exp() * colnorm(arb_mat(W.tolist()[m:]))
    val = arb(".05") * floor - (loss + (-lo).exp()) / 2
    print("  tail", val.str(6), "floor", floor.str(6), flush=True)
    assert val > MARGIN


def series(x, lo, hi, N, rate):
    y = arb_poly([x, 1])
    coeff = []
    v = (-rate * x).exp()
    for k in range(N):
        coeff.append(v)
        v *= -rate / (k + 1)
    return arb_poly(coeff + [arb(0, up((-rate * lo).exp() * rate**N / factorial(N)))])


def fourier_basis(s, x, lo, N):
    # Taylor model with order N interval coefficient, valid about x on [lo,hi].
    def wave(c, r):
        v = c * (r * x).exp()
        a = []
        for i in range(N):
            a.append(v)
            v = v * r / (i + 1)
        return a

    def periodic(terms):
        mat = [wave(c, r) for c, r in terms]
        return [sum(v).real for v in zip(*mat)] + [
            arb(0, up(majorant(terms, lo, N) / factorial(N)))
        ]

    def half(side):
        cols = [
            periodic(parity(ts, 1)[side::2])
            for ts in [BASE_TERMS, ORIGIN_TERMS] + CORE_TERMS
        ]
        if side:
            waves = [wave(l, r) for u, l, r in s.poles.rates]
            bound = MASS * AMP * RATE**N * (-GAP * lo).exp()
        else:
            waves = [wave(ONE, u) for u, l, r in s.poles.rates]
            bound = MASS * (PI * FREQUENCIES[-1]) ** N
        rows = (
            acb_mat([list(line) for line in zip(*waves)]) * s.poles.weights
        ).tolist()
        for i, row in enumerate(rows):
            err = arb(0, s.poles.error(i) / factorial(i))
            rows[i] = [v.real + err for v in row]
        rows.append([arb(0, up(bound / factorial(N)))] * len(rows[0]))
        return arb_mat([list(a) + b for a, b in zip(zip(*cols), rows)])

    return half(0), half(1)


def positive(poly, left, right):
    todo = [(left, right)]
    while todo:
        a, b = todo.pop()
        mid = (a + b) / 2
        if poly(arb(mid, (b - a) / 2)) > 0:
            continue
        if b - a < ONE / 2**30 or poly(mid) < 0:
            raise ValueError(
                f"negative or inconclusive at offset {mid.str(9)}, value {poly(mid).str(12)}"
            )
        todo.extend([(a, mid), (mid, b)])


def check_cell(T, lagrow, first, vals, x, lo, hi):
    y = arb_poly([x, 1])
    near = x.is_integer() and int(x.unique_fmpz()) in NODES
    # prove margin*(distance)^2, using a fixed node on each interval
    n = min(NODES, key=lambda j: up(x - j))
    need = MARGIN * (y - n) ** 2
    g = series(x, lo, hi, vals.nrows() - 1, T.decay) * T.amp if first else arb_poly()
    r = g * T.rat(y)
    ell = g * LPOL(y) if T.K == 1 else arb_poly()
    prev = arb_poly()
    for i, row in enumerate(vals.transpose().tolist() + [None]):
        p = arb_poly(row) + g * T.c[i] - ell * lagrow[i] - need if row else arb_poly()
        if i == 0:
            f = (
                p + g
                if T.kind in ("lower", "-") and first
                else (p if not first else y * p + r)
            )
        elif row:
            z = T.w[i - 1] / (T.w[i - 1] + T.w[i])
            f = (1 - z) * y * p + z * prev + r
        else:
            f = prev + r
        prev = p
        if near:
            assert f[0].contains(0) and f[1].contains(0), (
                T.kind,
                T.K,
                x,
                i,
                f[0],
                f[1],
            )
            f = f.right_shift(2)
        try:
            positive(f, lo - x, hi - x)
        except ValueError as e:
            raise ValueError((T.kind, T.K, first, x, i, e))


def check_large(first, vals, x, lo, hi):
    Q = NODE[1][0]
    y = arb_poly([x, 1])
    n = min(NODES, key=lambda j: up(x - j))
    for k, p in enumerate(vals.transpose().tolist()):
        base = arb_poly(p) - MARGIN * (y - n) ** 2
        if first:
            if lo >= 2:
                parts = [(lo, hi, ZERO)]
            else:
                parts = [
                    (ZERO, arb(".75"), 3 * Q),
                    (
                        arb(".75"),
                        arb("1.08"),
                        Q * (ONE * k / 30 - (y - 1) + 5 * (y - 1) ** 2),
                    ),
                    (arb("1.08"), arb("1.25"), ZERO),
                    (arb("1.25"), arb(2), arb("-1e-6")),
                    (arb(2), arb(69), ZERO),
                ]
        else:
            parts = [(lo, hi, ZERO)]
        for a, b, h in parts:
            a, b = max(a, lo), min(b, hi)
            if not a < b:
                continue
            f = base + h
            if (
                x.is_integer()
                and int(x.unique_fmpz()) in NODES
                and (not first or x != 1 or a < 1 < b)
            ):
                assert f[0].contains(0) and f[1].contains(0)
                f = f.right_shift(2)
            try:
                positive(f, a - x, b - x)
            except ValueError as e:
                raise ValueError((first, k, x, a, b, e))


def cells():
    for j in range(7):
        x = arb(j) / 4
        yield x, max(ZERO, x - ONE / 8), x + ONE / 8, 36
    yield arb(7) / 4, arb(13) / 8, arb(15) / 8, 36
    for j in range(2, 70):
        x = arb(j)
        yield (
            x,
            (x - ONE / 8 if j == 2 else x - ONE / 2),
            min(x + ONE / 2, arb(69)),
            (48 if j < 8 else 36 if j < 25 else 28),
        )


def main():
    s = System()
    slow_bound()
    profiles = []
    for arg in sys.argv[1:] or ["1", "3", "4", "7", "9"]:
        K = int(arg)
        for kind in (
            ("+", "-") if K == 1 else ("large",) if K == 9 else ("upper", "lower")
        ):
            T = Large() if kind == "large" else Target(kind, K)
            assert T.amp < 10**14
            for V, W, l, f in solutions(s, T):
                tail(T, V, W)
                profiles.append((T, V, W, l, f))
    for x, lo, hi, N in cells():
        a, b = fourier_basis(s, x, lo, N)
        for T, V, W, l, f in profiles:
            if T.K == 9:
                check_large(f, a * V + b * W, x, lo, hi)
            else:
                check_cell(T, l, f, a * V + b * W, x, lo, hi)
        if x == 1 or x == 4 or (x / 10).is_integer():
            print(
                "  checked Taylor center", x.str(5), flush=True
            )
    print(
        "PASS",
        len(profiles),
        "profiles, compact and tail >= 1e-6 before correction",
    )


if __name__ == "__main__":
    main()
