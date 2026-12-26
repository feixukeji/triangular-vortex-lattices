"""Certified parameter bounds, crossover table and scalar inequalities."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_lattices import lattice_sums
from radial import PI, B, arb, PLOW, ONE, ZERO, ctx, up

v = B / (2 * PI)


def moments(a, K=1):
    r = (K / B).sqrt()
    x = a * r
    m = [r * (x * x).exp() * x.erfc()]
    for j in range(5):
        m.append(((j + ONE / 2) * m[-1] - x * r / PI.sqrt() + x * x * sum(m)) / (j + 1))
    return m


def b1(a):
    m = moments(a)
    return 1 / (
        m[0]
        - (1 - v) * m[1]
        - sum(p * (m[i + 1] - m[i + 2]) for i, p in enumerate(PLOW))
    )


def b2(a):
    q, r = lattice_sums("sq", a)
    t, u = lattice_sums("tr", a)
    return (q - t) / (r - u)


def mix(a, K):
    m = moments(a, K)
    return -20 / m[0], 1 / (m[0] + m[1] / 4)


def angle():
    # Uniform lower sums for every prefix of [0,pi/2].
    terms = []
    for shape in ("sq", "tr"):
        count = {}
        for i in range(-5, 6):
            for j in range(-5, 6):
                n = i * i + j * j + (i * j if shape == "tr" else 0)
                if n:
                    count[n] = count.get(n, 0) + 1
        for n, num in count.items():
            t = B * n if shape == "sq" else arb(n)
            terms.append((t, (-PI * t / B).exp() * num * (1 if shape == "sq" else -1)))
    # Omitted shell m has <=8m sites per lattice and t<=3m², t>=1.
    u = (-3 * PI / 4).exp()
    assert 16 * 27 * 6**7 * u**36 / (1 - (ONE * 7 / 6) ** 7 * u**12) < arb("1e-27")
    err = arb(0, arb("1e-27"))
    den = sum(c for t, c in terms) + err
    assert den > 0
    h0 = ZERO
    mini = ONE
    cap = -ONE
    M = 16384
    for j in range(M):
        s = (PI * arb(2 * j + 1, 1) / (4 * M)).sin() ** 2
        y = [(t, c, t + (1 - t) * s) for t, c in terms]
        h = (sum(c * t / d for t, c, d in y) + err) / den
        dh = (sum(c * t * (t - 1) / d**2 for t, c, d in y) + err) / den
        assert dh < 0 and h > 0, (j, h, dh)
        p = sum(b * s**k for k, b in enumerate(PLOW))
        C = 1 - s + v * s - s * (1 - s) * p
        assert C > 0
        h0 += (h - arb(".9835") * C).lower()
        mini = min(mini, (h0 / (j + 1)).lower())
        cap = max(cap, up(1 - h / C))
    print("normalized prefix lower bound", mini, "pointwise cap", cap)
    assert mini > arb(".00011")


def attractive():
    d = PI / B
    r = 1 / (1 - (-PI * 5 / 2).exp())
    A = 1 / (B * 7)
    l = PI / (B**2 * 7)
    C = 2 * r / (B * arb("4.5"))
    m = PI * arb("4.5") / (B**2 * (arb("4.5") ** 2 + 1))
    q = r * r / (2 * B)
    f = PI / (4 * B**2)
    assert l < m < f < d and d - l > 3
    assert A - C * ((l - m) * 6).exp() - q * ((l - f) * 6).exp() > arb(".03")
    assert C * ((d - m) * 6).exp() + q * ((d - f) * 6).exp() < 2 * 10**7
    assert (PI * (arb("2.5") + r)) ** 2 < 125 and arb(".03e-9") * arb(27).exp() > 1
    print("attractive branch passed")


def main():
    for a in map(arb, ["0", ".2", ".4", ".8", "1", "1.3", "2", "4", "10"]):
        x, y = b1(a), b2(a)
        print(
            "a",
            a.str(5),
            "b1",
            x.str(16),
            "b2",
            y.str(16),
            "relative gap",
            (1 - x / y).str(10),
        )
        print(
            "  K=3,4,7",
            [(l.str(8), u.str(8)) for l, u in [mix(a, k) for k in (3, 4, 7)]],
        )
    for b in (b1, b2):
        l, r = ZERO, arb(2)
        for j in range(25):
            a = (l + r) / 2
            if b(a) > 3 * PI.sqrt() * a / 2:
                l = a
            else:
                assert b(a) < 3 * PI.sqrt() * a / 2
                r = a
        print("threshold", b.__name__, l, r, l / PI.sqrt(), r / PI.sqrt())
    assert b1(ZERO) > arb("1.72")
    a = arb("1.30")
    print(
        "example a",
        (2 * PI * arb(".74") * arb("50.8") / 140).sqrt(),
        "length",
        a / PI.sqrt(),
    )
    print(
        "at 1.30 scattering boundaries",
        *[3 * PI.sqrt() * a / g(a) - 2 for g in (b1, b2)],
    )
    attractive()
    angle()
    print("PASS physical bounds")


if __name__ == "__main__":
    main()
