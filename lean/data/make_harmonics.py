"""Propose the packed periodic Taylor products checked by HarmonicPacket.lean.

Run with Python 3.10+ from any directory. All fixed point operations here
are on integers. No step of the Lean proof depends on Python correctness.
"""
from math import factorial
import json

from make_samples import BI, H, HERE, NODES, ONE, PI, U, R, Z, encode, frac, phase, real, shift

BETA = R(294693174213430241384087455685767077316, 1)
HB = frac(27, 50)
KAPPA = real(R(PI.m // 36, PI.r // 36 + 2))
NEG2 = KAPPA.naive(2) * -2
IMAG = KAPPA * Z(0, U)


def coeff(n, simple, l):
    v = Z(0)
    for k in range(16):
        if simple:
            count = int(l < k) + int(0 < l <= k)
        else:
            count = k if l == 0 else 2 * max(0, k - l)
        v = v + shift(k, n) * count
    return v * (IMAG if simple else NEG2) * phase(frac(l, 18), -n)


def waves(panel, dual, l):
    center8 = 2 * panel if panel < 8 else 8 * (panel - 6)
    order = 36 if panel < 8 else 48 if panel < 14 else 36 if panel < 31 else 28
    y = frac(l, 18)
    if dual:
        z = Z(HB.m, y.m, HB.r + y.r) * (BI * (HB * HB + y * y).inv())
        a = z
    else:
        z = Z(HB.m, -y.m, HB.r + y.r) * BETA
        a = ONE
    v = (real(H) + (z * BI) * -1) * PI
    exp = (v * Z(center8 * U // 8)).exp()
    power = ONE
    for k in range(order):
        w = power * a * exp
        f = factorial(k)
        yield Z(w.x // f, w.y // f, w.r // f + 3)
        power = power * v
    yield from [Z(0)] * (54 - order)


def convert(m, r):
    m = m >> 48
    r = (r >> 48) + 2
    assert abs(m) + r < 1 << 148
    return (m, abs(m), r, abs(m) + r)


def real_table(columns, negate):
    zero = convert(0, 0)
    width = len(columns[0])
    return ([[convert(c.x, c.r) for c in col] for col in columns] +
            [[convert(-c.y if negate else c.y, c.r) for c in col] for col in columns] +
            [[zero] * width] * 46)


def pack(v, step, slot):
    n = 0
    for row in reversed(v):
        n = (n << step) + row[slot]
    return n


def generate():
    left = real_table([[coeff(n, simple, l) for n in NODES[:10]
                        for simple in (False, True)] for l in range(16)], True)
    forms = [(0, 0), (1, 2), (2, 3)]
    factors = [[pack(row, 312, x) for row in left] for x, _ in forms]
    packets = []
    for panel in range(76):
        for dual in (False, True):
            right = real_table([list(waves(panel, dual, l)) for l in range(16)], False)
            packet = []
            for values, (_, slot) in zip(factors, forms):
                # All rows after 32 are equal to the padded zero row.
                total = sum(a * pack(b, 6240, slot) for a, b in zip(values[:32], right[:32]))
                total += 46 * values[32] * pack(right[32], 6240, slot)
                packet.append(encode(total))
            packets.append(packet)
    path = HERE / "harmonics.json"
    path.write_text(json.dumps(packets, separators=(",", ":")) + "\n", encoding="ascii")
    print(len(packets), "packets written to", path)


if __name__ == "__main__":
    generate()
