"""Arb checks for the square crossing and its quasi-two-dimensional extension."""


from flint import arb, ctx

ctx.prec = 160
PI = arb.pi()
D = 2 / arb(3).sqrt()


def lattice_sums(shape, a, box=12):
    """Enclose sum of G and of F_a G, with a square index cutoff."""
    t0, t1 = arb(0), arb(0)
    for i in range(-box, box + 1):
        for j in range(-box, box + 1):
            x = arb(i * i + j * j) if shape == "sq" else D * (i * i + i * j + j * j)
            g = (-PI * x).exp()
            t0 += g
            r = x.sqrt()
            z = a * r
            t1 += r * (z * z - PI * x).exp() * z.erfc()
    n = box + 1
    q = (-3 * PI * n / 4).exp()
    e = (-3 * PI * n * n / 4).exp()
    tail0 = 8 * e * (n / (1 - q) + q / (1 - q) ** 2)
    tail1 = (
        16
        * e
        * (n * n / (1 - q) + 2 * n * q / (1 - q) ** 2 + q * (1 + q) / (1 - q) ** 3)
    )
    return t0 + arb(0, tail0.abs_upper()), t1 + arb(0, tail1.abs_upper())


def main():
    sq0, sq1 = lattice_sums("sq", arb(0))
    tr0, tr1 = lattice_sums("tr", arb(0))
    num, den = sq0 - tr0, sq1 - tr1
    assert num > 0 and den > 0 and tr0 < arb(4) / 3
    cross = num / den
    assert arb("1.74888") < cross < arb("1.74891")
    print("square contact", sq0, "square dipolar", sq1)
    print("triangular contact", tr0, "triangular dipolar", tr1)
    print("b2(0) =", cross)
    # The normalized derivative difference has lower bound
    # 4+8 e^(-pi t) - 6D e^(-pi(D-1)t) minus the triangular n>=3 tail.
    assert 6 * D * (D - 1) > 8 * (-PI * (2 - D)).exp()
    q = (-PI * D).exp()
    tail = (
        16
        * D
        * PI.exp()
        * q**3
        * (9 / (1 - q) + 6 * q / (1 - q) ** 2 + q * (1 + q) / (1 - q) ** 3)
    )
    gap = 4 + 8 * (-PI).exp() - 6 * D * (-PI * (D - 1)).exp() - tail
    assert gap > arb(".0085")
    print("normalized theta derivative margin for t>=1", gap)
    for a in (arb(".01"), arb(".1"), arb(".5"), arb(1), arb(2)):
        _, sq_a = lattice_sums("sq", a)
        _, tr_a = lattice_sums("tr", a)
        assert sq_a - tr_a > 0
        print("b2(a) =", num / (sq_a - tr_a), "a =", a)
    print("PASS lattice bounds")


if __name__ == "__main__":
    main()
