"""Generate the dyadic centers for the radial differential equations.

Run with --check to reproduce the candidate table in memory and compare it
to seeds.json. SeedPanel0 through SeedPanel29 separately check all packed
products in Lean. TaylorSeeds verifies the candidates against those sums.
"""

import argparse
import json
from pathlib import Path

from make_samples import (BI, H, NEG_PI_SQ, ONE, PI, PI_I, U, W, X, Z,
                          factors, frac, real, suffix)


def wave_rows(y, wt):
    """Values and first derivatives at quarters through 7/4, then 2 to 85."""
    u = Z(H.m, y.m, H.r + y.r) * (BI * (H * H + y * y).inv())
    v = (real(H) + (u * BI) * (-1)) * PI
    quarter = (v * frac(1, 4)).exp()
    for step, start, stop in ((quarter, 0, 8), (quarter.naive(4), 2, 86)):
        power = ONE
        for k in range(stop):
            if k >= start:
                value = (u * wt) * power
                yield value
                yield value * v
            power = power * step


def generate():
    values = [[0] * 56 for _ in range(184)]
    for s in range(1680):
        a, r = divmod(s, 56)
        y = frac(a, 36) + frac(1, 72) + frac(1, 72) * frac(X[r], 2**224)
        wt = frac(1, 72) * frac(W[r], 2**224)
        density = factors(s)[1]
        c, d = suffix(a, 0)
        density.extend([NEG_PI_SQ * (d + (c * y) * (-1)), PI_I * c])

        for i, term in enumerate(wave_rows(y, wt)):
            # Only the two zero poles are used at centers greater than 69.
            first = 0 if i < 152 else 54
            row = values[i]
            for j in range(first, 56):
                z = density[j]
                row[j] += term.x * z.x - term.y * z.y

    prod_rad = (2**136 * 2**32 * 2 + 2**32 * 2**32) // U + 3
    radius = [1680 * (prod_rad + 1) + 1 + 1764023790119 * 4 * 16**k
              for k in (0, 1)]
    centers = [[x // U for x in row] for row in values]
    return {"radius": radius, "centers": centers}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = Path(__file__).resolve().with_name("seeds.json")
    table = generate()
    if args.check:
        if table != json.loads(output.read_text(encoding="ascii")):
            raise SystemExit("The regenerated seed table differs from seeds.json")
        print("Verified all centers and radii in seeds.json")
    else:
        output.write_text(json.dumps(table, separators=(",", ":")) + "\n", encoding="ascii")

