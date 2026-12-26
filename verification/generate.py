"""Generate the two arrays of free parameters. There is no search at replay time."""

from radial import *


def calibrate(system, kind):
    T = Target(kind)
    m = len(EXTRA[kind]) - 1
    X = system.solve(-1, T.jets, arb_mat(5, T.size))
    basis = arb_mat([[int(i == j) for j in range(m)] for i in range(5)])
    Y = system.solve(-1, [arb_mat(1, m)] * len(T.jets), basis)
    a, b = [], []
    for v in EXTRA[kind]:
        t = arb(v) / 100
        dist = min(up(t - n) for n in NODES)
        pole = system.poles
        vals = []
        for u, l, r in pole.rates:
            vals.append((u * t).exp() - l * (r * t).exp())
        row = (acb_mat([vals]) * pole.weights).entries()
        row = [x.real + arb(0, pole.error(0)) for x in row]
        fixed = [evaluate(BASE_TERMS, t, 0), *row[:2], -lag(t, 0)]
        unknown = arb_mat([[evaluate(ts, t, 0) for ts in CORE_TERMS] + row[2:]])
        a.append((arb_mat([fixed[:m]]) + unknown * Y).entries() + [-(dist**2)])
        b.append((-arb_mat([next(T.rows(v, 100))]) - unknown * X).entries())
    result = arb_mat(a).solve(arb_mat(b)).tolist()
    print(kind, "smallest fitted value", min(x.lower() for x in result[-1]))
    return [[v.mid().str(22, radius=False) for v in row] for row in result[:-1]]


if __name__ == "__main__":
    system = System()
    table = {k: calibrate(system, k) for k in ("+", "-")}
    (ROOT / "certificates" / "cone.json").write_text(json.dumps(table, indent=1) + "\n")
