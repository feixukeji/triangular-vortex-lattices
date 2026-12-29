"""Produce candidate integers for the proof of the 74 by 74 residual estimates.

Used only for generation. The Lean file checks matrix products, scaling and
norms exactly. An enclosure for the analytic Fourier entries is a separate
obligation, not provided by this script.
"""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1] / "verification"))
import radial as r

scale = 10**20

def integer(x):
    return int((x.mid() * scale + r.arb(1)/2).floor().unique_fmpz())

def generate():
    system = r.System()
    result = {"nodes": [r.NODES]}
    for sg, key in ((-1, "negative"), (1, "positive")):
        inv, cols, *_ = system.blocks[sg]
        matrix = []
        for i, n in enumerate(r.NODES):
            k, l = r.jet(n)
            v, d = [[r.evaluate(ts, n, j) for ts in cols]
                    + [-sg * x for x in system.trans[2*i+j][2:]]
                    for j in range(2)]
            a = [k*x for x in v]
            b = [k*(y + l*x) for x,y in zip(v,d)]
            if n not in r.CORE:
                a[2*i] += 1
                b[2*i+1] += 1
            matrix.extend([a,b])
        m = [[integer(x) for x in row] for row in matrix]
        v = [[integer(inv[i,j]) for i in range(74)] for j in range(74)]
        print(key, max(sum(map(abs,c)) for c in v)/scale,
              max(sum(abs(sum(x*y for x,y in zip(row,col)) - (i==j)*scale**2)
                  for i,row in enumerate(m)) for j,col in enumerate(v))/scale**2)
        result[key + "Rows"] = m
        result[key + "Columns"] = v
    (ROOT / "blocks.json").write_text(json.dumps(result, separators=(",",":"))+"\n",
                                     encoding="utf-8")

if __name__ == "__main__":
    generate()
