"""Write proposed Gauss nodes and weights for the moment checks in Rule56.lean."""
from pathlib import Path
from flint import arb, ctx
ctx.prec = 320
out = Path(__file__).resolve().parents[1] / "ExactCertificates" / "RuleData.lean"
pairs = [arb.legendre_p_root(56, j, weight=True) for j in range(56)]
def quantize(a):
    return str((a * 2**224 + arb(1)/2).floor().unique_fmpz())
with out.open("w",encoding="utf-8",newline="\n") as f:
    f.write("module\npublic import Mathlib.Data.Int.Basic\n\n")
    f.write("/-! Dyadic quadrature candidates, checked by Rule56. -/\n\n")
    f.write("@[expose] public section\nnamespace TriangularVortexLattices.ExactCertificates.Quadrature\n")
    for i, name in enumerate(["abscissas","weights"]):
        f.write(f"\ndef {name} : List ℤ := [\n  ")
        f.write(",\n  ".join(quantize(pair[i]) for pair in pairs))
        f.write("]\n")
    f.write("\nend TriangularVortexLattices.ExactCertificates.Quadrature\nend\n")
