"""Create candidate aggregate integers. The Lean kernel checks each block.

Uses only Python integers. The factors reproduce SQ/Check/Fix.lean and
ExactCertificates/FastSamples.lean including the dyadic rounding rules.
Run this file without arguments from any working directory.
"""
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
RULE = (HERE.parent / "ExactCertificates" / "RuleData.lean").read_text(encoding="utf8")
X, W = [list(map(int, re.findall(r"-?\d+", s))) for s in re.findall(r":= \[([^\]]+)\]", RULE)]
NODES = json.loads((HERE / "blocks.json").read_text())["nodes"][0]
U = 2**128

@dataclass(frozen=True)
class R:
    m: int
    r: int = 0

    def __neg__(a):
        return R(-a.m, a.r)

    def __add__(a,b):
        return R(a.m+b.m, a.r+b.r)

    def __mul__(a,b):
        return R(a.m*b.m//U, (abs(a.m)*b.r+abs(b.m)*a.r+a.r*b.r)//U+2)

    def inv(a):
        assert a.m > a.r
        x = U*U//(a.m+a.r)
        return R(x, U*U//(a.m-a.r)+1-x)

def frac(p,q):
    return R(p*U//q,1)

@dataclass(frozen=True)
class Z:
    x: int
    y: int = 0
    r: int = 0

    def nrm(a):
        return abs(a.x)+abs(a.y)

    def __add__(a,b):
        return Z(a.x+b.x,a.y+b.y,a.r+b.r)

    def __mul__(a,b):
        if isinstance(b,int):
            return Z(a.x*b,a.y*b,a.r*abs(b))
        if isinstance(b,R):
            return Z(a.x*b.m//U,a.y*b.m//U,
                     (abs(b.m)*a.r+a.nrm()*b.r+b.r*a.r)//U+3)
        return Z((a.x*b.x-a.y*b.y)//U,(a.x*b.y+a.y*b.x)//U,
                 (a.nrm()*b.r+b.nrm()*a.r+a.r*b.r)//U+3)

    def exp(a):
        k = max(0,(a.nrm()+a.r).bit_length()-127)
        w = Z(a.x>>k,a.y>>k,(a.r>>k)+3)
        p = v = ONE
        for i in range(1,35):
            t = p*w
            p = Z(t.x//i,t.y//i,t.r//i+3)
            v = v+p
        v = Z(v.x,v.y,v.r+1)
        for _ in range(k):
            v = v*v
        return v

    def power(a,n):
        if n == 0:
            return ONE
        b = a.power(n//2)
        return (b*b)*(a if n%2 else ONE)

    def naive(a,n):
        v = ONE
        for _ in range(n):
            v = v*a
        return v

def real(a):
    return Z(a.m,0,a.r)

ONE = Z(U)
PI = R(1069028584064966747859680373161870783301,8192)
PI_I = real(PI)*Z(0,U)
NEG_PI_SQ = real(PI).naive(2)*(-1)
H = frac(17,50)
BI = R(294693174213430241384087455685767077316,1).inv()

def phase(y,n):
    return (PI_I*real(y)*Z(n*U)).exp()

ROOT = phase(frac(1,18),1).naive(6)
CA = [12,-4,4,-4,-16,-4,-8,-10,4,-2,4,8,0,2,0,-2]
CB = [0,14,4,16,12,-2,8,-4,-8,-2,-8,-4,4,-2,4,0]

@cache
def shift(k,n):
    return (Z(CA[k]*U)+ROOT*CB[k])*phase(frac(k,18),n)

@cache
def suffix(i,n):
    a = b = Z(0)
    for k in range(i//2+1,16):
        c = shift(k,n)
        a = a+c
        b = b+c*real(frac(k,18))
    return a,b

def factors(s):
    i,r = divmod(s,56)
    y = frac(i,36)+frac(1,72)+frac(1,72)*frac(X[r],2**224)
    wt = frac(1,72)*frac(W[r],2**224)
    u = Z(H.m,y.m,H.r+y.r)*(BI*(H*H+y*y).inv())
    v = (real(H)+(u*BI)*(-1))*PI
    ev = v.exp()
    f,g = [],[]
    for m in NODES:
        z = (u*wt)*ev.power(m)
        f.extend([z,z*v])
    e = phase(-y,1)
    for n in NODES[10:]:
        a,b = suffix(i,n)
        p = e.power(n)
        g.extend([p*(NEG_PI_SQ*(b+(a*y)*(-1))), p*(PI_I*a)])
    return f,g

def horner(v,stride,part):
    p = 0
    for z in reversed(v):
        p = (p << stride)+getattr(z,part)
    return p

def encode(n):
    sign = -1 if n<0 else 1
    n = abs(n)
    chunks = []
    while n:
        chunks.append(sign * (n % (1<<1024)))
        n >>= 1024
    return chunks[::-1]

def generate():
    # At 312 bits per entry, each integer represents all 1080 products.
    out = []
    high = [0]*4
    for i in range(30):
        vals = [0,0]
        for s in range(56*i,56*(i+1)):
            f,g = factors(s)
            for k,vec in enumerate((f[:20],g)):
                high[2*k] = max(high[2*k],max(z.nrm() for z in vec))
                high[2*k+1] = max(high[2*k+1],max(z.r for z in vec))
            for l,part in enumerate(("x","y")):
                vals[l] += horner(f[:20],312,part)*horner(g,6240,part)
        out.append([encode(z) for z in vals])
    print("bit lengths for wave norm, wave radius, density norm, density radius")
    print([z.bit_length() for z in high],high)
    (HERE/"samples.json").write_text(json.dumps(out,separators=(",",":"))+"\n",encoding="ascii")

if __name__=="__main__":
    generate()

