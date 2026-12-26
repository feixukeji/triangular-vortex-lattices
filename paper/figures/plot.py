"""Generate both vector figures. The numerical plots play no part in the proof."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.special import erfcx

OUT = Path(__file__).resolve().parent
pi = np.pi
beta = np.sqrt(3) / 2
v = beta / (2 * pi)
R = beta ** -0.5
plt.rcParams.update({
    "font.family": "DejaVu Serif", "font.size": 9, "mathtext.fontset": "dejavuserif",
    "axes.linewidth": .7, "axes.spines.top": False, "axes.spines.right": False,
    "lines.linewidth": 1.3, "xtick.direction": "out", "ytick.direction": "out",
    "pdf.fonttype": 42,
})


def save(fig, stem):
    fig.savefig(OUT / (stem + ".pdf"), bbox_inches="tight", pad_inches=.025,
                metadata={"CreationDate": None, "Title": stem.capitalize()})
    plt.close(fig)


def thresholds(a):
    x = a * R
    m = [R * erfcx(x)]
    for j in range(5):
        m.append(((j + .5) * m[j] - x * R / np.sqrt(pi) + x*x*sum(m)) / (j + 1))
    p = [.1825, .068, .024, .012]
    b1 = 1 / (m[0] - (1-v)*m[1] - sum(c*(m[i+1]-m[i+2]) for i,c in enumerate(p)))
    i, j = np.mgrid[-7:8, -7:8]
    r = np.sqrt(np.r_[i*i+j*j, (i*i+i*j+j*j)/beta].ravel())
    g = np.exp(-pi*r*r)
    g[len(g)//2:] *= -1
    b2 = g.sum() / ((g*r) @ erfcx(r[:, None] * a))
    c = 2*pi
    # Both panels stay below sqrt(2 pi).
    h = np.sqrt(c-a*a)
    bc = np.sqrt(pi)*h*h / (c*np.arccos(a/np.sqrt(c))/h-a)
    return b1, b2, bc


def phase():
    fig, (ax, zoom) = plt.subplots(1, 2, figsize=(6.45, 2.84),
                                   gridspec_kw={"width_ratios": [1.45, 1], "wspace": .38})
    for k, p in enumerate((ax, zoom)):
        a = np.linspace(*[(0, 2), (1.01, 1.13)][k], 401)
        b1, b2, bc = thresholds(a)
        line = 1.5 * np.sqrt(pi) * a
        offset = line if k else 0
        p.set(xlim=(a[0], a[-1]), ylim=[(0, 5.6), (-.1, .12)][k],
              xlabel=r"Layer thickness $a$")
        p.fill_between(a, -1, b1-offset, color=".89")
        p.plot(a, b1-offset, color="k", label=r"$b_1$")
        p.plot(a, b2-offset, color="#934323", ls=(0, (4, 2)), label=r"$b_2$")
        p.plot(a, line-offset, color=".22", ls="-.", lw=.85)
    ax.set_ylabel(r"Dipolar strength $b$")
    ax.set_xticks(np.arange(0, 2.1, .5))
    ax.plot(a0 := np.linspace(0,2,401), thresholds(a0)[2], color="k", ls=":", lw=1.6)
    ax.axvline(1.30, lw=.8, ls=(0,(5,3)), color=".45")
    ax.text(.06, 4.85, "Unbounded below")
    ax.text(.04, 3.13, r"$b_{\mathrm{c}}$")
    ax.text(.065, 2.53, "Square lower")
    ax.text(.45, .47, "Triangular")
    ax.text(1.355, .99, r"$a=1.30$", color=".26")
    ax.text(.25, .95, r"$a_s=0$", rotation=44, ha="center", va="bottom", fontsize=8)
    zoom.set_ylabel(r"$b-(3\sqrt{\pi}/2)\,a$")
    zoom.set_xticks([1.02, 1.05, 1.08, 1.11])
    zoom.set_yticks([-.1, -.05, 0, .05, .1])
    zoom.text(1.092, .008, r"$a_s=0$", fontsize=8)
    zoom.legend(loc="lower left", frameon=False, handlelength=1.9, borderpad=.15)
    save(fig, "phase")


def lattices():
    fig, axes = plt.subplots(1, 3, figsize=(6.45, 2.37), gridspec_kw={"wspace": .13})
    tau = complex(.5, beta)
    marks = ["o", "s", "^", "D", "v", "P", "X"]
    for p, (k,l) in zip(axes, [(1,1), (2,0), (2,1)]):
        K = k*k + k*l + l*l
        eta = k+l*tau
        # Fine translations modulo the primitive lattice, in the basis (1,tau).
        reps = sorted({((k*i-l*j)%K, (l*i+(k+l)*j)%K)
                       for i in range(K) for j in range(K)})
        assert len(reps) == K
        p.set_aspect("equal")
        for n,(u,w) in enumerate(reps):
            z = np.array([R*(i+j*tau+(u+w*tau)/K)
                          for i in range(-4,5) for j in range(-4,5)])
            inside = ((z.real > -1.125) & (z.real < 2.125)
                      & (z.imag > -1.21) & (z.imag < 1.995))
            z = z[inside]
            p.scatter(z.real, z.imag, marker=marks[n], s=16 if n else 22,
                      edgecolors="k", facecolors=".12" if n%2==0 else "white",
                      linewidths=.72, zorder=3)
        for unit, style in [(R,"-"), (R/eta.conjugate(),"--")]:
            z = unit*np.array([0, 1, 1+tau, tau, 0])
            p.plot(z.real, z.imag, color=".24", ls=style, lw=.9)
        p.set(xlim=(-1.20, 2.20), ylim=(-1.32, 2.08), xticks=[-1,0,1,2],
              yticks=[-1,0,1,2], xlabel=r"$x$", title=rf"$K={K}$")
        p.tick_params(labelsize=8, length=2.6)
        if k == l:
            p.set_ylabel(r"$y$")
        else:
            p.tick_params(labelleft=False)
    save(fig, "lattices")


if __name__ == "__main__":
    phase()
    lattices()
