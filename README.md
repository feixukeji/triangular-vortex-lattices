# Triangular vortex lattices in dipolar and multicomponent condensates

Xulei Sun

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Reference output](verification/reference.txt)

The paper proves a triangular ground state for perpendicular dipoles in the lowest Landau level. The explicit bound holds at every Gaussian layer thickness and lies within 1.65% of the square crossing. It also gives the exact collapse threshold, a stability estimate, and ground states of equally populated mixtures. Periods, integer flux and boundary phases vary in the comparison.

## Check the inequalities

The checks need Bash and Python with python-flint. The tested environment was Linux, Python 3.11.11 and python-flint 0.9.0. In an active virtual environment, run from the repository root

```sh
python3 -m pip install python-flint==0.9.0
bash verification/run_all.sh > run.txt
diff -u verification/reference.txt run.txt
```

The script uses one thread and reads the supplied [certificate](verification/certificates/cone.json). It calls no generator and disables bytecode writes. To select another interpreter, set `DIP_PYTHON` to its executable path. Assertions must be enabled. Expect the last line `PASS all checks` and exit status zero. Different library versions can change the printed enclosures. A single-core run took 84.02 seconds. A replay from a fresh copy took 83.07 seconds with 117128 KiB peak resident memory and matched the reference output byte for byte.

| File in `verification/` | Role in the paper |
| --- | --- |
| `verify_lattices.py` | Theorem 1(ii), Section 4.1. Lattice sums, tail bounds and the theta derivative estimate. Also checks the contact bound used in Theorem 4. |
| `physical.py` | Theorems 1(ii), 2, 4 and 5. Interval sums for the uniform relative error, scattering thresholds, parameter tables and the attractive correction. |
| `radial.py` | Lemmas A and B, Sections 6.1 and 8. Shell enumeration, normalized interpolation, quadrature errors, Schur bounds, rational targets and the uniform estimates for large component counts. |
| `verify_cone.py` | Lemmas A and B, Section 8. Uses `radial.py` and the saved coefficients to verify both signs, the compact intervals and the infinite tail. These give the inputs to Theorems 1, 3, 4 and 5. |

The 16 profiles are the two single-component families, two sides at each of two endpoints for each of 3, 4 and 7 components, and two sides of one affine family for all component counts at least 9. The inequalities cover continuous parameters by polynomial coefficient tests and the analytic bounds of Section 8. The code uses integer polynomial division and Arb/Acb balls. The proofs of the analytic reductions and equality cases are in the paper.

## Recreate the certificate (optional)

The keys `+` and `-` store the free coefficients of Lemma A for the two rational functions in Section 3.1. The multicomponent free entries are given by formulas. To regenerate the JSON without changing the supplied file, run the following from the repository root with a new destination named `regenerated`.

```sh
cp -R verification regenerated
python3 -B regenerated/generate.py
cmp verification/certificates/cone.json regenerated/certificates/cone.json
```

The generator solves the calibration equations in Section 8.4. It writes only its own copy of `certificates/cone.json`. Verification recomputes the finite interpolation solutions and all sign bounds.

## Figures and paper

Both vector figures are included. The [plotting script](paper/figures/plot.py) also contains their numerical and geometric inputs. The figures were reproduced with NumPy 2.3.5, SciPy 1.17.1 and Matplotlib 3.10.6. To redraw them, run

```sh
python3 -m pip install numpy==2.3.5 scipy==1.17.1 matplotlib==3.10.6
python3 paper/figures/plot.py
```

The plots are illustrative. All certified numerical bounds come from the verification scripts. With TeX Live 2024, build the paper and its internal bibliography from the repository root with

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Licences

Copyright 2026 Xulei Sun. The paper and its PDF figures are under [CC BY 4.0](LICENSE-paper.md). The plotting script and the remaining files are under [Apache 2.0](LICENSE).
