# Triangular vortex lattices in Lean

Paper: Xulei Sun, Ruiyang Hu, Yiyang Lu and Kehan Wang, [*Triangular vortex lattices minimize the
energy of dipolar and multicomponent condensates*](../paper/main.pdf).

[Statement.lean](Statement.lean) contains the model and the five propositions.
[Main.lean](Main.lean) contains the proofs. [COVERAGE.md](COVERAGE.md) gives
the correspondence with the paper, including Lemmas A and B, the parameter
tables, and the quantitative contact estimate cited in §6.2.

## Running the checks

The project uses Lean 4.36.0 and Mathlib v4.36.0. Keep `lean/` next to
`verification/` in the repository. Lean reads
[`cone.json`](../verification/certificates/cone.json) and four integer data
files under [`data/`](data/). No Python numerical packages are required
for the Lean checks.

Use Linux with Python 3.9 or later, Elan and the dependencies specified in
`lake-manifest.json`. Start in `lean/` with the prebuilt dependencies under
`.lake/packages/`. For a fresh checkout, `lake build Mathlib` prepares
those dependencies. To check just the statements, run:

```sh
python3 build.py -j 2 Statement
```

To build the project and run the audit, set `-j` to the number of
available worker processes:

```sh
python3 build.py -j 4 --audit
```

The driver runs `lean -j1 -DautoImplicit=false` on each source file in
dependency order, using the pinned toolchain. It writes compiler messages to
`.lake/build/logs/` and the audit to `audit-output.txt`. A nonzero exit code
indicates failure. Repeating the command reuses modules whose sources,
included data and imported modules have not changed. For a fresh build
add `--out .lake/replay` with a new directory. Use a fresh directory after
changing Lean or Mathlib. The build driver checks
the list of audited module names against the source tree.

The Taylor tests account for most of the running time. Individual modules
can take much longer than their neighbors. Reducing `-j` lowers peak
memory use. To resume an interrupted build, run the same command with the
same output directory. A marker left by an interrupted compiler makes the
driver rebuild that module and then its dependents.

## Proof data and audit

The fixed-point checks use integer arithmetic. An elaborator can propose
integers; the proof checks the resulting identities and inequalities in
Lean's kernel. The auxiliary Python scripts in `data/` explain how the
integer tables were produced. The paper's separate Arb checks are described
in the [repository README](../README.md).

[Audit.lean](Audit.lean) visits every declaration of each local module
imported by `Main`. It rejects local axioms and any transitive axiom
outside `propext`, `Classical.choice`, and `Quot.sound`. The audit also
prints the dependencies of the main results individually.

The [audit report](audit-output.txt) covers **17,947 declarations**,
including **14,154 theorems**, in **614 local modules**. The only axioms
in their combined dependencies are `propext`, `Classical.choice` and
`Quot.sound`.

The check used prebuilt Mathlib and one set of local compilation outputs.
Independent modules were built in batches. Once a certificate module
passed, its output was reused. The final `--audit` run compiled
`Statement`, `ExactIntegration.StatementModel` and `Main`, reused the other
611 modules and imported the full development for the audit. This last step
took 59.13 seconds with two workers. The distributed sources and input
data were compared byte for byte with the files used for the check.

## Measured build times

These measurements are for individual batches on Linux x86-64, with
four single-threaded Lean workers. CPU time is the sum over compiler
processes. Peak memory is the largest resident set of any one process.
Each batch reused dependencies that had already been built.

| Batch | Elapsed time | Compiler CPU hours | Peak RSS (GiB) |
| --- | ---: | ---: | ---: |
| Interpolation matrices and periodic products | 31 min 13 s | 1.35 | 8.91 |
| Coefficient rows and three initial-value panels | 3 min 13 s | 0.17 | 6.13 |
| Remaining initial values and their assembly | 11 min 5 s | 0.60 | 6.47 |
| Taylor panels 17–30 | 42 min 23 s | 2.65 | 7.35 |
| Taylor panels 31–42 | 20 min 50 s | 1.27 | 6.88 |
| Taylor panels 43–50 | 12 min 49 s | 0.79 | 6.88 |
| Taylor panels 52–74 | 1 h 18 min 55 s | 4.85 | 6.84 |

The 76 Taylor panel modules and 55 supporting modules for the grouped
checks took 16.33 worker-hours in total, summing the elapsed time of each
successful compiler process once. This sum includes overlapping work.
The local build outputs occupied 0.88 GiB, excluding Mathlib and the other
dependencies. A fresh build of the entire project was not timed.

See [THIRD_PARTY.md](THIRD_PARTY.md) for source and licence information.
