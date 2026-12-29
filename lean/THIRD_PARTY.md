# Sources and licences

The Lean sources are distributed under the [Apache License 2.0](../LICENSE).
The paper and its figures are covered by the
[paper licence](../LICENSE-paper.md).

* `SQ/A/`, `SQ/Statement.lean`, `SQ/Radial.lean` and
  `SQ/Vendor/Poisson.lean` were adapted from Xulei Sun's
  `square-crystal-ground-states-main` for Lean and Mathlib 4.36.0.
* `ExactCertificates/Quadrature.lean` adapts `SQ/Num/Quad.lean` from that
  project. `SQ/Cert/Pi.lean`, `SQ/Num/FixSound.lean` and `SQ/Check/Fix.lean`
  supply constants and fixed-point interval arithmetic.
* The headers in `SQ/Vendor/Poisson.lean` and `SQ/Check/Fix.lean` also
  identify `LJ/Poisson.lean` and `LJCheck/Fix.lean` from the same author's
  `lennard-jones-crystallization` project. Both projects use Apache-2.0.
* The versions and sources of the external Lean packages are recorded
  in [lake-manifest.json](lake-manifest.json).
