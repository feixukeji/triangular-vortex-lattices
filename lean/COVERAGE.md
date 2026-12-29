# Correspondence with the paper

Xulei Sun, Ruiyang Hu, Yiyang Lu and Kehan Wang, *Triangular vortex
lattices minimize the energy of dipolar and multicomponent condensates*.

Section and equation labels refer to [the paper](../paper/main.tex).
[Statement.lean](Statement.lean) defines the five propositions in
`Vortex.Statement`. Their proofs are in [Main.lean](Main.lean), in
`Vortex.Paper`. The other names in the tables are relative to `Vortex`
unless a different namespace is given.

## Model and conventions

* A cell is a `SQ.Torus` with an oriented basis of the complex plane
  and positive integral area. Reordering the basis fixes the orientation.
  `State T` contains a boundary cocycle and a unit vector for that cocycle.
  `Paper.admissibility` identifies its fields with the entire Gaussian
  fields satisfying magnetic quasiperiodicity and unit average mass.
  See [the model](Vortex/Model.lean) and [the phase space](SQ/A/Torus.lean).
  [StatementModel](ExactIntegration/StatementModel.lean) identifies the
  two energy formulas and proves the equivalence of the interlacing and
  spectral conditions, including all representatives of each shifted coset.
* The label `k : Fin 2 → ℤ` corresponds to the reciprocal vector
  `freq T k = -i T.ak k`. The argument of a radial profile is squared
  length; the argument of `F` is length. `SQ.Plane` is the two-dimensional
  Euclidean space used for the Fourier transform and the plane integral.
  `erfcx_eq_exp_mul_erfc` identifies the integral definition of `erfcx`.
* `Triangular` uses the simple zero divisor. `triangular_iff_orbit` uses
  any one-flux triangular reference. `Compatible T` is containment of
  the period lattice in a rotation of the area-one triangular lattice.
  The lattice for `Interlaced` is specified by a pair of integers of
  norm `K`. `InterlaceGrid` requires distinct representatives, and the
  index calculation gives all cosets.

## Theorems

| Paper | Statement and proof | Details and supporting files |
| --- | --- | --- |
| Theorem 1 (`main`), thresholds | `Statement.Main`, `Paper.main` | `b₁_eq_moments`, `b₁_pos` in [Moments](ExactIntegration/Moments.lean); `b₂`, `Δ_FG_pos`, `b₂_pos` in [Square](ExactIntegration/Square.lean); `TriangularVortexLattices.ExactEnergy.collapseThreshold_eq_plane` in [Mixture](ExactEnergy/Mixture.lean). |
| 1(i) | `Paper.ground`, `Paper.minimum` | All cells, all phases, both descriptions of equality, and the fixed-phase attainment criterion. [Attainment](ExactFourier/Attainment.lean), [StabilityConclusion](ExactFourier/StabilityConclusion.lean). |
| 1(ii) | `Paper.square_comparison`, `Paper.above_crossing` | Both directions of the strict comparisons and the relative gap in `(0,0.0165)`. [PaperBounds](ExactIntegration/PaperBounds.lean), [SquareRelative](ExactIntegration/SquareRelative.lean). |
| 1(iii) | `Paper.collapse`, `collapse_theorem` | Boundedness iff `b ≤ b_c`, the unattained zero infimum at equality, `b_c(0)`, and arbitrarily negative energies. [Sharpness](ExactEnergy/Sharpness.lean), [PaperBounds](ExactIntegration/PaperBounds.lean). |
| Theorem 2 (`physical`) | `Statement.Physical`, `Paper.physical` | The positive scale has been divided out. Both unique roots and the four displayed intervals are included. `Paper.projected_ground` and `Paper.physical_crossings` also give the claims for the projected energy with the scale retained. [PhysicalEnergy](ExactIntegration/PhysicalEnergy.lean), [PhysicalNormalization](ExactIntegration/PhysicalNormalization.lean), [PaperBounds](ExactIntegration/PaperBounds.lean). |
| Theorem 3 (`stability`) | `Statement.Stability`, `Paper.stability` | The coefficient is `5/10^7`, also for the two separate multipliers with the indicated factors. `Paper.node_limit` derives node convergence from energy convergence. `node_gap_correlation_limits` treats compact closure and every cluster point in [NodeLimits](ExactFourier/NodeLimits.lean). `Circle` parametrizes the inverse rotations; the mixing law may depend on the cluster point. |
| Theorem 4 (`rep`) | `Statement.Rep`, `Paper.rep` | The whole closed window, the endpoint and interior conditions, classification for 3, 4, 7, the larger window at zero coupling, and the contact example for `α > 1`. [RepulsiveMinimum](ExactEnergy/RepulsiveMinimum.lean), [Conditions](ExactFourier/Conditions.lean), [Interlaced](ExactFourier/Interlaced.lean), [Repulsive](ExactEnergy/Repulsive.lean). |
| Theorem 5 (`att`) | `Statement.Att`, `Paper.att` | Every integer `K > 1`. Includes `threshold_gt`, `threshold_zero`, coincident triangular densities for strict attraction, the full critical classification and the two unbounded cases. [AttractiveThreshold](ExactEnergy/AttractiveThreshold.lean), [StrictAttraction](ExactEnergy/StrictAttraction.lean), [PaperBounds](ExactIntegration/PaperBounds.lean). |

## Other results

| Paper | Lean declaration | File and scope |
| --- | --- | --- |
| Proposition 2.1 (`pair`) | `density_fourier`, `schwartz_pairing` | [Model](Vortex/Model.lean), [SchwartzPairing](ExactFourier/SchwartzPairing.lean). Complex radial Schwartz tests, every allowable shift and absolute convergence. Representatives in the Euclidean plane may be chosen arbitrarily at the specified radii. |
| Lemma 2.2 (`lag`) | `B_nonneg`, `B_odd`, `B_triangular` | [PairDensity](Vortex/PairDensity.lean) and [Vanishing](ExactFourier/Vanishing.lean). Vanishing in all channels `6m+4`, including `4` and `10`. |
| Lemma A, §3.1 | `Paper.lemmaA` | [Main](Main.lean), [FourierInequalities](ExactEnergy/FourierInequalities.lean). The Laguerre multiplier is zero for `U` and nonnegative for `W`. |
| Table 1 and §5 | `single_threshold_table`, `thin_layer_pseudopotential_bounds`, `dysprosium_scale` | [Tables](ExactIntegration/Tables.lean). The numerical inputs for the experimental example are the quoted values. |
| §6.2, contact bound | `Paper.contact`, `Paper.compact_tests` | [Main](Main.lean). The constant is `Interpolation.Contact.sharpM` with the norm bound 424000; its supremum formula is `sharpM_eq` in [SharpContact](ExactIntegration/SharpContact.lean). The convergence result allows compactly supported twice continuously differentiable tests. |
| §6.2, Yu, Theorem 2 | `Paper.contact_rigidity`, `Paper.quantitative_distance` | [Main](Main.lean), [ContactTransfer](ExactIntegration/ContactTransfer.lean). Every compatible cell, with the given boundary phases. The two estimates use the factor `10⁻²⁰¹` and the fourth power of the shortest reciprocal length in triangular units. A closest state exists. |
| Yu, equation (2) | `Paper.projective_rigidity` | [RayDistance](ExactIntegration/RayDistance.lean). For each nonzero field the minimum over triangular rays and constant phases is attained. The bound on the Abrikosov ratio includes the comparison with `n⁻⁴` and `N⁻⁴`, where `n` is the exponent of the period quotient and `N` is the flux. Equality at the triangular value characterizes the triangular rays. |
| Lemma B, §7.1 | `Paper.lemmaB` | [Main](Main.lean), [FourierInequalities](ExactEnergy/FourierInequalities.lean). The conclusion holds at 3, 4, 7 and even for real scales at least 9. The two signs may use different positive amplitudes up to the stated cap. |
| Table 2 | `repulsive_window_table` | [WindowTable](ExactIntegration/WindowTable.lean). All nine intervals are rounded inward. |
| §7.1, equation `multierror` | `Paper.multierror` | [Main](Main.lean) combines the total-density and individual estimates for every `0 ≤ α ≤ 1`. The dual excess at the origin is retained in [MultiGap](Vortex/MultiGap.lean). |

## Proof details

The stated parameter ranges, constants, equality conditions and endpoints
of the five theorems agree with the paper. For Theorem 3, the proof of the
classification of limiting fields uses the fourth Laguerre moment. Its
vanishing gives a fourth-order equation for the holomorphic factor.
[HirotaClassify](ExactFourier/HirotaClassify.lean) classifies its solutions,
and [PlaneClassify](ExactFourier/PlaneClassify.lean) uses stationarity to
exclude nonzero decaying fields. The rotation law is obtained in
[CorrelationLimit](ExactFourier/CorrelationLimit.lean).

The two Fourier lemmas use real radial pairs satisfying the plane Fourier
identity. `SchwartzRadial` supplies a Schwartz map whose values are the
real radial profile embedded in the complex numbers. `AtNodes` records
the lower bound in the normalized variable and exact vanishing at every
positive interpolation node. In Lemma B both residuals are multiplied by
the positive amplitude before normalization.

The [finite verification](ExactEnergy/Verified.lean) connects the two
inverse enclosures, quadrature, solution rows, and all 76 Taylor intervals
to the analytic inequalities. Proposals are integer data. The equalities
and sign tests use kernel reduction. The interpolation and parameter
arguments extend those checks to all allowed real arguments.
For the longer computations [TaylorStrict](ExactCertificates/TaylorStrict.lean)
proves that evaluating the midpoint and radius at each step gives the same
bisection test. [TaylorFinal](ExactCertificates/TaylorFinal.lean) combines
all intervals. `Vortex.Repulsive.verified` supplies the scalar and
multicomponent certificates used in [Main](Main.lean).

For the distance estimate from [Yu, Theorem 2](https://doi.org/10.5281/zenodo.25158704),
[BandMass](ExactFourier/BandMass.lean) interpolates the first-shell
indicator. [BandLoss](ExactFourier/BandLoss.lean) first selects an
orientation by a Gram matrix estimate and then applies a second estimate
to translation residuals. [AdaptiveWidth](ExactFourier/AdaptiveWidth.lean)
chooses the second annulus width as a function of the loss.
[JointDistance](ExactFourier/JointDistance.lean) uses magnetic translation
completeness to control the distance to a joint eigenline.
[NodeDistance](ExactFourier/NodeDistance.lean) combines these estimates.
This proves the lower bound needed in §6.2; optimality of the exponent and
the sharper coefficient for homothetic cells are separate questions in Yu.
