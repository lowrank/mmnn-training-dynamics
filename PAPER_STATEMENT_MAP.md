# LaTeX statement map

> Historical migration notes below are preserved, including earlier open-gap
> assessments. For current written-out mathematical statements, actual Lean
> declaration names, and owning files, use [PAPER_THEOREM_INDEX.md](PAPER_THEOREM_INDEX.md).
> The completed main theorem is documented in [PAPER_MAIN_THEOREM.md](PAPER_MAIN_THEOREM.md).

`MMNN_GD.tex` has 39 named theorem, proposition, and lemma statements. The
intended final layout is one cohesive Lean module per paper statement (or a
small group of tightly coupled statements), plus reusable mathematical and
probability scaffolds, with fewer than 200 Lean source modules total. Every
module must own either a paper statement/proof step or a genuinely general
scaffold; a file boundary is not justified just because an intermediate lemma
can be named. Unexpected dependencies that make the module budget infeasible
must be identified explicitly. This is a migration map, **not** a claim that
every listed statement has an unconditional Lean proof.

## Main proof chain

| LaTeX label | Paper step | Current Lean boundary |
| --- | --- | --- |
| `thm: main` | Finite-width first hitting | `MainTheorem` and initialized headline modules prove conditional certificate-to-hitting implications; the unconditional quantified theorem is open. |
| `lem: decay` | Capture from trajectory conditions | Generic deterministic trajectory implication exists in `Trajectory`. |
| `lem: decay iii` | Capture from uniform spatial conditions | `Paper/StoppedTubeCapture.lean`, declaration `initializedMMNNStoppedRegionCertificate_of_fullEntryPaperTubeInputs`, owns the certificate assembly and derives the manuscript finite-horizon radius budget from `epsilon < E`, the logarithmic horizon, and the stopped-radius formula; callers no longer supply that scalar budget separately. Targeted `lake env lean` verification passes; the axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The full-entry event, entry descent, tube margin, curvature, and PL estimates remain explicit analytic inputs, so this is not yet the unconditional paper lemma. |
| `lem: readable effective dimension` | Shell effective dimension | `InitializationPostKickReadableEffectiveDimension.lean` reuses the equal-cell projection and hidden/outer derivative-energy bounds; the balanced cell count is now constructed internally. `strictReferenceCandidate_effectiveDimension_half_le_five_scale_on_upperShell` and its strict-complement trace corollary give the paper's `5 Lambda ell / qThird` bound on the measurable frozen-high upper shell. Targeted checks and standard-axiom audits pass. The selected-schedule probability of that sharp upper shell remains a separate open event obligation; this is not closure of the adaptive entry package. |
| `lem: readable target parametrix` | Population target parametrix | Existing ridge modules; shrinking actual-filter estimate still needed for entry. |
| `lem: readable target ridge` | Empirical target ridge | Empirical-to-population transfer exists; quantitative event calibration remains. |
| `lem: S op` | Uniform synthesis bounds | `eventually_initializationUniformSynthesisBounds` in `InitializationUniformSynthesisBounds.lean` proves the displayed sine/tangent operator and pointwise bounds simultaneously for every hidden curve, with failure at most `n^{-D}`. The finite Gaussian sphere-net threshold is scheduled at `n/(2r)`; self-absorption of the off-net error gives the manuscript's `2n/(3r)` row-covariance cap. The separate row-fourth wrapper remains available for downstream uses but is not needed here. Closed under the stated logarithmic-rank schedule. |
| `lem: net` | Uniform initialized Gaussian fields | Closed by `eventually_initializedGaussianFields_paperLemma` in `Paper/UniformInitializedGaussianFields.lean`: one measurable event has failure at most `n^{-D}`, and on it both vector and operator norms obey the TeX envelopes with `c_D = 100(D+20)`, uniformly over the full analytic curve class and source interval. `eventually_initializedGaussianFieldThresholds_le_paperEnvelope` absorbs the explicit finite-grid thresholds and `1/n` mesh loss. Direction-to-vector/operator-norm conversions now live in the shared `InitializationPostKickResponseMatrixPrimitive` scaffold and are reused by `Paper/EntryAmplitude`. The two edited paper modules and shared scaffold compile locally; theorem axiom audits report only standard axioms. |
| `lem: initial residual` | Initialized residual cap | Closed by `eventually_initializationPaperInitialResidualLemma` in `Paper/InitializedResidual.lean`, following the TeX proof: condition on the non-amplitude environment, apply the reusable conditional Gaussian synthesis tail from `InitializationSourceOutputConditionalTail.lean` (uniform Hilbert--Schmidt mass at most one), bound the bias and amplitude shell, and union the three tails. The event fails with probability at most `100(D+20)(log n)^{-D}`, and on it `|C₀|≤1`, `‖A₀‖≤2`, and `‖e₀‖≤100(D+20)√(log log n)`. The older exact residual-tail scaffold now calls the same shared source-tail lemma instead of duplicating its conditional-kernel proof. Both paper-facing and scaffold theorem axiom audits use only standard axioms. |
| `lem: readable shell renewal` | Uniform first-kick renewal | `Paper/ShellRenewal.lean` now proves `eventually_shellRenewal_manuscriptScaleReferenceFieldTail`: the global compactified-endpoint reference-field small-ball charge holds at the manuscript scale `4(log n)^(-D/3-9/20)` with failure at most `2(log n)^(-D)`. The proof uses the `O(log log n)` residual radius to discharge the cubic scalar term; targeted verification and axiom audit pass (standard axioms only). The file also assembles the quarter-power energy budget, proves the compactified coefficient-energy lower-tail charge `5(log n)^(-D)`, transfers it to a fixed endpoint under explicit caps, and owns the restricted-node and shared-event finite-grid reductions. `eventually_shellRenewal_actualChordScoreTail_canonicalSigma` now discharges the polynomial atlas scale for the scheduled per-endpoint actual-score bound. The endpoint threshold, upper-energy charge, and event over all of `Q_n` and the deterministic tube remain open. |
| `lem: T A_1` | Regular entry amplitude | Canonical result owner: `Paper/EntryAmplitude.lean`; `eventually_initializationPostKickTA1_paperLemma` now assembles all three displayed conclusions on one event, with failure at most `C_D (log n)^{-D}` and explicit `C_D = 100(D+20)`. The Lean class is represented by `analyticSineCurve c a ω β` with the paper's `‖c‖ + ‖a‖_F ≤ n^4` coefficient budget; source-`L²` response and pointwise operator norm are uniform over those coefficients. Amplitude displacement follows from the same residual event. This closes `lem: T A_1`; it does not close the later entry package or main theorem. |
| `prop: entry package` | First-update geometry, `E ≤ 2`, low residual | Conditional normalized-target energy theorem exists; mixed point-score tail, `1/16` correction, and shrinking low-filter residual remain. |
| `prop: kernel perturbation` | Spatial tangent-kernel motion | Transport ingredients exist; manuscript-scale joined bound needs audit. |
| `prop: regularity ball` | Jacobian and Hessian on one ball | `Paper/RegularityBall` proves sharp field-based Jacobian and pointwise Hessian components. Hidden-site/amplitude/row caps and scheduled event integration remain. |
| `thm: post entry closure` | Capture under radius-dependent tests | Generic stopped-region/candidate-segment closure exists; concrete tests remain. |
| `lem: final scalar check` | Compatible exponent choices | Several scalar comparisons exist, but no single unconditional closure of all tests. |
| `thm: scalar capture` | Capture after exponent selection | Conditional selected-horizon adapters exist; depends on entry and regularity closure. |

The existing analytic-core chord lower constant subtracts an `nH` error
from the score radius. Its required positive-margin premise is not supplied
by the Gaussian schedule used there; a cancellation-based post-kick chord
margin must be connected to the parametrix shell before this route can prove
the shrinking low-spectral target defect in `prop: entry package`.

## Other named statements to map during consolidation

The deterministic filter sequence is `lem: filters`, `lem: filter-perturb`,
`lem: reduction i`, `lem: Plow e_m`, and `lem: decay ii`.

The entry and covariance sequence is `lem: surrogate five nondegeneracy`,
`lem: exact kick lower`, `lem: exact kick upper`,
`lem: deterministic tube renewal`, `lem: entry split`,
`prop: readable adaptive field`, and `lem: sharp entry energy`.
The old--new covariance statement `lem: deterministic tube renewal` is
distinct from both exact-kick estimates and is owned by
`Paper/DeterministicTubeRenewal.lean`. Its proof follows the four steps in the
TeX proof rather than
restate assumptions: (1) compute the three population cross-block kernels,
(2) prove one direct-sum Hilbert--Schmidt deviation event over the deterministic
analytic tube net, (3) interpolate using the row second/fourth-moment bounds,
and (4) only then substitute the adaptive first curve. Existing mixed analytic
net results cover the scalar sine--sine kernel only; they do not close either
weighted cross block. The shared `PhaseLaw.lean`,
`ConditionalPhaseProduct.lean`, and `GaussianPhaseMoments.lean` provide
verified mixed-phase product averaging and the scalar centered-Gaussian
weighted sine moment. The existing initialized-row Gaussian/phase scaffold
`InitializationOuterWeightRowParametricGaussianPhase.lean` now proves its
coordinate-valued extension:
for a Gaussian row `W` with coordinate variance `v`,
`E[W_j sin(t Σᵢ aᵢ Wᵢ)] = v aⱼ t exp(-v t² Σᵢ aᵢ² / 2)`.
The paper-lemma owner now combines it with full-period phase averaging to prove
both coordinatewise weighted old--new kernel identities; the scalar sine--sine
identity is imported from the generic covariance module. Its
`renewal_population_exponential_prefactor_le` also formalizes the numerical
cancellation from a `5000 log n` margin when the remaining prefactor is at most
`n^2`. The exact identities are closed, but bounding and assembling the weighted
vector prefactors from the tube hypotheses into the required
Hilbert--Schmidt bounds remains part of Step 1. These edited proofs compile under
Lean 4.34.0-rc2 and their standard-axiom audits pass. The remaining work is that
quantitative Step 1 bound, Step 2 direct-sum concentration on the deterministic
tube net, Step 3 interpolation, and only then Step 4 adaptive substitution.
For `lem: exact kick lower`, `Paper/ExactKick.lean` owns
`measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le`. It applies
the rank-dimensional exact-score tail and literal simultaneous-update identity
to bound the first-step displacement, including diagonal chords; with the
manuscript expansion parameter this gives the stated kick lower bound after
normalization. The edited file compiles and its axiom audit reports only
standard axioms. Rank gap, shared-energy/calibration, mesh, and score-radius
conditions remain explicit, as does the shared-event complement charge; the
full scheduled probability ledger is not yet discharged here.
For `lem: exact kick upper`, `Paper/ExactKick.lean` now proves
`initialHiddenKickDisplacementDividedDifference_eq_amplitudePolynomial`: the
literal simultaneous-update chord score is exactly linear-plus-quadratic in
the initialized amplitudes, retaining the initialized residual dependence.
Targeted Lean 4.34.0-rc2 verification passes and the axiom printout contains
only standard axioms. The same owner now proves
`abs_exactScoreProjectedTraceShift_le_of_rowCovariance`, bounding the
deterministic centering shift from the row-covariance event at the
hidden-direction scale. This controls the trace term only; the dimension-free
degree-two moment, Sobolev, and chart-net steps remain open. The owner header
now explicitly lists all three tightly coupled labels it contains. The same
owner now proves
`measureReal_exactScoreProjectedCenteredQuadratic_abs_gt_le_innerKernelDerivative`:
for a fixed positive-order point-kernel derivative section, its centered
quadratic Gaussian tail follows from an explicit all-directions row-fourth
bound and Chernoff half-domain premise. Its matrix-mass argument uses the
existing signed-eigenvalue/Frobenius identity. The section tail compiles, but
is not yet uniform over the point/chord charts or derivative orders. The
reusable `InnerKernelRegularity` scaffold supplies the unit-frequency
point-section derivative envelope at every positive order (in particular
through order ten, as used by Sobolev). The chart-uniform Sobolev step, linear
plus quadratic tail, schedule of the row-fourth and half-domain events, and
dimension-free degree-two Gaussian moment control remain open; this is not
the uniform log-scale kick upper bound.
For `lem: surrogate five nondegeneracy`, a deterministic reference five-test
margin is now proved in
`Paper/SurrogateFiveNondegeneracy.lean`: compactness gives a
positive determinant floor for the limiting point chart, the cofinal
finite-width/rank theorem transfers that floor to the finite reference matrix,
and a trace bound yields the five-direction eigenvalue floor. The point-kernel
Hoeffding and point-reference arguments are now consolidated in this single
paper-lemma owner. It proves the uniform empirical-to-population tail on
`[-1,1]²` by a Cartesian grid transfer, with explicit charge
`(N+1)^2 * 2 * exp(-(n ε)^2 / (2 Σ σ²))`. For each fixed positive `N` and
`ε`, the exponential-decay scaffold makes that charge smaller than every
inverse width power eventually. The new
`initializationUniformFixedBlockHiddenChordProfile_abs_sub_limit_le_of_pointKernelGood`
turns that point-kernel good event into a deterministic finite-block chord
profile error `4n(ε+8/N)`, uniformly in both source points; targeted verification
and its axiom audit pass. What remains is to choose `N` and `ε` at the paper's
margin scale and transfer this uniform scalar control to a fifth-singular-value
floor for the actual random compressed-phase point field. This differs from the
deterministic limiting triple-kernel reference floor just proved. These point
estimates are distinct from the divided-difference/chord estimates and are
required before a one-dimensional point-score small-ball net can close shell
renewal.

The explicit theorem
`exists_pos_uniform_compactifiedTripleKernelFiveTestMatrixLimit_eigenvalue_lower`
now extends the deterministic limiting reference-matrix eigenvalue floor
across the full compactified chord chart, including the diagonal. It does not
give the required finite-width random compressed-phase operator margin.

The next exact operator substep is now in the same owner: for both the actual
limiting point section and every actual compactified chord section, including
the diagonal, `limitingKernelMultiplicationSandwich_injective_*` proves
injectivity of `K M_v K` on continuous source data from strict positivity of
the limiting kernel action and almost-everywhere nonvanishing of `v`. This
establishes infinite rank of that composition, but not a quantitative lower
bound on its fifth singular value. The paper's positive-square-root operator
on `L²`, a uniform quantitative margin over the compactified chart, and the
finite-width transfer remain separate obligations. The result is therefore
recorded as one proof step in this lemma owner, not as closure of the lemma.

The same canonical owner now contains the finite-fibre Gaussian step
`exists_measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_kernelAdapted_det_pos`.
Given a positive adapted five-row Gram determinant at one frozen environment
and section, it derives a genuine positive fifth singular value and the
corresponding fifth-power small-ball bound for the reference-cosine energy.
This is the fixed-fibre exposed-Gaussian-directions step only: the random
determinant event still needs to be charged, and the estimate is not uniform
over the two-dimensional chart or the adaptive curve class.

The auxiliary library statements are `lem: response transport`,
`lem: operator facts`, `lem: gaussian quadratic concentration`,
`lem: uniform gaussian small ball`, `lem: Phi_r`, `lem: Bern`,
`lem: gauss`, `lem: gauss ii`, `lem: row fourth`, and `lem: analytic net`.

## Acceptance rule for source modules

For each paper statement, record the exact Lean theorem, its concrete event
and parameter schedule, the targeted build result, and an axiom audit. A
conditional theorem is marked conditional until every premise used by the
LaTeX proof is discharged. New files should target one of these labels or a
reusable scaffold; a wrapper that only renames assumptions is not progress.
Consolidation may then replace redundant legacy files without losing a
checked result.

This rule now applies to the active implementation, not only the proposed
end-state layout: new paper proofs belong in their `Paper/` statement owner;
short helpers stay in that file. A separate `Scaffold/` module is justified
only for a genuinely reusable result, and standard Mathlib/project results
must be imported rather than reproved. Do not add another flat, one-off
`MMNNTrain/Initialization*.lean` file. The existing flat modules remain a
legacy dependency layer during migration; consolidate a proof cluster only
after checking its importers and preserving the verified declarations.
Every migrated file should identify its LaTeX label (or reusable scaffold
purpose) in its module docstring and name the declaration that owns that
step.

For the surrogate-five lemma, the decomposition is the four-step proof in
`MMNN_GD.tex`: (1) establish a uniform fifth-singular-value floor for the
compressed phase covariance, (2) expose independent Gaussian amplitude
directions and apply the five-dimensional small-ball estimate, (3) control
the Gaussian-chaos upper tails, and (4) transfer decorrelation from a
deterministic curve class to the adaptive first curve. The exact initialized
one-row phase/Gaussian covariance is already proved by
`integral_outerFeatureRowPair_sine_affine_covariance_eq_gaussian` in
`InitializationOuterFeatureRowAffineGaussianCovariance.lean`; reuse it. The
current point-reference floor and scalar point-kernel concentration are only
inputs to step (1), not its operator-level conclusion. The next work belongs
to the single canonical owner `Paper/SurrogateFiveNondegeneracy.lean`, with
helpers kept local unless an independently reusable operator-concentration
result is actually needed. In particular, do not substitute scalar kernel
Hoeffding bounds for uniform Hilbert--Schmidt/operator convergence of the
compressed covariance operators.

There is also a separate chord-only route in the legacy dependency layer:
`exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank_quarterRank`
and `exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_quarterRank`
can use the same quarter-rank schedule. Together with
`measure_frozenReferenceCosineCompactifiedField_continuumSmallBall_le_canonical`,
they give a scheduled fifth-margin/cubic small-ball package for the
`frozenReferenceCosineCompactifiedField`. This is not the manuscript's
compressed-phase field `Y_v`, and it does not cover the point chart, so it is
not counted as closing `lem: surrogate five nondegeneracy`. Importing the
package into the current paper owner also creates a cycle through
`InitializationFrozenHiddenTaylorCosineKernelAdaptedQuantitativeMargin`; a
dependency refactor is required before consolidation.

For `lem: Bern`, `Scaffold/HilbertBernstein.lean` currently proves the
dimension-free Chernoff conversion from a cosh-norm MGF bound, including the
manuscript's optimized Bernstein radius and exponent. It now also proves a
series-based convexity inequality for `cosh (t * sqrt q)`, the exact geometric
term bound from the manuscript's all-orders moment hypothesis, and a
nonzero-radius radial Hessian quadratic-form bound. The new
`hilbertBernstein_momentSeries_le_geometric` gives the finite-sum bound, and
`hilbertBernstein_infiniteMomentSeries_le_geometric` upgrades it to the full
nonnegative series using Mathlib's geometric summability. Targeted Lean
4.34.0-rc2 verification and axiom audits for these declarations pass (standard
axioms only); no `sorry`,
`admit`, or custom axiom is used. A search of the pinned Mathlib found no
dimension-free Hilbert-norm Bernstein theorem with these all-orders moment
hypotheses, so the existing scalar Chernoff results do not close this gap.
This remains a reusable scaffold substep, not the full Hilbert-space Bernstein
lemma. The radial second-derivative estimate now includes the origin by a
direct affine-line calculation. Taylor's integral-remainder bound, centering,
interchanging the random cosh series with expectation, and iterating the MGF
over independent Hilbert-valued summands remain open.

## Canonical module boundaries

The source tree currently has 2,293 Lean modules (9 under `Paper/`, 1 under
`Scaffold/`), far more than the 39 named paper statements and the under-200
target. This is a source-organization migration backlog, not evidence of 2,291
independent mathematical results. The following is the desired paper-facing
layout: each file owns the theorem(s) named in its first column and their
tightly coupled proof, while only genuinely reusable, paper-independent
results live under `Scaffold/`. These are target paths, not a claim that the
current declarations have already been migrated or re-proved there. The
remaining legacy modules are retained only while declarations or importers
still depend on them; each consolidation must preserve checked results and
stay within the total module budget.

| LaTeX statement(s) | Canonical module |
| --- | --- |
| `thm: main` | `Paper/MainTheorem.lean` |
| `lem: decay` | `Paper/TrajectoryDecay.lean` |
| `lem: readable effective dimension` | `Paper/EffectiveDimension.lean` |
| `lem: readable target parametrix` | `Paper/TargetParametrix.lean` |
| `lem: readable target ridge` | `Paper/TargetRidge.lean` |
| `lem: filters`, `lem: filter-perturb`, `lem: reduction i`, `lem: Plow e_m` | `Paper/SpectralFilters.lean` |
| `lem: decay ii`, `lem: decay iii`, `thm: post entry closure` | `Paper/StoppedTubeCapture.lean` |
| `lem: S op` | `InitializationUniformSynthesisBounds.lean` |
| `lem: net` | `Paper/UniformInitializedGaussianFields.lean` |
| `lem: initial residual` | `Paper/InitializedResidual.lean` |
| `lem: readable shell renewal` | `Paper/ShellRenewal.lean` |
| `lem: surrogate five nondegeneracy` | `Paper/SurrogateFiveNondegeneracy.lean` |
| `lem: exact kick lower`, `lem: exact kick upper` | `Paper/ExactKick.lean` |
| `lem: deterministic tube renewal` | `Paper/DeterministicTubeRenewal.lean` |
| Step 1 input for `lem: deterministic tube renewal` (coordinate-weighted row sine moment) | `InitializationOuterWeightRowParametricGaussianPhase.lean` |
| Step 1 population cross-kernels for `lem: deterministic tube renewal` | `Paper/DeterministicTubeRenewal.lean` (the canonical owner; proofs moved out of the generic covariance module) |
| `lem: T A_1` | `Paper/EntryAmplitude.lean` |
| `lem: entry split` | `Paper/ConditionalEntrySplit.lean` |
| `prop: readable adaptive field` | `Paper/AdaptiveEntryField.lean` |
| `lem: sharp entry energy` | `Paper/EntryEnergy.lean` |
| `prop: entry package` | `Paper/EntryPackage.lean` |
| `lem: response transport` | `Paper/ResponseTransport.lean` |
| `prop: kernel perturbation` | `Paper/KernelPerturbation.lean` |
| `prop: regularity ball` | `Paper/RegularityBall.lean` |
| `lem: final scalar check`, `thm: scalar capture` | `Paper/FinalScalarSchedule.lean` |
| `lem: operator facts` | `Scaffold/OperatorFacts.lean` |
| `lem: gaussian quadratic concentration` | `Scaffold/GaussianQuadraticConcentration.lean` |
| `lem: uniform gaussian small ball` | `Scaffold/GaussianSmallBall.lean` |
| `lem: Phi_r`, `lem: gauss`, `lem: gauss ii`, `lem: row fourth` | `Scaffold/OuterGaussianRows.lean` |
| `lem: Bern` | `Scaffold/HilbertBernstein.lean` |
| `lem: analytic net` | `Scaffold/AnalyticCurveNet.lean` |
| Polynomial-times-exponential inverse-power comparison (generic scaffold) | `Scaffold/PolynomialExponentialDecay.lean` (currently `PolynomialExponentialNatDecay.lean`) |

The first consolidation under this policy is complete: the compactified
inner-kernel chord scaffold now owns its endpoint derivative formulas,
ten-test jet, and joint-continuity results in
`MMNNTrain/InnerKernelCompactifiedChord.lean`. The former
`InnerKernelCompactifiedChordJoint.lean` duplicated a module boundary for
proof steps that share the same definitions and consumers; it was removed
after redirecting its four direct imports. This is a scaffold consolidation,
not a new paper theorem or a change to the theorem's proof assumptions.

A second consolidation moves the source-interval/interior partition lemma
into `InitializationPostKickPopulationGaussianConcreteL2Defect.lean`, its sole
consumer. The separate partition module did not state a paper result or an
independent reusable theorem; the owner now imports the boundary-layer
definition directly.

A third consolidation moves the two restricted-node score bounds into
`Paper/ShellRenewal.lean`, their sole consumer. They depend on the same frozen
energy band and atlas estimate as the shared-event grid reduction, so a
separate file only split one paper proof cluster across an import boundary.

This layout is deliberately not one file per auxiliary line or per tactic.
Short helpers belong beside the paper theorem that consumes them; they become
a scaffold only when their statement is independent of the MMNN proof and has
multiple real consumers. No new file should be created just to rename a
premise or relay a theorem through another import layer.

Migration is incremental and dependency-preserving: first record the current
declaration and reverse-import set for a target row, then consolidate one
logical cluster, update its consumers, and directly verify only the edited
Lean files under Lean 4.34.0-rc2. Remove a legacy source file only after its
declarations have a checked home and its reverse imports are gone. Until then,
the target table describes the architecture to converge to, not completed
consolidation.

### Measured migration scope (2026-09-26)

A static scan of the current source imports finds 2,292 project Lean modules.
The transitive internal-module closure of the eight current `Paper/` owners is
1,433 modules; the certificate-only `InitializedMainTheorem` bridge by itself
has a 29-module closure. Another 859 modules are outside the current `Paper/`
owners' closure. These counts measure the present source graph, not a
mathematical lower bound: the paper owners still import legacy chains of small
proof-step files, so many declarations can be retained while their helpers are
consolidated into the actual lemma owner.

The migration budget is fewer than 200 source modules total: at most one
paper-facing owner per LaTeX statement (fewer where tightly coupled labels
share an owner), plus only the common model and genuinely reusable scaffold
modules. The sequence is: (1) record each theorem's exact Lean declaration,
direct dependencies, and reverse importers; (2) move consumer-local steps into
the canonical LaTeX owner, preserving theorem statements and public names;
(3) retain a shared scaffold only when multiple paper owners use a
paper-independent result; and (4) retire a legacy file only after its checked
declarations have moved and no imports remain. Each cluster is verified at the
edited-file level before proceeding. Thus a lower file count is an explicit
refactoring target, not a claim that the current 1,433-module closure is
already minimal or that the headline proof is complete.
