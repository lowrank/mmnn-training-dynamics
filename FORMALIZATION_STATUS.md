# Formalization status: verified implementation boundary

### Fine-shell half-ridge Gaussian charge scheduled (checked 2026-09-29)

`InitializationPostKickSharpEntryGaussianScalarSchedule.lean` calibrates the
half-ridge resolvent directly: for covariance cap `κ ≤ 1/256`, it chooses
reference ridge `sqrt κ` and threshold `(4/9)/(κ + sqrt κ / 2)`. The
`κ/(sqrt κ / 2)` Chernoff-domain condition and radius-transfer budget hold,
while the exponent is at most `-1/(200 sqrt κ)`. Its canonical splice
consumes the localized candidate energy tail without an extra caller-supplied
energy-failure charge. `InitializationStrictLocalizedCovarianceFineReferenceGaussianTail.lean`
then installs that exact half-ridge event on the existing fine shrinking
shell; its covariance cap and Gaussian charge give an eventual localized
energy failure at most one `logarithmicTailTolerance`. Both edited Lean owners
pass direct Lean 4.34.0-rc2 checks with one worker and report only standard
axioms. The shell-selection failure is still separate, as are the common
capture-event intersection and the source/complement/Hilbert charges, so the
audited package ratio remains 3/14 (21%).

### Complete-row-law Bernstein MGF (2026-09-27)

The Hilbert renewal row now has a parameterized, quadratic-in-tilt Bernstein
MGF bound, rather than only a fixed-tilt exponential-norm bound. Reusing the
existing complete phase/weight `HasLaw` and finite-product row-array law, the
paper-facing row module proves the finite-product cosh-MGF bound both under
`Measure.pi` and under the initialized full row-array law. Its one-row variance
constant is `128 * (2 * exp (7/4))`, with linear scale `8`; the product factor
is formally simplified to `exp (n * sigmaSquared * t^2 / (2 * (1 - 8*t)))`.
Both changed Lean sources pass direct Lean 4.34.0-rc2 checks
with at most two threads. No project-wide build was run. The optimized
Chernoff specialization now gives the fixed-curve tail `2 * exp (-x)` at the
radius `sqrt (2 * n * sigmaSquared * x) + 16*x`, with `sigmaSquared =
128 * (2 * exp (7/4))`. The row owner now also union-bounds the fixed-curve
Hilbert tail over any finite deterministic family of separated curve pairs,
with failure at most `|I| * 2 * exp(-x)`; this edited module passes a targeted
Lean 4.34.0-rc2 check. It now also centers arbitrary deterministic curve pairs
by their exact initialized-law row mean, so the product MGF and Chernoff tail
need no separation at net centers. `Paper/DeterministicTubeRenewalHilbertGrid.lean`
instantiates that result on the existing Taylor-coefficient grid and reuses the
manuscript's renewal entropy schedule to obtain the `exp(-n^(1/5)/4)` grid-tail
bound, retaining the old endpoint-mesh factor as slack. Both row and grid
targets pass direct Lean 4.34.0-rc2 checks with at most two threads; no
project-wide build was run. The product-law tail now transports to the literal
initialization measure through the proved law of the complete outer-row array.
The remaining gaps in this branch are samplewise grid interpolation via the
empirical tube-Lipschitz event and adaptive substitution.

### Hilbert-valued renewal concentration scaffold (2026-09-27)

Reuse-first progress: the existing `InitializationOuterRowEnergyChiSquareTail.lean`
now publicly exposes its exact initialized-row energy Laplace transform and
integrability theorem; the edited owner passes a targeted Lean 4.34.0-rc2
check. `Scaffold/HilbertBernstein.lean` now proves the radial cosh Taylor
remainder, the all-orders scalar moment-series bound, the centered one-step
cosh-MGF estimate, and Chernoff conversion. `Scaffold/HilbertBernsteinProduct.lean`
separately proves finite-product iteration from one-step bounds and now has a
finite-net-to-tube transfer with the finite-union probability bound; both
scaffold targets pass direct checks. The existing
`Paper/DeterministicTubeRenewal.lean` owner also packages the exact weighted
old--new population cross-kernel vector and its `n^(-21)` envelope; that target
passes a direct check.

This is not yet the paper's full `lem: Bern` or deterministic-tube renewal.
`InitializationOuterRowEnergyMomentBounds.lean` now converts the exact
chi-square Laplace transform into all-order factorial moments of the actual
outer-weight row energy, and passes a direct source check. The new
`Paper/DeterministicTubeRenewalHilbertRow.lean` packages all three old--new
blocks as one Euclidean direct-sum-valued `L²(I²)` row and proves its norm is
bounded by `1 + 2‖W‖`; that target also passes a direct source check. The
row now depends continuously on the sampled phase/weight vector in `L²`, and
the actual initialized row map is measurable. The compact-source row family is
now Bochner integrable under the initialized law, with its norm controlled by
the integrable outer-row energy. Under positive chord separation, its
continuous-function-space mean is identified with the exact three-block
Gaussian population field, and the canonical map into `L²(I²)` identifies the
mean of the actual Hilbert--Schmidt row. The centered actual row now has a
rank-uniform exponential norm moment, and its all-order moments instantiate the
generic Hilbert one-step cosh-MGF theorem with `K = 2 exp(7/4)` and tilt
`1/16`. The finite-product row-pair MGF, Chernoff tail, arbitrary
finite-family union, and existing Taylor-grid renewal-schedule bound are now
proved. Its finite-grid tail is now transported into the paper's initialized
event ledger by the existing complete-row-array pushforward theorem.
Samplewise grid-to-tube interpolation, adaptive substitution, and the
unconditional main theorem remain open. Verification was file-targeted with at
most two CPUs; no umbrella build was run.

### Actual two-block kernel transport (2026-09-26)

`InitializationPostKickNormalizedKernelTransport.lean` now has the reusable
finite-column synthesis estimate in normalized source `L²`: operator norm is
bounded by the square-sum of column norms, and synthesis displacement by the
square-sum of column displacements. The amplitude block is bounded by `√n`;
its movement now uses the existing projected-row theorem at the manuscript
scale `dρ = 2√(n/r)ρ`. The regularity event's row-fourth component exposes the
needed aggregate covariance cap `2n/r`, so this does not add a probability
charge or rely on the coarser per-row `ℓ¹` chord estimate. For the hidden block,
each hidden-weight column displacement is bounded by its matching hidden-bias
column, so the full displacement is reduced to the aggregate hidden-bias
response energy with factor `√(n+1)`.

The existing trainable-ball hidden-site estimate has also been extracted as
`hiddenCurve_trainableBall_energy_le_of_centerEnergy` and reused by the
regularity proof, removing its duplicate square-expansion argument. The
localized matrix-field transport now derives both the hidden-site interpolation
path and the hidden-coordinate displacement from a trainable-ball bound, then
reuses the existing event-to-response-energy theorem. The path-transfer gap is
closed at this interface; the row covariance scale, directional fourth
moment, center amplitude, and center-site caps remain explicit inputs. The hidden block's
absolute norm is now also reduced to the same response field: its `n+1`
columns cost at most `√(n+1)` times the source-`L²` bias-response norm, and the
existing first-field ball event supplies a uniform absolute bound throughout
the ball. The conditional assembly
`norm_normalizedL2TangentOperator_sub_le_of_firstAndMatrixFieldBallEvents`
now uses the TeX scale for `d`; the separate calibration
`R(n+1) ≤ 4n²/r` is immediate for the regularity-event value `R=2n/r` and
`n≥1`. It concludes `8d + 4u(2L+u)` from the actual first-field,
matrix-field, and row-fourth bounds, without free synthesis-operator
hypotheses. What remains is to fit `T,H,Q,F,MΔ` and the center/site caps to
the manuscript's `L₁,uρ` schedule scales and combine the event charges. Both
edited Lean owners pass direct Lean 4.34.0-rc2 source checks, and the new
declarations' printed axiom lists contain only
`propext`, `Classical.choice`, and `Quot.sound`. This still does not prove the
unconditional stopped kernel-movement hypothesis or the main theorem.

### Reuse-first exact-score and Bernstein checkpoint (2026-09-26)

The existing `Paper/ExactKick.lean` owner now assembles a fixed-section tail
for the literal projected score from the already implemented polynomial
decomposition, row-covariance linear variance and trace bounds, Gaussian
amplitude tail, and centered quadratic Chernoff estimate. The edited owner
passes a direct Lean 4.34.0-rc2 check with only standard axioms; no new helper
module was introduced. The theorem still assumes the row-covariance and
directional fourth-moment bounds and a trace/schedule fit, and is pointwise in
the frozen environment and test section. It does not prove the chart-uniform
tail, the complete shell renewal event, or the unconditional main theorem.

The Hilbert-Bernstein audit likewise found no directly reusable Mathlib theorem
for the paper's independent Hilbert-valued summands. The existing scaffold
already has the moment-series summation, radial second-derivative estimate,
and norm-cosh Chernoff conversion. The shortest remaining route is to use
Mathlib's independent-integral factorization and finite-sum independence,
then its nonnegative-series integral interchange to derive the missing
cosh-MGF; the Taylor regularity/integral-remainder bridge is still open.

## What is proved in Lean

The modules below compile with Lean `v4.34.0-rc2` and Mathlib
`v4.34.0-rc2`.

### Latest proof-chain checkpoint (2026-09-25)

The paper-facing `prop: regularity ball` chain now has a scheduled event
bridge: the joint first/matrix-field and outer-row moment event is measurable
and has failure at most `14 * logarithmicTailTolerance`. On the analytic core
event, the first post-entry center's hidden-site radius follows from the
full-entry point-energy and first-kick displacement bounds. Combining those
facts yields explicit Jacobian and network-Hessian bounds throughout the
post-entry ball, conditional only on the displayed deterministic fit of that
ball's hidden-site radius inside `2*n^5`.

Separately, the candidate-line first-exit/half-descent theorem now consumes
`NetworkRegularityOnTrainableBall` directly, matching the paper's result
interface rather than rebuilding coordinatewise caps. The changed event,
core-cap, descent, and canonical regularity modules pass targeted Lean checks;
the canonical regularity target's dependency build completed successfully.
Still open are the scheduled radius-fit and scalar stability/movement
inequalities, their combination with the analytic-core probability ledger,
and the unconditional main theorem. This checkpoint is not an end-to-end
completion claim.

### Population Gaussian parametrix milestone (2026-09-22)

The manuscript's population-parametrix construction is now proved for the
literal post-first-kick hidden curve on the compactified chord lower/upper
events.  The new `InitializationPostKickPopulationGaussian*` modules prove
the exact covariance rescaling and `1/4` normalization, reciprocal tangent
mass, hard-cutoff measurability and `MemLp 2`, local Taylor/profile error,
uniform Gaussian moments and tails, endpoint-layer control, the concrete
interior pointwise defect, and finally
`norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le`.
The final bound has explicit local-moment, two-sided-tail, and boundary-layer
terms and contains no abstract covariance-defect premise.  Targeted builds of
the edited leaf modules pass under Lean `v4.34.0-rc2`; this is not a full-project
build.  The next theorem-level gap is the empirical stopped-shell covariance
transfer which turns this population right inverse into the finite-width ridge
used by the adaptive reconstruction and stopped-dynamics argument.

| Manuscript component | Lean artifact | Status |
| --- | --- | --- |
| Fixed/trainable MMNN architecture and rank factorization | `Architecture.lean`, `outerPhase_expanded` | proved |
| Deterministic finite-width synthesis bounds | `NetworkBounds.lean`, `abs_network_le_outputBias_add_amplitudeSum` | proved from `|sin| ≤ 1` |
| Four-block Euclidean/Frobenius geometry | `TrainableSpace.lean`, `TrainableMetric.lean` | proved, including the true Euclidean endpoint-to-path-length bridge |
| Directional population-gradient contract | `GradientInterface.lean`, `IsPopulationGradientAt` | defined; population integral/coordinate calculation remains open |
| Pointwise MMNN first variation on every affine parameter line | `FirstVariation.lean`, `hasDerivAt_network_parameterPerturb_along` | proved |
| Pointwise residual-square derivative | `ResidualFirstVariation.lean`, `hasDerivAt_residual_sq_parameterPerturb_along` | proved |
| Tangent feature / Euclidean pairing identity | `TangentAlgebra.lean`, `networkFirstVariation_eq_trainableInner` | proved |
| Deterministic tangent-feature envelopes | `TangentBounds.lean`, `abs_hiddenTangentCoefficient_le` | proved from finite sine/cosine bounds |
| Joint first-variation regularity and base pairing integrability | `VariationRegularity.lean` | proved |
| Tangent-coordinate regularity and pairing integrability | `TangentIntegrability.lean` | proved |
| Compact-source uniform domination | `CompactDomination.lean`, `exists_integrable_const_norm_bound_on_unitSquare` | proved for every jointly continuous integrand |
| Normalized source integral scalar envelope | `NormalizedIntegralBounds.lean`, `abs_integral_normalizedIntervalMeasure_le_of_abs_le` | proved once from Mathlib's norm-integral inequality and unit source mass |
| Differentiation-under-integral route | `PopulationDerivativePlan.lean`, `hasDerivAt_normalizedIntegral_of_dominated_loc_of_deriv_le` | Mathlib theorem specialized and instantiated for the concrete line residual |
| Concrete population-loss directional derivative | `PopulationLossDifferentiability.lean`, `hasDerivAt_populationLoss_parameterPerturb` | proved for every continuous target |
| Coordinatewise population gradient and tangent pairing | `PopulationGradient.lean`, `trainableInner_populationGradient` | proved for every continuous target |
| Concrete population-gradient interface | `PopulationGradientTheorem.lean`, `isPopulationGradientAt_populationGradient` | proved for every continuous target |
| Concrete scheduled MMNN population-gradient run | `ConcreteRun.lean`, `concreteScheduledMMNNRun_gradient_interface` | proved at every iterate |
| Exact first population-gradient update and induced hidden kick | `FirstStepAlgebra.lean`, `outerPhase_populationGradientStep` | proved algebraically; shell estimates remain open |
| Exact finite-feature hidden kick kernel identity | `FirstStepKernel.lean`, `hiddenCoordinate_populationGradientStep_eq_integral_innerKernel` | proved for nonzero width; shell estimates remain open |
| Literal post-kick population Gaussian parametrix | `InitializationPostKickPopulationGaussianConcreteInteriorDefect.lean`, `InitializationPostKickPopulationGaussianConcreteL2Defect.lean`, `norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le` | proved on the concrete full-entry and uniform compactified-chord events, with explicit local, Gaussian-tail, and boundary errors; empirical finite-width covariance transfer remains open |
| Finite inner-feature kernel Gram structure and sine bounds | `InnerKernel.lean`, `innerKernel_gram_nonneg` | proved; includes `|innerKernel| ≤ 2` at positive width |
| Inner-kernel source chord control | `InnerKernelCrossBounds.lean`, `abs_innerKernel_sub_left_le_of_abs_innerFrequency_le_one` | proved as a one-Lipschitz bound in either source variable under unit-bounded frequencies |
| Inner-feature chord control | `InnerFeatureLipschitz.lean`, `abs_innerFeature_sub_le_of_abs_innerFrequency_le_one` | proved from Mathlib's sine Lipschitz bound |
| Hidden-curve and outer-phase chord control | `HiddenCurveLipschitz.lean`, `abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one` | proved as exact finite weighted-sum bounds |
| Outer-feature chord control | `OuterFeatureLipschitz.lean`, `abs_outerFeature_sub_le_weighted_hidden_sum_of_abs_innerFrequency_le_one` | proved as an exact finite upper chord bound under unit-bounded inner frequencies |
| Full-network chord control | `NetworkChordBounds.lean`, `abs_network_sub_le_weighted_outer_hidden_sum_of_abs_innerFrequency_le_one` | proved as an exact finite output chord bound under unit-bounded inner frequencies |
| Inner-kernel continuity and compact-source integrability | `InnerKernelRegularity.lean`, `continuous_innerKernel_joint` | proved; shell bounds remain open |
| Finite tangent Gram kernel and positive semidefiniteness | `TangentKernel.lean`, `tangentKernel_quadraticForm_eq_trainableNormSq` | proved |
| Tangent-kernel diagonal envelope | `TangentKernelBounds.lean`, `tangentKernel_diagonal_le` | proved from finite tangent-feature envelopes; uniform stopped-ball control remains open |
| Uniform-coordinate tangent diagonal envelope | `InitializationTangentBounds.lean`, `tangentKernel_diagonal_le_uniform_outputAmplitude_outerWeight` | proved from output-amplitude and outer-weight coordinate bounds |
| Tangent-kernel cross envelope | `TangentKernelCrossBounds.lean`, `abs_tangentKernel_le_average_diagonal` | proved from the finite PSD Gram identity |
| Uniform tangent-kernel cross envelope | `UniformTangentKernelBounds.lean`, `abs_tangentKernel_le_uniform_outputAmplitude_outerWeight` | proved from uniform coordinate bounds and the diagonal envelope |
| Population-gradient tangent energy identity | `TangentEnergyFubini.lean`, `residualTangentKernel_product_integral_nonneg` | proved as a nonnegative exact product-measure kernel energy |
| Concrete tangent-energy-to-PL bridge | `PopulationGradientPL.lean`, `populationGradient_pl_of_product_tangentKernel_energy_lower` | proved; only the model-specific product-energy lower bound remains |
| Source-faithful finite-product initialization law | `Initialization.lean`, `initializationProbabilitySpace` | defined from actual continuous uniforms and Mathlib Gaussians |
| Verified decoded initialization marginals | `InitializationMarginals.lean`, `initialization_outerWeight_hasLaw` | proved for representative uniform and Gaussian coordinates; concentration remains open |
| Initialization coordinate independence and pair laws | `InitializationIndependence.lean`, `initialization_pair_hasLaw` | proved from Mathlib's finite product measure |
| Coordinate exclusion interface | `InitializationCoordinateExclusion.lean`, `initialization_coordinate_indepFun_measurable_otherStatistic` | proved: one coordinate is independent of every measurable statistic of the complete complementary coordinate tuple; it applies only after proving that the statistic excludes that coordinate |
| Initialized amplitude-vector Gaussian law | `InitializationAmplitudeGaussianVector.lean`, `initialization_outputAmplitudeVector_hasGaussianLaw` | proved: the complete output-amplitude block has its exact finite product Gaussian law and is jointly Gaussian; no random-projector or conditional assertion |
| Amplitude/environment product split | `InitializationAmplitudeEnvironment.lean`, `initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple` | proved: the full output-amplitude vector is independent of the tuple of every non-amplitude coordinate; no trained-curve measurability claim |
| Deterministic Gaussian amplitude images | `InitializationAmplitudeGaussianImages.lean`, `initialization_outputAmplitudeVector_hasGaussianLaw_prod` | proved: any deterministic continuous-linear image, and any fixed pair of such images, is jointly Gaussian; covariance-zero independence remains deferred to actual source projectors |
| Decoder invariance off the amplitude block | `InitializationNonAmplitudeInvariance.lean`, `decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates` | proved: the decoded fixed parameters, output bias, hidden biases, and hidden weights factor through the non-amplitude coordinates; the output-amplitude block is intentionally unconstrained |
| Canonical non-amplitude lift | `InitializationNonAmplitudeLift.lean`, `decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift` | proved: setting all amplitudes to zero and restoring the complementary tuple preserves the decoded fixed and non-amplitude trainable data |
| Initial features as environment-measurable scalars | `InitialFeatureEnvironmentMeasurability.lean`, `measurable_initialOuterFeatureFromEnvironment` | proved: initial hidden coordinates and outer features have direct measurable finite-tuple formulas and exactly recover the decoded initial features |
| Initial amplitude-linear field split | `InitializationAmplitudeLinearFields.lean`, `initialHiddenCoordinate_populationGradientStep_eq_amplitudeFields` | proved: the raw initial residual and hidden response factor through two finite amplitude-linear maps and give the exact simultaneous first hidden kick; no compression, projector, or probability assertion |
| Initial output field in normalized `L²` | `InitializationAmplitudeL2Fields.lean`, `initialOutputAmplitudeL2LinearMap_apply_nonAmplitudeEnvironmentTuple` | proved: the environment-first sine field is a finite linear map into the existing normalized `L²` space and matches decoded outer-feature synthesis; the vector-valued response field remains pointwise only |
| Initial hidden response in coordinatewise normalized `L²` | `InitializationHiddenResponseL2Fields.lean`, `initialHiddenResponseL2VectorLinearMap` | proved: each cosine--outer-weight response coordinate and their finite vector are linear `L²` maps, recovering the hidden-bias tangent-coordinate representatives on samples; no Sobolev or singular-value structure |
| Paired initial normalized `L²` field | `InitializationAmplitudeL2Pair.lean`, `initialAmplitudeL2PairLinearMap_apply_nonAmplitudeEnvironmentTuple` | proved: the exact output/response pair is a finite continuous-linear map and recovers the decoded synthesis/tangent family; the `Lp` product has no installed Borel interface for a Gaussian-law claim |
| Initial affine residual in normalized `L²` | `InitializationResidualL2Field.lean`, `initialResidualL2Field_eq_residualL2_decodeInitialization` | proved: for each implemented trigonometric target, the environment offset plus initial output field is exactly the actual initialized residual; no entry-energy or conditional bound |
| Initial kick at the manuscript rate | `InitializationAmplitudeKickRate.lean`, `initialHiddenCoordinate_populationGradientStep_etaKick_eq_amplitudeFields` | proved: the nonzero-width normalized kernel identity has exact coefficient `sqrt r * Lambda` and the two initialized amplitude fields; no shell estimate |
| Finite Euclidean analysis of the initial field pair | `InitializationAmplitudeFiniteAnalysis.lean`, `initialization_outputAmplitudeVector_hasGaussianLaw_finiteAnalysis` | proved: every deterministic environment and finite `L²` test family gives a jointly Gaussian coefficient vector; no projection, approximation, or adaptive-family assertion |
| Finite analysis rank bound | `InitializationAmplitudeFiniteRank.lean`, `finrank_range_initialAmplitudeCoefficientPairLinearMap` | proved: analysis against `m` output and `m` response tests per hidden coordinate has rank at most `m (r + 1)`; no singular subspace, threshold, or lower singular-value assertion |
| Shifted-Legendre finite Gaussian analysis | `InitializationShiftedLegendreTests.lean`, `initialization_outputAmplitudeVector_hasGaussianLaw_shiftedLegendreAnalysis` | proved: Mathlib's shifted-Legendre polynomials provide fixed continuous normalized-`L²` test families and their joint finite coefficient law; no orthogonality, projection error, or Sobolev approximation assertion |
| Bounded-interval smooth-core `H^10` and finite-column HS norm | `BoundedIntervalSobolev10.lean`, `normalizedIntervalH10Norm_sq`, `normalizedIntervalH10JetHSNorm_sq` | proved: the first eleven normalized-`L²` derivatives of a `C^10` function form a finite Hilbert jet with exact squared norm, and finite column families have the required square-sum HS accounting; no weak-Sobolev completion, Legendre inverse inequality, Bernstein-ellipse tail, or operator-to-column identification |
| Algebraic shifted-Legendre degree span | `InitializationShiftedLegendrePolynomialSpan.lean`, `mem_span_realShiftedLegendrePolynomial_of_mem_degreeLE` | proved: after mapping Mathlib's integral shifted-Legendre polynomials to `ℝ`, the first `M + 1` span every real polynomial of degree at most `M`; the evaluation-to-`L²` membership bridge remains separate |
| Polynomial-to-`L²` Legendre membership | `InitializationShiftedLegendrePolynomialL2Span.lean`, `sourcePolynomialTestL2_mem_shiftedLegendreL2Subspace_of_mem_degreeLE` | proved: affine evaluation carries every degree-`≤ M` real polynomial into the exact scalar normalized-`L²` shifted-Legendre test subspace; no analytic error bound |
| Polynomial candidate pointwise/`L²` API | `InitializationShiftedLegendrePolynomialL2Span.lean`, `sourcePolynomialTestL2_coeFn_ae` | proved: the affine polynomial representative agrees almost everywhere with its pointwise function and preserves zero, addition, and scalar multiplication; it exactly recovers each existing shifted-Legendre test |
| Uniform polynomial error transfer | `InitializationShiftedLegendrePolynomialErrorTransfer.lean`, `norm_sub_sourcePolynomialTestL2_le_of_abs_sub_le` | proved: an everywhere (or a.e.) pointwise error bound from any scalar `L²` field to an affine polynomial candidate gives the same normalized-`L²` error, using only the source measure's unit mass; no analytic candidate is constructed |
| Taylor candidate and `L²` remainder interface | `InitializationSourceTaylorPolynomial.lean`, `norm_sub_sourceTaylorPolynomialTestL2_le` | proved: any explicit `(M+1)`-st derivative envelope `C` for a source component rescaled to `[0,1]` yields a degree-`≤ M` affine polynomial candidate and normalized-`L²` error at most `C / M!`; no nested-sine derivative envelope or `H^10` tail is asserted |
| Direct Taylor remainder to smooth-core `H^10` | `InitializationSourceTaylorH10Jet.lean`, `normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le` | proved: eleven pointwise derivative envelopes for an actual Taylor remainder yield its normalized bounded-interval `H^10` jet bound by their Euclidean sum; deriving useful source envelopes, a Legendre-projection comparison, the analytic rate, and the HS column sum remains open |
| Actual outer/response direct Taylor `H^10` tails | `InitializationOuterH10TaylorEnvelope.lean`, `normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le` | proved: for `10 ≤ M`, the explicit order-`M+1` Faà di Bruno envelope controls every differentiated Taylor remainder with its remaining factorial, and hence controls the smooth-core `H^10` norm of each actual output or cosine-response column; no Legendre projector comparison, simultaneous Hilbert--Schmidt sum, or `n^-20` rate is asserted |
| Geometric Cauchy direct Taylor `H^10` interface | `InitializationGeometricTaylorH10Tail.lean`, `normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_geometric_envelope` | proved: an explicit rescaled derivative envelope `A ell! q^ell` yields the direct-Taylor `H^10` tail with exact factor `q^(M+1)` and finite factorial loss; no analytic continuation or actual MMNN random envelope is asserted |
| Complex Cauchy-to-geometric envelope bridge | `InitializationComplexCauchyEnvelope.lean`, `hasRescaledCauchyTaylorCoefficientEnvelope_of_complex` | proved: Mathlib's higher-order Cauchy estimate transports an entire complex extension and uniform circle bound into the exact real rescaled derivative envelope used by the direct Taylor tail; no MMNN extension, random disk event, or outer-column estimate is asserted |
| Complex hidden-coordinate extension | `InitializationComplexHiddenExtension.lean`, `sourceTaylorRescaledComplexHiddenCoordinate_restricts` | proved: every initialized hidden coordinate has an explicit entire complex continuation whose rescaled real-axis restriction is exactly the existing source Taylor function; no complex circle bound, outer continuation, or random event |
| Complex outer-feature extension | `InitializationComplexOuterExtension.lean`, `sourceTaylorRescaledComplexOuterFeature_restricts` | proved: initialized outer phases and sine features have explicit entire complex continuations with their exact rescaled real-axis restrictions, ready for the Cauchy bridge; no complex circle bound, response extension, or probability claim |
| Complex outer-response extension | `InitializationComplexOuterResponseExtension.lean`, `sourceTaylorRescaledComplexOuterWeightCosineFeature_restricts` | proved: every initialized cosine--outer-weight response column has an explicit entire complex continuation with exact rescaled real-axis restriction; no complex circle bound or probability assertion |
| Outer-column Cauchy specialization | `InitializationComplexOuterCauchyEnvelope.lean`, `hasRescaledCauchyTaylorCoefficientEnvelope_outerFeature_of_complex` | proved: explicit source-rescaled complex circle bounds for actual output and response columns yield their exact geometric direct-Taylor envelopes through Mathlib Cauchy; the circle bounds and all probability claims remain hypotheses |
| Outer-column Cauchy-to-`H^10` tail | `InitializationComplexOuterCauchyH10Tail.lean`, `normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex` | proved: a radius-`R > 1` complex circle bound for an actual output or response column directly yields its finite-order direct Taylor `H^10` tail; no circle event, degree choice, or field aggregation is asserted |
| Complex hidden circle envelope | `InitializationComplexHiddenCircleEnvelope.lean`, `norm_sourceTaylorRescaledComplexHiddenCoordinate_le_of_norm_le` | proved: a hidden complex column is bounded by its bias plus its hidden-row `ℓ¹` weights and explicit imaginary-phase exponential, including the exact factor-two source-rescaling stretch; no probability, outer-circle, or rate conclusion |
| Complex sine envelope | `ComplexSineEnvelope.lean`, `norm_complex_sin_le_exp_abs_im` | proved: `‖sin z‖ ≤ exp |Im z|`, its radial corollary, and a finite weighted-sum version; no MMNN disk event or random bound |
| Finite-order geometric direct Taylor tail | `InitializationFiniteOrderGeometricTaylorH10Tail.lean`, `normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_finite_geometric_envelope` | proved: the same direct `H^10` tail uses only the order-`M+1` derivative envelope it actually consumes, avoiding an unnecessary all-orders premise; no actual MMNN coefficient bound or probability assertion |
| Affine-sine Taylor envelope | `InitializationAffineSineTaylor.lean`, `norm_sub_affineSine_sourceTaylorPolynomialTestL2_le` | proved: an affine sine has direct degree-`≤ M` Taylor candidate with normalized-`L²` error at most `|2 omega|^(M+1) / M!`; this treats the inner sine feature only, not the nonlinear outer composition |
| Weighted affine-sine Taylor envelope | `InitializationAffineSineSumTaylor.lean`, `norm_sub_affineSineSum_sourceTaylorPolynomialTestL2_le` | proved: a finite weighted sum has degree-`≤ M` Taylor candidate with normalized-`L²` error at most `(sum_j |a_j| |2 omega_j|^(M+1)) / M!`; this is the varying part of a hidden coordinate, but not its outer-sine composition |
| Actual hidden-coordinate Taylor envelope | `InitializationHiddenCoordinateTaylor.lean`, `norm_sub_hiddenCoordinate_sourceTaylorPolynomialTestL2_le` | proved: the MMNN hidden coordinate has the preceding weighted bound with its literal hidden weights and fixed inner frequencies; its bias cancels at every positive derivative order; this does not analyze the outer phase or sine |
| Actual outer-phase Taylor envelope | `InitializationOuterPhaseTaylor.lean`, `norm_sub_outerPhase_sourceTaylorPolynomialTestL2_le` | proved: the MMNN outer affine phase has degree-`≤ M` Taylor candidate controlled by its fixed outer row times the literal hidden-coordinate envelopes; this completes the linear layers but not `sin (outerPhase)` |
| Actual outer-feature Taylor envelope | `InitializationOuterFeatureTaylor.lean`, `norm_sub_outerFeature_sourceTaylorPolynomialTestL2_le` | proved: Mathlib Faà di Bruno gives a direct degree-`≤ M` Taylor candidate for `sin (outerPhase)`, with an explicit finite ordered-partition derivative envelope; no probabilistic coefficient event or simultaneous field tail is yet supplied |
| Actual cosine-response Taylor envelope | `InitializationOuterResponseTaylor.lean`, `norm_sub_outerWeightCosineFeature_sourceTaylorPolynomialTestL2_le` | proved: each `cos (outerPhase) * outerWeight` response column has the same ordered-partition envelope, scaled by its fixed outer weight, via an outer-bias `pi/2` shift; no simultaneous Hilbert-space tail is yet supplied |
| Actual columnwise Legendre tails | `InitializationOuterColumnLegendreApproximation.lean`, `norm_sub_outerFeature_shiftedLegendreL2StarProjection_le` | proved: Mathlib projection optimality transfers both direct Taylor remainders to the actual scalar shifted-Legendre projections for every output and response column; simultaneous Hilbert-space assembly is still open |
| Hilbert component-error assembly | `InitializationHilbertComponentAssembly.lean`, `norm_sub_sum_shiftedLegendreHilbertSingleLinearMap_le` | proved: an `L²` Hilbert field differs from arbitrary component candidates by at most the finite sum of component errors; this is a coarse direct bridge, awaiting one assembled degree-bounded `PiLp` candidate |
| Finite amplitude Taylor assembly | `InitializationFiniteTaylorAssembly.lean`, `norm_sub_sum_smul_sourcePolynomialTestL2_le` | proved: a finite scalar-amplitude combination of polynomial `L²` candidates has error at most the explicit amplitude-weighted sum of its column errors; it is a deterministic `ℓ¹` bridge with no Sobolev claim |
| Actual initialized amplitude field-coordinate tails | `InitializationAmplitudeTaylorField.lean`, `norm_sub_outerFeatureSynthesis_sourceTaylorPolynomialTestL2_le` | proved: the output synthesis and every genuine hidden-bias tangent-coordinate `L²` response synthesis inherit the explicit amplitude-weighted Taylor envelopes; finite-Hilbert candidate assembly and the random coefficient-event bound remain separate |
| Complete initialized Hilbert Taylor tail | `InitializationAmplitudeHilbertTaylorTail.lean`, `norm_sub_initialAmplitudeL2HilbertLinearMap_initializedAmplitudeTaylorHilbertCandidate_le` | proved: one explicit degree-`≤ M` candidate belongs to the exact `PiLp` shifted-Legendre subspace and bounds the genuine initialized amplitude Hilbert field by the output-plus-all-response Taylor envelope; entry-event coefficient control is supplied separately |
| Direct finite Taylor source compression | `InitializationDirectTaylorCompression.lean`, `finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertCompression` | proved: an environment-first map linear in standardized amplitudes assembles the actual output/response Taylor polynomials into the finite degree-`≤ M` Hilbert subspace, with rank at most `(r+1)(M+1)`; it is not the orthogonal Legendre projector and has no error, `H^10`, rate, or spectral-measurability claim |
| Source/direct-Taylor error identity | `InitializationSourceDirectTaylorBridge.lean`, `sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_eq_sum` | proved: the actual source `L²` map minus the direct finite Taylor compression is exactly the standardized finite amplitude synthesis of the concrete output/response Taylor-remainder columns, with the pointwise remainder identified almost everywhere; no `H^10` synthesis, probability, rate, or projection identity |
| Direct-Taylor Euclidean Gram and singular values | `InitializationDirectTaylorEuclideanGram.lean`, `card_support_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues_le` | proved: the Euclidean direct-Taylor compression has its exact `T†T` Gram, positivity/symmetry/kernel identities, rank budget, and Mathlib ordered singular values supported in at most `(r+1)(M+1)` positions; it is not a threshold-projector, measurability, tail, or comparison result |
| Direct-Taylor threshold subspaces | `InitializationDirectTaylorThresholdSubspaces.lean`, `sourceDirectTaylorThresholdSubspaces_sup_eq_top` | proved: the positive symmetric direct Gram yields high/small/null eigenspace submodules, their orthogonal projectors, top coverage, null-compression annihilation, and active rank at most `(r+1)(M+1)`; no environment measurability, spectral tail, contraction, or Legendre equivalence |
| Hidden Taylor-coefficient row law | `InitializationHiddenTaylorCoefficientLaw.lean`, `initialization_hiddenWeightRowVector_hasCondDistrib` | proved: every positive source-rescaled hidden Taylor derivative is a finite linear functional of one hidden-weight row, whose exact Gaussian law is independent of its complementary coordinate tuple and retained as a constant conditional distribution; no all-orders tail, complex envelope, outer-column law, or `H^10` bound |
| Fixed-order hidden Taylor derivative tail | `InitializationHiddenTaylorFixedOrderTail.lean`, `initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le` | proved: with deterministic fixed inner block, each positive source-rescaled hidden Taylor derivative has an exact finite sub-Gaussian variance proxy and two-sided probability tail from its Gaussian hidden-weight row; no random-fixed-block conditioning, order union, complex envelope, or outer composition |
| Zero-variance hidden Taylor tail branch | `InitializationHiddenTaylorZeroVarianceTail.lean`, `initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_eq_zero_of_varianceProxy_eq_zero` | proved: at nonzero width, a zero exact proxy forces every fixed-order hidden Taylor coefficient and derivative to vanish, making each strictly positive tail event null; no conditioning, union, circle, or outer claim |
| Uniform hidden Taylor derivative tail | `InitializationHiddenTaylorUniformVarianceTail.lean`, `initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le_four_pow_div_three` | proved: on unit-frequency support, a deterministic fixed block has the one-row, one-positive-order tail with explicit variance scale `4^m / 3`, including the zero-proxy branch; no randomized-block conditioning, union, circle, or outer claim |
| Uniform fixed-block finite hidden Taylor union tail | `InitializationHiddenTaylorUniformFiniteUnionTail.lean`, `initialization_fixedHiddenTaylorFiniteOrder_absTail_measure_le_four_pow_div_three` | proved: on unit-frequency support, all hidden rows and any finite collection of positive orders have the explicit finite union bound using `4^m / 3` for each order; no randomized-block conditioning, circle, or outer claim |
| Fixed-block finite hidden Taylor union tail | `InitializationFixedHiddenTaylorFiniteUnionTail.lean`, `initialization_fixedHiddenTaylorFiniteOrder_absTail_measure_le` | proved: for any finite collection of positive orders, a deterministic fixed block has the all-hidden-row finite union bound retaining each exact variance proxy; no randomized-block conditioning/support, circle event, or outer claim |
| Hidden Taylor variance envelope | `InitializationHiddenTaylorVarianceEnvelope.lean`, `sourceRescaledHiddenTaylorVarianceProxy_le_four_pow_div_three` | proved: at nonzero width on unit-frequency support, each positive source-rescaled hidden Taylor derivative has variance proxy at most `4^m / 3`; this is only the deterministic scale input for a conditional tail, not conditional transport, an order/net union, a circle event, or an outer claim |
| Actual-initialization hidden Taylor variance envelope | `InitializationUniformFixedHiddenTaylorVarianceEnvelope.lean`, `ae_sourceRescaledHiddenTaylorVarianceProxy_decodeInitialization_le_four_pow_div_three` | proved: the same `4^m / 3` variance envelope holds almost everywhere for decoded initialized fixed blocks, by the simultaneous unit-frequency support event; no conditional tail transport, order/net union, circle event, or outer claim |
| Fixed-complex-point hidden tail | `InitializationComplexHiddenFixedPointTail.lean`, `initialization_centeredComplexHiddenCoordinate_norm_tail_measure_le` | proved: with deterministic fixed inner block and bias removed, one complex hidden coordinate at one fixed complex point has exact real/imaginary row variance proxies and a finite complex-norm probability tail; no circle supremum, net, fixed-block conditioning, or outer claim |
| Complex hidden variance envelope | `InitializationComplexHiddenVarianceEnvelope.lean`, `complexHidden{Real,Imag}VarianceProxy_le_exp_two_mul_div_three` | proved: at a complex point of norm at most `R`, unit-scale frequency support bounds each centered hidden-coordinate real/imaginary variance proxy by `exp (2 Ω R) / 3`; no tail substitution, conditioning, net, circle supremum, or outer claim |
| Uniform fixed-block hidden-row conditional law | `InitializationUniformFixedHiddenTaylorConditionalTail.lean`, `initialization_uniformFixedBlockHiddenTaylorLinearFunctional_hasCondDistrib` | proved: the relevant uniform fixed block and its row-linear Taylor functional are measurable, and the functional has its explicit parameter-dependent conditional kernel induced by the unchanged hidden-row law; no transported tail inequality, order/net union, or outer claim |
| Uniform fixed-block hidden Taylor conditional kernel tail | `InitializationUniformFixedHiddenTaylorConditionalTailTransport.lean`, `uniformFixedBlockHiddenTaylorConditionalKernel_absTail_measure_le` | proved: the named regular conditional kernel is the fixed-block Gaussian-row pushforward and obeys its exact one-order two-sided tail at each block; no support-uniform simplification, integration over the block, order/row union, net, circle, or outer claim |
| Uniform fixed-block conditional hidden Taylor tail | `InitializationUniformFixedHiddenTaylorKernelUniformTail.lean`, `uniformFixedBlockHiddenTaylorConditionalKernel_absTail_measure_le_four_pow_div_three` | proved: on the measurable unit-frequency fixed-block support, the named conditional kernel has the explicit one-row, one-positive-order `4^m / 3` tail; no integration, union, circle, or outer claim |
| Integrated uniform fixed-block hidden Taylor tail | `InitializationUniformFixedHiddenTaylorIntegratedTail.lean`, `initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_inter_unitEvent_le` | proved: the support-intersected one-row, one-positive-order event has its explicit initialization-law ENNReal bound by conditional-kernel integration; it does not yet remove the a.s. support intersection, union, or control a circle/outer layer |
| Unconditional uniform fixed-block hidden Taylor tail | `InitializationUniformFixedHiddenTaylorUnconditionalTail.lean`, `initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_measure_le_four_pow_div_three` | proved: the unit-frequency fixed-block support holds a.e., so one row and one positive order have the unconditional explicit initialization-law `4^m / 3` tail; no finite union, circle, or outer claim |
| Uniform fixed-block hidden derivative bridge | `InitializationUniformFixedHiddenTaylorDerivativeBridge.lean`, `uniformFixedBlockHiddenTaylorLinearFunctional_eq_iteratedDerivWithin` | proved: for every positive order, the random uniform-fixed-block row functional is exactly the actual decoded initialized hidden-coordinate derivative; it has no probability, union, circle, or outer claim |
| Unconditional uniform fixed-block finite hidden Taylor tail | `InitializationUniformFixedHiddenTaylorUnconditionalFiniteUnionTail.lean`, `initialization_uniformFixedBlockHiddenTaylorFiniteOrder_absTail_measure_le_four_pow_div_three` | proved: the randomized fixed-block row functional has the explicit finite initialization-law union bound over all hidden rows and selected positive orders; no actual-derivative transfer, circle, or outer claim |
| Actual finite uniform fixed-block hidden derivative tail | `InitializationUniformFixedHiddenTaylorDerivativeFiniteUnionTail.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivativeFiniteOrder_absTail_measure_le_four_pow_div_three` | proved: the actual decoded positive-order hidden-derivative event equals the row-functional event and has its explicit initialization-law finite union bound; no circle, all-order, or outer claim |
| Order-dependent actual finite hidden derivative tail | `InitializationUniformFixedHiddenTaylorDerivativeThresholdFamilyTail.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivativeThresholdFamily_absTail_measure_le_four_pow_div_three` | proved: each selected positive derivative order may use its own strictly positive threshold, with the exact row/order Gaussian union sum; no all-order choice, complex circle, or outer claim |
| Finite actual hidden derivative good event | `InitializationUniformFixedHiddenTaylorDerivativeGoodEvent.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivativeGoodEvent_measure_lower_bound` | proved: the complement of the actual selected-order derivative tail is measurable, means every chosen row/order derivative is strictly below the threshold, and has the explicit real probability lower bound; no infinite order family, circle, or outer claim |
| All-positive-order actual hidden derivative tail | `InitializationUniformFixedHiddenTaylorDerivativeAllOrderTail.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamily_absTail_measure_le_four_pow_div_three` | proved: the countable union over all hidden rows and positive derivative orders has the explicit product-indexed Gaussian `tsum` bound for any positive threshold family; summability of a chosen schedule, a circle bound, and outer propagation remain separate |
| Complex outer deterministic envelope | `InitializationComplexOuterEnvelope.lean`, `norm_complexOuterFeature_le_exp_of_norm_le` | proved: a uniform complex hidden-coordinate disk bound and explicit outer bias/row-`ℓ¹` bounds propagate pointwise through the outer phase, sine, and cosine-response columns; no probability or disk-supremum event is asserted |
| Outer-row linear conditional tail | `InitializationOuterWeightRowLinearTail.lean`, `initialization_outerWeight_row_weighted_absTail_measure_le` | proved: every deterministic linear functional of one initialized outer-weight row has its explicit Gaussian conditional kernel and two-sided tail with the exact row-linear variance proxy; random hidden coefficients and nonlinear outer propagation remain separate |
| Complex hidden Taylor recovery | `InitializationComplexHiddenTaylorExpansion.lean`, `hasRescaledTaylorExpansionOn_hiddenCoordinate` | proved: the entire complex hidden continuation identifies the actual source-rescaled hidden coordinate with its central `iteratedDerivWithin` Taylor series on `[0,1]`; no random all-order coefficient event or outer consequence is asserted |
| Summable hidden derivative threshold schedule | `InitializationUniformFixedHiddenTaylorDerivativeThresholdSchedule.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_summableThreshold_absTail_measure_le` | proved: the variance-matched positive-order schedule makes the per-order Gaussian exponent exactly `-m` and its numerical ENNReal tail series finite; no factorial Cauchy-scale majorant, finite failure budget, circle, or outer claim |
| Hidden derivative good-event geometric majorant | `InitializationUniformFixedHiddenTaylorDerivativeGeometricMajorant.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivative_abs_sub_taylorWithinEval_le_of_mem_compl` | proved: avoiding the all-positive factorial Cauchy tail and separately bounding the zeroth derivative gives the actual hidden-coordinate geometric Taylor remainder on `[0,1]`; no probability or outer conclusion is asserted |
| Factorial Cauchy threshold summability | `InitializationFactorialCauchyThresholdTail.lean`, `summable_factorialCauchyThresholdTailNNReal` | proved: the fixed `m! 2^-m` Cauchy threshold has exact Gaussian exponent `(3/2)(m!)^2/16^m`, eventually dominates the `exp(-m)` tail, and has a summable full-order numerical tail; subtype/event packaging and zero-order control remain separate |
| Positive-order factorial Cauchy tail | `InitializationFactorialCauchyPositiveTail.lean`, `tsum_positiveOrder_factorialCauchyThresholdTail_ne_top` | proved: the factorial Cauchy threshold is positive at every selected order and its full-order numerical series restricts to a summable positive-order ENNReal tail; finite-row event packaging and zero-order control remain separate |
| All-order factorial Cauchy hidden event | `InitializationFactorialCauchyAllOrderEvent.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_factorialCauchyThreshold_absTail_measure_le` | proved: the actual all-positive hidden derivative event has the factorial Cauchy Gaussian `tsum`, finite across all hidden rows and selected positive orders; the zeroth-order event and a quantitative small-failure bound remain separate |
| Full-entry hidden zeroth Taylor bound | `InitializationFullEntryHiddenZeroTaylorBound.lean`, `fullEntryEvent_hidden_zeroTaylorDerivative_norm_le` | proved: the existing full-entry coordinate event bounds every actual source-rescaled hidden value at the Taylor center by `((n : ℝ) + 1) * H`; no new probability, positive-order, circle, or outer claim |
| Full-entry factorial hidden geometric tail | `InitializationFullEntryHiddenGeometricTail.lean`, `fullEntryEvent_factorialCauchyHidden_abs_sub_taylorWithinEval_le` | proved: full entry plus avoidance of the all-positive factorial Cauchy event yields the actual hidden-coordinate geometric Taylor remainder; the intersection probability and all outer/field propagation remain separate |
| Good-event/tail intersection lower bound | `MeasureRealIntersectionTailLowerBound.lean`, `measureReal_inter_compl_lower_of_measure_le` | proved: in a finite measure space, any good-event lower bound and tail-event upper bound give the standard lower bound for their intersection with the tail complement; no independence or MMNN-specific probability claim |
| Factorial all-order real tail | `InitializationFactorialCauchyAllOrderRealTail.lean`, `initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_factorialCauchyThreshold_real_measure_le` | proved: the actual factorial all-positive hidden derivative event has its finite Gaussian `tsum` as a real-measure upper bound; combining it with an entry-event lower bound is separate |
| Full-entry factorial hidden analytic good event | `InitializationFullEntryFactorialCauchyHiddenGoodEvent.lean`, `initializationFullEntryFactorialCauchyHiddenGoodEvent_abs_sub_taylorWithinEval_le` | proved: full entry and the factorial all-positive tail complement form a real-probability good event whose members give every actual hidden coordinate the geometric Taylor remainder; outer rows, field synthesis, rate calibration, and trajectory work remain separate |
| Calibrated full-entry factorial good-event probability | `InitializationFullEntryFactorialProbabilityCalibration.lean`, `initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower_calibrated` | proved: the finite full-entry Gaussian budget and summable factorial all-order hidden tail give one explicit initialization-time lower bound without any independence claim; choosing dimensions/thresholds to make it polynomially small and propagating it through GD remain open |
| Finite full-entry Gaussian budget count | `InitializationFullEntryGaussianBudgetFiniteSum.lean`, `fullEntryGaussianFailureBudget_le_common_coordinate_tail` | proved: a common cap on the four literal Gaussian summands bounds the full-entry budget by the exact charged-coordinate multiplicity times that cap; choosing thresholds and bounding the factorial series remain separate |
| Centered target diagonal parametrix | `TargetCenteredDiagonalParametrix.lean`, `RealTrigPolynomial.centeredTargetL2Gram_mulVec_parametrix` | proved: centering the target against the constant gives an exact two-coordinate diagonal normalized-`L²` Gram action with an explicit inverse under nonzero centered energy; relating this coordinate Gram to the MMNN population/empirical covariance and proving its lower bounds remain open |
| Centered target energy criterion | `TargetCenteredEnergyCoefficient.lean`, `RealTrigPolynomial.centeredTargetL2Energy_ne_zero_of_exists_nonzero_positiveCoefficient` | proved: any nonzero positive Fourier coefficient gives nonzero centered target energy, discharging the scalar hypothesis of the finite diagonal Gram parametrix; no population covariance or ridge conclusion follows |
| Stopped-ball tangent envelope | `StoppedBallTangentCertificate.lean`, `tangentKernel_diagonal_le_stoppedBallEnvelope` | proved: the true Euclidean/Frobenius stopped ball bounds every output amplitude and hence the tangent-kernel diagonal by an explicit center-plus-radius envelope; uniform Hessian/Taylor descent and a PL lower bound remain open |
| Source-interval hidden Taylor tail | `InitializationFullEntryFactorialHiddenSourceTail.lean`, `initializationFullEntryFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le` | proved: on the full-entry factorial good event, every actual hidden coordinate has its source-interval Taylor-polynomial error at each point of `[-1,1]`; no uniform scalar simplification, outer, or field claim |
| Uniform source hidden Taylor tail | `InitializationFullEntryFactorialHiddenUniformTail.lean`, `initializationFullEntryFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le_uniform` | proved: the same hidden source tail has uniform geometric envelope `2 ((n : ℝ) + 1) H 2^(-(M+1))` on `[-1,1]`; no outer affine/sine or field aggregation claim |
| Full-entry factorial outer-affine tail | `InitializationFullEntryFactorialOuterPhaseTail.lean`, `initializationFullEntryFactorialCauchyHiddenGoodEvent_outerPhase_abs_sub_hiddenTaylorCandidates_le` | proved: the literal finite outer affine phase differs from the weighted sum of the hidden source Taylor candidates by `r W` times the uniform hidden envelope; outer sine, field aggregation, and probability calibration remain separate |
| Full-entry factorial outer-sine tail | `InitializationFullEntryFactorialOuterSineTail.lean`, `initializationFullEntryFactorialCauchyHiddenGoodEvent_outerFeature_abs_sub_sin_hiddenTaylorCandidates_le` | proved: Mathlib's 1-Lipschitz sine bound transfers the outer-affine error to every actual outer feature; the sine of the finite phase candidate is not thereby a finite polynomial, and field/probability closure remains separate |
| Full-entry factorial outer-response tail | `InitializationFullEntryFactorialOuterResponseTail.lean`, `initializationFullEntryFactorialCauchyHiddenGoodEvent_outerWeightCosineFeature_abs_sub_hiddenTaylorCandidate_le` | proved: Mathlib's 1-Lipschitz cosine bound and the entry outer-weight cap control every actual outer-weight cosine response against its hidden-Taylor phase candidate; it is not yet an outer Taylor polynomial or field estimate |
| Full-entry complex outer Cauchy tail | `InitializationFullEntryComplexOuterCauchyTail.lean`, `fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex` | proved: a radius-two source-circle bound on the actual complex outer feature gives an unconditional-on-entry `H^10` outer Taylor tail with geometric factor `1/2`; its explicit amplitude is deliberately coarse, so degree/rate calibration and field assembly remain open |
| Full-entry complex outer-response Cauchy tail | `InitializationFullEntryComplexOuterResponseCauchyTail.lean`, `fullEntryEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex` | proved: the shared full-entry complex outer-phase bound gives every actual cosine response column the same radius-two geometric `H^10` Taylor tail, with its entry outer-weight factor; field assembly and economical degree calibration remain open |
| Full-entry complex Taylor field | `InitializationFullEntryComplexTaylorH10Field.lean`, `fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex` | proved: the actual full-entry outer and response Cauchy tails assemble into the finite standardized Hilbert--Schmidt `H^10` field envelope with geometric factor `1/2`; selecting a degree against its coarse amplitude and connecting it to compression remain open |
| Direct-Taylor `L²`--`H^10` bridge | `InitializationDirectTaylorRemainderL2Bridge.lean`, `norm_smul_initialAmplitudeDirectTaylorRemainderL2_le_sourceH10Jet` | proved: every concrete normalized `L²` direct-Taylor remainder is its zeroth smooth-core jet coordinate, and the exact source scaling is controlled by the standardized `H^10` jet; the finite operator/projection rate remains open |
| Direct-Taylor Hilbert--Schmidt compression bound | `InitializationSourceDirectTaylorHilbertSchmidtBound.lean`, `norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le` | proved: finite Cauchy--Schwarz bounds the squared source direct-compression error by Euclidean input energy times the standardized concrete `L²` remainder-column sum; field-envelope substitution and projection-rate calibration remain open |
| Taylor-series majorant interface | `InitializationTaylorSeriesMajorant.lean`, `abs_sub_taylorWithinEval_le_of_taylor_expansion` | proved: a central Cauchy-scale derivative envelope bounds Taylor coefficients and, with an explicit exact Taylor-series recovery premise, gives the finite geometric remainder; derivative bounds alone are not promoted to analyticity |
| Conditional-kernel event integration | `ConditionalKernelTailIntegration.lean`, `HasCondDistrib.measure_inter_preimage_le_mul` | proved: any measurable conditional-kernel bound on a conditioning set transports to its simultaneous event probability by an exact restricted-kernel integral; it asserts no MMNN-specific tail or concentration estimate |
| Outer-weight row conditional Gaussian law | `InitializationOuterWeightRowConditionalLaw.lean`, `initialization_outerWeightRowVector_hasCondDistrib` | proved: every initialized outer-weight row is jointly Gaussian, independent of its complete complementary coordinate tuple, and has its unconditional law as a constant conditional distribution; no analytic outer-column linear functional, tail, or adaptive assertion |
| Full-entry direct Taylor `H^10` column tails | `InitializationFullEntryH10TaylorTail.lean`, `fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le` | proved: the full-entry coordinate thresholds replace all actual outer/response derivative envelopes by deterministic finite `H^10` direct-Taylor bounds, column by column; no field aggregation, Legendre projection, analytic rate, or `n^-20` assertion |
| Direct-Taylor source-column `H^10` Hilbert--Schmidt assembly | `InitializationDirectTaylorH10Field.lean`, `sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le` | proved: all actual output/response direct-Taylor remainder jets, including their exact `n^(-1/2)` source normalization, have a finite deterministic `H^10` Hilbert--Schmidt bound by the sum of their explicit envelopes; no amplitude synthesis/operator action, probability, rate, or projection identity |
| Full-entry direct-Taylor source `H^10` Hilbert--Schmidt tail | `InitializationFullEntryDirectTaylorH10Field.lean`, `fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le` | proved: the finite source-normalized direct-Taylor remainder HS sum is bounded on the full-entry event by an explicit threshold-only envelope; no analytic degree rate, probability statement, or Legendre assertion |
| Atomic full-entry envelope obstruction | `AtomicEnvelopeNoGo.lean`, `entryOuterFeatureH10TaylorTailEnvelope_atomic_lower_bound` | proved: the singleton ordered partition and zeroth `H^10` derivative give a lower bound `(2 n r W H)^(M+1) / M!` on the current full-entry certificate RHS; this is an obstruction to that certificate’s logarithmic-degree rate, not a lower bound on the actual Taylor error |
| Full-entry projected Taylor tail | `InitializationEntryTaylorTail.lean`, `fullEntryEvent_norm_sub_initialAmplitudeL2HilbertStarProjection_le` | proved: the existing full-entry event replaces every random Taylor coefficient by a deterministic finite ordered-partition envelope, and Mathlib projection optimality gives the same bound for the actual finite Hilbert projection; any stronger `H^10`/Hilbert--Schmidt transfer remains open |
| High-probability `L²` projected Taylor-tail event | `InitializationEntryTaylorTail.lean`, `initialization_initializedAmplitudeL2TaylorTailGoodEvent_measure_lower_bound` | proved: the full-entry inclusion and monotonicity of `measureReal` package the exact existing finite Gaussian-union lower bound for the actual projected-tail event; this is only the displayed deterministic `L²` envelope, not the manuscript's `n^-20` `H^10` Hilbert--Schmidt tail |
| Scalar polynomial best approximation | `InitializationShiftedLegendrePolynomialApproximation.lean`, `norm_sub_shiftedLegendreL2StarProjection_le_sourcePolynomialTestL2` | proved: for any installed orthogonal-projection instance, the scalar shifted-Legendre star projection is no farther than any degree-`≤ M` affine polynomial candidate; this does not construct a source-field candidate or bound an analytic tail |
| Hilbert polynomial-candidate assembly | `InitializationShiftedLegendreHilbertCandidate.lean`, `sum_shiftedLegendreHilbertSingleLinearMap_sourcePolynomialTestL2_mem` | proved: the finite sum of canonical output/response injections of degree-`≤ M` scalar polynomial candidates belongs to the exact Hilbert compression subspace; no source-field approximation or analytic tail estimate |
| Hilbert polynomial best approximation | `InitializationShiftedLegendreHilbertApproximation.lean`, `norm_sub_shiftedLegendreL2HilbertStarProjection_le_polynomialCandidate` | proved: for any installed orthogonal-projection instance, the finite Hilbert shifted-Legendre star projection is no farther than the assembled degree-`≤ M` polynomial candidate field; no source-specific candidate or error estimate |
| Componentwise Hilbert shifted-Legendre compression | `InitializationAmplitudeL2HilbertFields.lean`, `InitializationShiftedLegendre{L2,Hilbert}Projection.lean`, `finrank_range_initialShiftedLegendreL2HilbertCompression` | proved: the output/response fields are a `PiLp 2` Hilbert direct sum, whose genuine finite componentwise Legendre projection has rank at most `(r + 1)(M + 1)` and a finite Borel Gaussian image; no `H^10` tail or singular-threshold assertion |
| Standardized source-amplitude bridge | `InitializationAmplitudeStandardization.lean`, `initialization_standardizedOutputAmplitudeVector_hasLaw_pi` | proved: at positive width `xi = sqrt n A_0` has exact product law `N(0, I / 3)`, and the source `L_0` and `S_0` maps are its exact `n^(-1/2)` rescalings of the physical Hilbert maps; no `H^10` compression or SVD projector |
| Euclidean source compression and singular-value ledger | `InitializationAmplitude{EuclideanDomain,SourceSingularValues}.lean`, `card_support_sourceShiftedLegendreL2HilbertEuclideanSingularValues_le` | proved: the source-normalized compression is transferred from raw coordinates to `EuclideanSpace R (Fin n)`, with Mathlib’s ordered nonnegative singular values and at most `(r + 1)(M + 1)` nonzero values; no singular vectors, threshold projectors, or conditional split |
| Source Gram operator | `InitializationAmplitudeSourceGram.lean`, `sourceShiftedLegendreL2HilbertEuclideanGram_isPositive` | proved: `S_0^* S_0` is symmetric positive, has exactly `ker S_0`, and its range has rank at most `(r + 1)(M + 1)` |
| Source threshold subspaces and contraction | `InitializationAmplitude{ThresholdSubspaces,ThresholdContraction}.lean`, `opNorm_sourceShiftedLegendreL2HilbertEuclideanCompression_comp_sourceSmallSingularProjection_le` | proved: actual high/small/null Gram-eigenspace subspaces, orthogonal projectors and ranges, active rank bound, `P_h + P_s + P_0 = I`, `S_0 P_0 = 0`, and `||S_0 P_s||_op <= tau`; no analytic `H^10` transfer or conditional Gaussian split |
| Compression-error transfer to the null sector | `InitializationAmplitudeCompressionTailTransfer.lean`, `opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceNullSingularProjection_le_of_compressionError` | proved in the current ambient `L²` realization: `L_0 P_0 = (L_0-S_0)P_0`, so any supplied ambient operator-norm compression bound controls the null sector; this does not supply the required `H^10` Hilbert--Schmidt tail |
| Finite-compression best approximation | `InitializationAmplitudeCompressionApproximation.lean`, `norm_sub_sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient_le` | proved in ambient `L²`: the actual Legendre compression is no farther from `L_0 xi` than any supplied member of its finite shifted-Legendre subspace; this is an interface for a future analytic approximant, not an `H^10` tail or polynomial-membership theorem |
| Fixed-projector Gaussian split | `InitializationAmplitudeProjectedGaussian.lean`, `initialization_sourceThresholdProjectedAmplitude_iIndepFun` | proved: the standardized Euclidean amplitude vector is independent of the complete complementary initialization tuple; for every fixed environment, positive threshold, and nonzero width, `P_h xi`, `P_s xi`, and `P_0 xi` are jointly Gaussian, mutually independent, and have the exact projected covariance bilinear form; this is not yet a conditional-law statement for the random environment |
| Raw amplitude regular conditional law | `InitializationAmplitudeConditionalLaw.lean`, `initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib` | proved: conditioned on the complete non-amplitude tuple, the standardized Euclidean amplitude vector has its unchanged unconditional law through a constant kernel; this does not prove joint measurability or a conditional law for the environment-dependent threshold projections |
| Parametric conditional-law transport | `InitializationParametricConditionalLaw.lean`, `IndepFun.hasCondDistrib_parametric_map` | proved: any jointly measurable map of an exposed environment and an independent input has its explicit environment-dependent conditional kernel; applying it to the threshold split still requires measurability of the environment-to-Gram field and its spectral projectors |
| Unprojected source-coordinate Gram measurability | `InitializationSourceGramMeasurability.lean`, `measurable_uncurry_sourceInitialAmplitudeCoordinateGramApply` | proved: the normalized pointwise output/response source columns, their finite unprojected Gram matrix, and its raw coordinate action are measurable in the environment and amplitude input; no identification with the shifted-Legendre compression Gram, spectral subspace, or threshold projector is asserted |
| Fixed-test source analysis-Gram measurability | `InitializationCompressedSourceGramMeasurability.lean`, `measurable_uncurry_sourceShiftedLegendreAnalysisGramApply` | proved: the shifted-Legendre test coefficients, finite analysis matrix, its coordinate `CᵀC` Gram, and raw action are measurable in the environment and amplitude input; this does not identify `CᵀC` with the Hilbert compression Gram or make a spectral-projector claim |
| Concrete shifted-Legendre residual finite margin | `InitializationShiftedLegendreFiniteMargin.lean`, `measure_compl_initializationResidualL2LowerShellEvent_le_of_shiftedLegendreFiniteMargin` | proved: the covariance-scaled residual-test operator is exactly the finite output analysis-coefficient matrix and its entries are measurable; the lower-shell conditional bound consumes this finite fifth-margin formulation. No measurable singular-value event, positive margin, or orthonormality/normalization certificate for the currently unscaled tests is claimed. |
| Normalized shifted-Legendre residual tests | `InitializationNormalizedShiftedLegendreResidualTests.lean`, `measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_normalizedShiftedLegendreTests` | proved: the canonical `sqrt (2m + 1)` rescaled family has a fixed finite Gaussian analysis law and a jointly measurable initialized residual-test norm; its vector is exactly the coordinatewise rescaling of the prior test field. The actual orthonormality theorem and rescaled finite fifth-margin remain open. |
| Normalized shifted-Legendre finite margin | `InitializationNormalizedShiftedLegendreFiniteMargin.lean`, `measure_compl_initializationResidualL2LowerShellEvent_le_of_normalizedShiftedLegendreFiniteMargin` | proved: the normalized-row analysis matrix and its covariance scaling are exactly the finite-test residual operator, and the literal lower-shell ledger takes its finite fifth-margin condition directly. A positive margin on a measurable event and the normalized-family orthonormality proof remain hypotheses. |
| Trigonometric five-test residual shell | `InitializationTrigonometricFive{Tests,TestMeasurability,FiniteMargin,GramMeasurability,GramRank,CompactMargin,Contraction,CoefficientBounds,EigenvalueMargin,CovarianceMatrix,CovarianceEigenfamily,CovarianceConditional,CovarianceFullEntry{Shell,Probability},CovarianceEntryTailCertificate,SelfDetHitting,FullEntryShell,DeterminantShell}.lean`, `InitializationResidualL2FiniteTestNormConditionalFiber.lean`, `InitializationPostEntry{LowerResidual{CaptureOrPL,LogDegree,SelfDetEntryCondition},TailConditions}.lean`, `MeasureRealProbabilityLowerBound.lean`, `InitializationFullEntryGaussianBudgetNonneg.lean`, `GaussianHilbertCovarianceFiveSmallBallEigenfamily.lean`, `FiniteFiveGramEigenvalueLowerBound.lean` | proved: the constant together with the first two real Fourier sine/cosine modes is an exact normalized-`L²` orthonormal family, with a fixed finite Gaussian coefficient law, jointly measurable initialized residual-test norm, an explicit measurable `5 × n` source-analysis matrix, and a measurable row-Gram determinant threshold event. The unscaled analysis is a contraction and its covariance-scaled form is pointwise bounded by `sqrt (1 / 3) * ||xi||`; each raw coefficient is bounded by `1 / sqrt n`, the row Gram is PSD, each diagonal is at most one, and its trace is at most five. The reusable PSD determinant/trace calculation yields the explicit `delta / 625` lower bound for every row-Gram eigenvalue on a `delta` determinant threshold. The Euclidean covariance bridge identifies the scaled finite map times its adjoint with `(1 / 3) • G.toEuclideanLin`, and each actual test-coordinate covariance with `(1 / 3) * G i j`. Mathlib's row-Gram eigenbasis diagonalizes that covariance with eigenvalue floor `delta / 1875`, so every positive `sigma` with `sigma^2 ≤ delta / 1875` gives the explicit fifth-power small-ball bound for the full frozen residual, without a singular-value comparison. The measurable finite-test conditional kernel now integrates that direct fiberwise result on every measurable determinant-threshold event, yielding the literal initialized lower-residual-shell failure charge `P_env(Eᶜ)` plus the fifth-power factor; this charge is also combined with the calibrated full-entry event, instantiated at the named determinant event, and exported as an `ENNReal` probability bound. That native ledger now constructs the probability field of an `InitializedMMNNEntryTailCertificate`, while retaining its pointwise entry and later-tail analytic fields as explicit hypotheses, and exports the same charge to the exact paper-horizon hitting event. The lower-shell PL route reaches the exact initialized post-entry capture-or-PL alternative after its scalar normalization, with its direct-Taylor source error discharged at the explicit full-entry logarithmic degree and its auxiliary high-Gram lower parameter specialized to the literal determinant; its uniform self-determinant bridge supplies the certificate entry field from pointwise coefficient, relative-residual, scalar-calibration, and floor data. The concrete tail constructor now discharges the loss and squared-gradient sign fields directly, leaving scalar schedule bounds, one-step descent, and positive-time PL as the exact tail inputs. These components now give a terminal conditional first-hitting theorem with that literal charge. The real probability ledger converts to the `ENNReal` certificate form with no additional small-charge assumption and the full-entry charge's nonnegativity is proved. A positive determinant also gives row rank five, surjectivity, and pointwise fifth-singular positivity; on a nonempty compact determinant-threshold set, an explicit continuity hypothesis yields one uniform positive margin. A favorable determinant-event probability, uniform target/ridge closure, adaptive tail, and polynomial-compression implications remain open. |
| Finite stopped-prefix first-hitting bridge | `StoppedTrajectoryPrefix.lean`, `InitializedStoppedPrefixCertificate.lean` | proved: a half-descent inequality valid only while the actual iterate is inside a radius ball telescopes to the exact weighted-energy bound and, by strong induction, keeps every iterate through a declared finite horizon in that ball. Local PL then gives a `PrefixOneStepDescent`, its standard power/exponential estimate, and capture at the exact `paperHorizon`; the initialized certificate exports this to `initializedMMNNPaperFirstHittingEvent` while retaining the existing time-zero capture-or-PL alternative. No estimate after that horizon is assumed. The remaining analytic input is exactly a measurable good event supplying the entry energy/radius budget, local half descent, and positive-time PL uniformly on the stopped ball; this row proves none of those inequalities. |
| Finite stopped-region first-hitting bridge | `StoppedTrajectoryRegion.lean`, `InitializedStoppedRegionCertificate.lean` | proved: if half descent holds only at states satisfying both the true Euclidean/Frobenius radius bound and the entry-loss bound, a strong finite induction gives both invariants simultaneously through the exact horizon. The loss component follows from the nonnegative scheduled energy decrement, while the radius component uses the already proved telescoping energy budget. The local PL premise may consequently be restricted to that same stopped region, and the initialized certificate exports the first-kick entry alternative and this loss-aware local tail to `initializedMMNNPaperFirstHittingEvent`. No candidate segment, Hessian/Taylor estimate, or region-uniform PL inequality is asserted. |
| Candidate-segment Taylor first-hitting bridge | `CandidateSegment.lean`, `CandidateTaylorDescent.lean`, `StoppedCandidateRegion.lean`, `InitializedCandidateTaylorCertificate.lean` | proved: the literal fractional simultaneous-GD segment has squared displacement exactly `s²` times the full update; an accepted `3 rho / 4` path budget plus a `rho / 10` step margin places every candidate point in the radius-`rho` ball. A Taylor endpoint inequality which structurally consumes that complete-segment fact, together with `2 etaInfinity H <= 1`, yields half descent. The finite stopped-region induction consequently gives the exact paper-horizon hit, and the initialized certificate transports the same event and failure charge. The new fields do not prove the candidate-step margin, the Hessian/Taylor inequality, or stopped-region PL. |
| Candidate analytic reductions | `CandidateRadiusBudget.lean`, `CandidateStepMargin.lean`, `PopulationLossCandidateTaylor.lean`, `StoppedRegionPL.lean` | proved: the exact paper-radius ceiling arithmetic yields the strict accepted-path budget at exact entry energy; a squared gradient envelope gives the actual endpoint and all-fraction candidate-step margin; the literal population loss has the expected directional derivative on that candidate segment; and a uniform exact product-tangent-energy lower bound on the declared trainable ball gives concrete scheduled-run population-gradient PL there. These are reductions only: the entry-energy event, uniform tangent envelope/lower bound, Hessian remainder, and their probability charges remain unproved. |
| Initialization Gaussian first and second moments | `InitializationMoments.lean`, `initialization_outerWeight_variance` | proved from Mathlib's exact Gaussian laws |
| Initialization one-coordinate Gaussian tails | `InitializationTails.lean`, `initialization_outerWeight_measure_ge_le` | proved from Mathlib's sub-Gaussian MGF theorem; high-dimensional concentration remains open |
| Initialization finite Gaussian row tails | `InitializationLinearTails.lean`, `initialization_outerWeight_row_weighted_measure_ge_le` | proved with its exact deterministic variance proxy |
| Initialization finite row maximum tail | `InitializationMaxTails.lean`, `initialization_outerWeight_row_absTail_measure_le` | proved by a finite union bound for one actual outer-weight row |
| Initialization outer-weight matrix maximum tail | `InitializationAllOuterWeightTails.lean`, `initialization_outerWeight_matrix_absTail_measure_le` | proved by a finite double-union bound for the actual `n × r` outer-weight block |
| Initialization output-amplitude maximum tail | `InitializationAllOutputAmplitudeTails.lean`, `initialization_allOutputAmplitude_absTail_measure_le` | proved by a finite union bound for the actual trainable output-amplitude block |
| Initialization two-Gaussian-block maximum event | `InitializationAllGaussianTails.lean`, `initialization_allGaussian_absTail_measure_le` | proved by a finite union of the output-amplitude and outer-weight block bounds |
| Initialization remaining-trainable-block tails | `InitializationTrainableTails.lean`, `initialization_remainingTrainable_absTail_measure_le` | proved for output bias, hidden biases, and hidden weights by a finite union bound |
| Initialization complete trainable-block tail event | `InitializationAllTrainableTails.lean`, `initialization_allTrainable_absTail_measure_le` | proved by combining separate output-amplitude and remaining-trainable thresholds |
| Initialization outer-row covariance | `InitializationCrossMoments.lean`, `initialization_outerWeight_cross_moment_zero` | proved exactly from product independence and Gaussian moments |
| Initialization weighted outer-row variance | `InitializationRowVariance.lean`, `initialization_outerWeight_row_weighted_variance` | proved exactly with the common Gaussian variance |
| Almost-sure compact initialization support | `InitializationUniformSupport.lean`, `ae_mem_fullPeriod_initialization_outerBias` | proved from the actual restricted continuous-uniform coordinate laws |
| Almost-sure simultaneous inner-frequency support | `InitializationAllFrequencySupport.lean`, `ae_mem_allInnerFrequencyUnitEvent` | proved for all finitely many coordinates and transferred through initialization decoding |
| Almost-sure compact fixed-block support | `InitializationAllUniformSupport.lean`, `ae_mem_allUniformFixedBlockEvent` | proved simultaneously for frequencies, phases, and outer biases, and transferred through decoding |
| Sampled exact population-gradient experiment | `InitializedRun.lean`, `initializedPopulationGradientRun_hiddenCoordinate_one_eq_integral_innerKernel` | proved pointwise on the actual finite-product sample space; no concentration claim |
| Initialized-network source chord control | `InitializedNetworkChord.lean`, `ae_abs_decodedInitialization_network_sub_le_weighted_outer_hidden_sum` | proved almost surely from simultaneous frequency support and the finite chord calculation |
| Initialized-residual source chord control | `InitializedResidualChord.lean`, `ae_abs_decodedInitialization_residual_sub_le_network_add_target_lipschitzEnvelope` | proved almost surely with exact decoded network and target envelopes |
| Full-period sine phase correlation | `InitializationPhaseCorrelation.lean`, `initialization_outerBias_sin_add_mul_sin_add_integral` | proved for every actual initialized outer-phase coordinate |
| Non-adaptive product phase averaging | `ConditionalPhaseProduct.lean`, `integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure` | proved by Fubini for a measurable base factor and an independent full-period phase; no adaptive curve or shell-event claim |
| Centered Gaussian phase moments | `GaussianPhaseMoments.lean`, `integral_sin_add_mul_sin_add_gaussianReal_zero` | proved exactly from Mathlib's Gaussian characteristic function; unconditional only, with no adaptive conditioning claim |
| Normalized interval loss and fixed trigonometric targets | `PopulationLoss.lean`, `populationLossTrace_nonneg` | defined and nonnegativity proved |
| Target continuity and normalized-measure integrability | `TargetRegularity.lean` | proved |
| Positive trigonometric target-mode energies | `TrigonometricOrthogonality.lean`, `normalized_integral_cos_pi_nat_sq` | proved exactly as `1/2` under the normalized source measure |
| Positive trigonometric target-mode means | `TrigonometricMeanZero.lean`, `normalized_integral_cos_pi_nat_eq_zero` | proved exactly as zero, with `normalized_integral_one = 1` |
| Trigonometric target-mode cross orthogonality | `TrigonometricCrossOrthogonality.lean`, `normalized_integral_cos_pi_nat_mul_cos_pi_nat_eq_zero` | proved for distinct positive like modes and all sine-cosine mode pairs |
| Finite target normalized mean | `TargetMean.lean`, `RealTrigPolynomial.normalized_integral_eval_eq_cosine_zero` | proved exactly as the zero-frequency cosine coefficient |
| Positive target coefficient recovery | `TargetCoefficientRecovery.lean`, `RealTrigPolynomial.normalized_integral_eval_mul_cos_pi_succ_eq_half_cosine` | proved by exact normalized pairing with each positive sine/cosine mode |
| Exact trigonometric target population norm | `TargetExactPopulationNorm.lean`, `RealTrigPolynomial.populationNormSq_eval_eq_coefficient_sq` | proved as the finite coefficient-square formula, with energy one for the constant and one half for positive modes |
| Trigonometric target population-norm envelope | `TargetPopulationBounds.lean`, `populationNormSq_eval_le_coefficient_sum_sq` | proved from coefficient `ℓ¹` control |
| Trigonometric target source-chord envelope | `TargetChordBounds.lean`, `abs_eval_sub_le_lipschitzEnvelope` | proved from finite Fourier coefficient and frequency weights |
| MMNN residual continuity and square-integrability | `ResidualRegularity.lean`, `integrable_residual_sq_trig_normalizedIntervalMeasure` | proved |
| Deterministic trigonometric residual envelope | `ResidualBounds.lean`, `abs_residual_trig_le_outputBias_add_amplitudeSum_add_coefficientSum` | proved from the network and target coefficient envelopes |
| Deterministic trigonometric residual chord envelope | `ResidualChordBounds.lean`, `abs_residual_sub_le_network_add_target_lipschitzEnvelope` | proved from the finite network and target source-chord envelopes |
| Deterministic trigonometric population-loss envelope | `PopulationLossBounds.lean`, `populationLoss_trig_le_outputBias_amplitude_coefficient_envelope_sq` | proved from the residual envelope and normalized source measure |
| Coordinatewise deterministic entry-loss envelope | `InitializationLossBounds.lean`, `populationLoss_trig_le_entry_envelope_sq` | proved from output-bias and output-amplitude coordinate bounds |
| Output-block initialization good event | `InitializationOutputBlockGoodEvent.lean`, `initialization_outputBlock_good_measure_lower_bound` | proved with finite tail probability and a decoded entry-loss conclusion |
| Basic initialization entry event | `InitializationBasicEntryEvent.lean`, `initialization_basicEntry_measure_lower_bound` | proved with decoded entry-loss and tangent-diagonal upper envelopes; no kernel lower bound |
| Basic entry tangent-kernel cross envelope | `InitializationBasicEntryCrossBounds.lean`, `basicEntryEvent_abs_decoded_tangentKernel_le` | proved for all decoded source pairs on the basic entry event |
| Basic entry event with fixed compact support | `InitializationBasicEntryUniformSupport.lean`, `initialization_basicEntryUniformSupport_measure_eq_basicEntryEvent` | proved a.e. equal to the basic event, so it retains its exact probability and adds decoded fixed-block support |
| Basic entry network and residual source chords | `InitializationBasicEntryUniformChord.lean`, `basicEntryUniformSupportEvent_abs_decodedInitialization_residual_sub_le` | proved on the compact-support entry event by reusing the finite decoded chord identities |
| Full finite-coordinate entry event | `InitializationFullEntryEvent.lean`, `initialization_fullEntry_measure_lower_bound` | proved with compact fixed support, all trainable-coordinate bounds, and a charged-only finite union probability bound |
| Full entry pointwise output and residual envelopes | `InitializationFullEntryBounds.lean`, `fullEntryEvent_abs_decodedInitialization_residual_le` | proved as `B + n A +` the target coefficient envelope |
| Full entry scalar chord and kernel envelopes | `InitializationFullEntryChord.lean`, `fullEntryEvent_abs_decodedInitialization_residual_sub_le_scalar` | proved as the finite `n² r A W H` network chord scalar plus the target envelope; tangent cross bound transfers exactly |
| Full entry output-coordinate gradient envelopes | `InitializationFullEntryOutputGradientBounds.lean`, `fullEntryEvent_abs_decodedPopulationGradient_outputAmplitude_le` | proved from the residual envelope and unit outer-feature bound; no gradient lower bound |
| Full entry hidden tangent-coordinate envelopes | `InitializationFullEntryTangentBounds.lean`, `fullEntryEvent_abs_networkTangentFeature_hiddenWeight_le_scalar` | proved as `n A W` from finite output-amplitude/outer-weight rows; upper bound only |
| Full entry hidden-coordinate gradient envelopes | `InitializationFullEntryHiddenGradientBounds.lean`, `fullEntryEvent_abs_decodedPopulationGradient_hiddenWeight_le` | proved as `(n A W) (B + n A + coefficientSum)` by the shared integral envelope; no gradient-norm conclusion |
| Full entry population-gradient squared norm envelope | `InitializationFullEntryGradientNormBound.lean`, `fullEntryEvent_trainableNormSq_decodedPopulationGradient_le` | proved by finite four-block coordinate counts; upper bound only, not PL |
| Full entry first-kick output-coordinate movement | `InitializationFirstKickOutputMovement.lean`, `fullEntryEvent_abs_populationGradientStep_outputAmplitude_displacement_le` | proved as `|η| (B + n A + coefficientSum)` from exact update algebra; no shell claim |
| Full entry first-kick hidden-coordinate movement | `InitializationFirstKickHiddenMovement.lean`, `fullEntryEvent_abs_hiddenCoordinate_populationGradientStep_sub_le` | proved as `2 n |η| (n A W) (B + n A + coefficientSum)` from the exact inner-kernel identity; upper bound only |
| Full entry first-kick hidden parameter movement | `InitializationFirstKickHiddenParameterMovement.lean`, `fullEntryEvent_abs_hiddenWeight_populationGradientStep_sub_le` | proved as `|η| (n A W) (B + n A + coefficientSum)` by exact coordinate update; no shell claim |
| Full entry post-kick output-block envelopes | `InitializationFirstKickOutputBounds.lean`, `fullEntryEvent_abs_populationGradientStep_outputAmplitude_le` | proved as entry bounds plus the exact movement scalar; no post-kick regularity or lower bound |
| Full entry first-kick squared trainable distance | `InitializationFirstKickTrainableDistance.lean`, `fullEntryEvent_trainableDistanceSq_populationGradientStep_le` | proved from exact distance identity and four-block gradient-norm envelope; no stopped-ball claim |
| Full entry packaged post-kick trainable envelopes | `InitializationFirstKickTrainableBounds.lean`, `fullEntryEvent_populationGradientStep_trainable_coordinate_bounds` | proved for all four coordinate blocks by entry plus exact movement bounds; no multi-step closure |
| Full entry first-kick network/residual envelopes | `InitializationFirstKickResidualBounds.lean`, `fullEntryEvent_abs_populationGradientStep_residual_le` | proved by output-coordinate envelopes and the finite trigonometric target envelope; upper bound only |
| Full entry first-kick tangent diagonal envelope | `InitializationFirstKickTangentBounds.lean`, `fullEntryEvent_tangentKernel_populationGradientStep_diagonal_le` | proved from post-kick amplitude and fixed outer-weight envelopes; no spectral lower bound |
| Exact first-kick four-term residual split | `InitializationFirstKickResidualSplit.lean`, `residual_populationGradientStep_outputBlock_split_expanded` | proved pointwise with old output amplitudes on new features and both exact output corrections |
| Actual source `L²` residual and loss identity | `L2TangentSpace.lean`, `residualL2_inner_self_eq_two_populationLoss` | proved using Mathlib `Lp`; this is representation only, without a tangent spectral filter |
| Width-normalized tangent energy | `NormalizedTangentEnergy.lean`, `trainableNormSq_populationGradient_eq_width_mul_normalizedTangentKernelEnergy` | proved for nonzero width; matches the manuscript's `n⁻¹ J J*` normalization, without coercivity |
| Finite `L²` tangent-coordinate realization | `L2TangentFeatures.lean`, `sum_sq_inner_tangentCoordinateFeatureL2_residualL2_eq_trainableNormSq` | proved: all four finite feature blocks give the exact `‖J*e‖²` coordinate energy |
| Normalized finite-rank `L²` tangent operator | `NormalizedL2TangentOperator.lean`, `normalizedL2TangentOperator_isSelfAdjoint` | proved as the positive self-adjoint rank-one sum `n⁻¹ J J*`; no spectral lower bound |
| Operator energy to concrete PL bridge | `NormalizedL2TangentEnergyBridge.lean`, `populationGradient_pl_of_normalizedL2TangentOperator_energy_lower` | proved: a supplied operator-energy lower bound gives `n μ L ≤ ‖∇L‖²`; supplying that lower bound remains open |
| Tangent finite-dimensional reduction | `L2TangentGram*.lean`, `L2TangentRange.lean`, `L2TangentAnalysis.lean`, `TargetL2*.lean` | proved: Gram PSD and synthesis quadratic identity, finite feature-span range, exact analysis-coordinate energy, and concrete `span {1,g}` target space with a `Fin 2` generator family, `finrank ≤ 2`, and its normalized-`L²` orthogonal projector; no eigenvalue, target-alignment, covariance inverse, or low-residual lower bound |
| Output-feature covariance and residual split | `OuterFeatureL2.lean`, `OuterEmpiricalCovariance.lean`, `NetworkTargetL2Split.lean` | proved: direct outer-feature `L²` representatives, their finite normalized covariance's PSD/self-adjoint energy identity, and `residualL2 = networkL2 - targetL2`; no empirical concentration or ridge estimate |
| Output synthesis, field decomposition, and covariance range | `OuterFeatureSynthesis.lean`, `NetworkL2OutputDecomposition.lean`, `OuterCovarianceRange.lean` | proved: exact finite outer synthesis and network expansion, and covariance range in the finite output-feature span; no spectral lower bound |
| Output Gram/action and full residual decomposition | `OuterFeatureGram.lean`, `OuterCovarianceApply.lean`, `ResidualL2OutputDecomposition.lean` | proved: outer Gram PSD/integral entries, covariance's exact finite action, and `residualL2 = bias • 1 + synthesis - target`; no conditioned covariance or ridge bound |
| Finite output-feature ridge normal equations | `OuterFeatureRidge.lean`, `normalizedOuterFeatureGramRidge_mulVec_nonsing_inv` | proved: a positive ridge makes the width-normalized empirical coefficient Gram matrix positive definite and exactly invertible; this is coefficient-side algebra only, not the manuscript's target-space parametrix or uniform empirical-ridge estimate |
| Exact simultaneous four-block update | `Training.lean`, `IsExactSimultaneousGD` | defined and coordinate equations proved |
| Concrete scheduled MMNN run and its loss trace | `Run.lean`, `ScheduledMMNNRun.lossTrace` | defined and nonnegativity proved |
| Post-entry reindexing of the exact update | `ScheduledMMNNRun.postEntry_exact_update` | proved |
| Exact one-step post-entry parameter movement | `EntryMovement.lean`, `postEntry_distanceSq_step_le` | proved; only a gradient-norm estimate remains model-specific |
| Post-entry weighted-energy path budget | `StoppedPath.lean`, `trainableEuclideanDistance_postEntry_le_of_manuscript_budget` | proved through the true Euclidean endpoint and scalar-radius bridge |
| Repeated post-entry contraction | `OneStepDescent.power_bound` | proved |
| Two-stage learning-rate schedule | `learningRate_zero`, `learningRate_postEntry_bounds` | proved |
| Concrete kick/limit/rate interpolation formulas | `ScheduleParameters.lean` | proved, conditional only on the large-width kick comparison |
| Taylor, stability, step-size, and PL reduction (`lem: decay`) | `TrajectoryConditions.toOneStepDescent` | proved |
| Exact scheduled trajectory reduction | `ScheduledTrajectoryConditions.captureBy_paperHorizon` | proved |
| Exponential loss decay | `OneStepDescent.exponential_bound` | proved |
| Equation `main explicit horizon` | `paperHorizon`, `paperHorizon_terminal_bound` | proved |
| Ceiling and entry-shift comparison with `(log n)^{M_T}` | `HorizonComparison.lean`, `paperHorizon_succ_le_selectedLogarithmicHorizon` | proved from its explicit real budget inequality |
| First hit by that horizon | `hitsBy_paperHorizon`, `exists_firstHitBy` | proved |
| High-probability event transfer | `highProbability_paperFirstHitting` | proved |
| Fixed iteration horizon conclusion | `highProbability_boundedFirstHitting` | proved from an explicit uniform-horizon certificate |
| Certificate theorem on the actual initialized MMNN experiment | `InitializedMainTheorem.lean`, `highProbability_initializedMMNN_paperFirstHitting` | proved; the concrete certificate construction remains open |
| Entry, rank, step, and time exponent formulas | `ExponentLedger.lean` | selection margins and the worked ledger example proved |

`paperHorizon` is exactly the manuscript's
`ceil(4 / (eta_infty n mu) * log(2 E / epsilon))` after setting
`rate = eta_infty n mu / 2` and indexing the entry iterate as time zero.

## Deliberate remaining obligations

The source theorem is **not yet fully realized for the concrete MMNN**.
The named certificate fields make the remaining work precise:

- `ExactFirstHittingCertificate.on_good` still gives the all-time formulation,
  while `InitializedMMNNCandidateTaylorCertificate` is now the economical
  finite-horizon alternative.  Its strict-radius ceiling algebra is now
  proved when its energy is the exact entry loss; its remaining work is the
  random entry-energy event (and any transport from an upper energy bound), a
  uniform gradient/tangent envelope giving the candidate margin, a complete
  candidate-segment Hessian/Taylor inequality, and a uniform product-tangent
  energy lower bound giving positive-time PL through the displayed horizon.
  The rate sandwich and the conversion from complete-segment Taylor control
  to half descent are proved once; no post-horizon tail is assumed.
- `good_probability` must be obtained from the exact first-update/shell
  event, target parametrix and empirical ridge, conditional Gaussian split,
  and uniform spatial events.  It is not an assumed Gaussian theorem.
- `UniformHorizonCertificate.horizon_bound` must be obtained from the full
  scalar exponent ledger, the entry energy bound, and the final `M_T`
  comparison.
- The concrete sine network and population `L²` loss are defined, and their
  residual is continuous and square-integrable on the normalized source
  interval.  Its exact pointwise first variation, residual-square derivative,
  and four-block tangent pairing are now proved.  The directional-gradient
  predicate is now realized by the concrete four-block `populationGradient`
  for every continuous target, and the matching update is exact simultaneous
  GD.  The remaining work is the manuscript's quantitative shell,
  parametrix/operator, and stopped-trajectory analysis.  Its exact
  finite-product initialization law is now defined.  No claim about these
  analytic obligations has been encoded as an axiom.

Thus the project has a proved deterministic/probabilistic closure template,
not a completed proof of the paper's finite-width theorem.

The next operator-facing finite reduction is also explicit.  The concrete
finite tangent-coordinate Gram matrix is positive semidefinite by Mathlib's
standard Gram theorem, and the normalized tangent operator maps into the span
of those coordinates.  The fixed trigonometric target is represented in the
same normalized `L²` space with its exact finite Parseval formula.  These
facts give a finite matrix/range formulation for a later coercivity argument;
they do **not** prove a positive eigenvalue, target alignment, or the
manuscript's low-residual spectral estimate.

More precisely, for any coefficient vector the tangent Gram quadratic form is
the `L²` norm square of the synthesized feature combination, while the actual
operator energy is `n⁻¹` times the sum of squares of the finite analysis
coordinates.  The source's `V_tgt = span {1,g}` is now a literal `L²`
submodule whose affine target/bias combinations are members.  This is the
economical finite statement to which the target parametrix and conditional
Gaussian work must eventually contribute a quantitative lower estimate.

The source's empirical output covariance is now a separate finite-rank
operator, built from the output-amplitude tangent coordinates and identified
with the direct outer-feature `L²` representatives.  Its positive,
self-adjoint quadratic form is proved exactly, and the residual has the exact
Hilbert-space split `networkL2 - targetL2`.  The missing work is therefore
not the definition of the covariance but the uniform shell-dependent
concentration and target-ridge bound for it.

The same `L²` algebra now gives the exact finite output field
`outputBias • 1 + outerFeatureSynthesis outputAmplitude`, and the output
covariance maps into the span of precisely those outer features.  This makes
the finite-rank obstruction explicit: a ridge proof must control the special
target/residual component rather than seek coercivity on all of `L²`.

Finally, the direct outer-feature Gram entries and the covariance action are
now finite normalized integrals/sums, and the actual residual is exactly
`bias • 1 + synthesis - target` in the same Hilbert space.  These are the
deterministic inputs for the source's conditional phase/Gaussian calculation.
They do not remove its adaptive-dependence issue or establish a ridge bound.

The finite coefficient-side normal equation is now isolated as well.  For
every positive ridge parameter, the width-normalized output-feature Gram
matrix plus `mu • 1` is positive definite and its nonsingular inverse solves
the exact finite system.  This records the elementary algebra an eventual
ridge proof will use, but it does not compare empirical and population
operators, construct the target parametrix, or establish a target-space
resolvent bound.

The product initialization now also has the exact coordinate-exclusion
interface: any coordinate is independent of every measurable statistic of all
remaining coordinates.  Together with the new Fubini lemma, this gives the
correct non-adaptive phase calculation under a literal product law.  It is
intentionally not an adaptive-field theorem: the entry curve or shell event
may use the excluded coordinate, and therefore requires the manuscript's
finite-rank conditional Gaussian split before either interface can be applied.

The output-amplitude block is now an actual jointly Gaussian finite vector
with its exact product law, and the one-dimensional Gaussian characteristic
moments are available as real sine/cosine integral formulas.  This is the
economical input for fixed orthogonal projector images once the source's
environment-measurable compression has been formalized.  It does not make
projectors chosen from the amplitudes independent, nor does it condition on
the adaptive shell event.

The complete amplitude block is now independent of the full complementary
initialization tuple, not merely coordinatewise independent.  The initial
fixed parameters and the three non-amplitude trainable blocks are also
invariant under arbitrary simultaneous changes of that block.  Hence the
non-amplitude environment and the initial Gaussian vector have the exact
source conditioning order.  The entry curve after the kick remains amplitude
dependent, so the still-missing finite-rank compression and fixed-projector
split—not another independence lemma—is the next indispensable step.

This factorization is now constructive as well as extensional: every
non-amplitude tuple has a canonical raw lift with zero output amplitudes, and
the initial hidden coordinates and outer features are explicit measurable
scalars of that tuple.  Thus the pre-kick feature operator can be defined
environment-first without record-measurability boilerplate.  What remains is
to express and compress the two *amplitude-linear* initial fields and prove
the analytic Legendre/H10 estimates that create the source projectors.

The next source identity is now formalized exactly in the repository's
physical amplitude coordinates.  With the complementary environment fixed,
the initial output synthesis and the hidden cosine--outer-weight response are
finite linear maps of the amplitude vector.  The initial residual is their
output field plus the amplitude-free bias/target offset, and the pre-existing
simultaneous-kick kernel theorem rewrites the first hidden update through
those two maps.  This is the coordinatewise form of the source conditional
entry map.  It deliberately does not call the kicked curve amplitude-linear:
the integrand contains the product of the two fields.

The finite Euclidean coefficient map now also carries its exact elementary
dimension ledger: `m` output tests and `m` tests for each of `r` response
coordinates yield an ambient dimension, and hence a range-rank bound, of
`m (r + 1)`.  This uses Mathlib's standard finite-dimensional submodule bound
instead of prematurely implementing singular-value theory.  It does not
identify the source's compressed rank, a threshold projector, an
approximation error, or a lower singular-value estimate.

The first source-facing test family is now concrete: Mathlib's `Polynomial.shiftedLegendre` is mapped to real coefficients and evaluated at `(x + 1) / 2` on the manuscript's `[-1,1]` interval. These continuous functions give deterministic normalized-`L²` output and response tests, so their complete finite coefficient vector is jointly Gaussian by the existing finite-analysis theorem. No use is made of unformalized Legendre orthogonality, a projection identity, a polynomial tail bound, or an `H^10` estimate; those remain the analytic compression work.

At the polynomial level, the exact degree-span fact is now also available:
the mapped real shifted-Legendre polynomials have degree `m` and unit leading
coefficient, so Mathlib's `Polynomial.Sequence.span_degreeLE` shows that the
first `M + 1` span every degree-`≤ M` real polynomial.  The affine
evaluation-to-normalized-`L²` bridge is now also proved by transferring the polynomial
span through `MemLp.toLp`'s additive and scalar laws: every degree-`≤ M`
affine polynomial representative is in the exact scalar shifted-Legendre
subspace.  Componentwise Hilbert-field membership still has to be packaged
for the source's output/response approximation.

At the scalar level, this membership now feeds the actual orthogonal
projection directly: every degree-`≤ M` affine polynomial candidate bounds
the scalar shifted-Legendre star-projection error.  The proof reuses the
previous generic projection-minimum interface rather than reproving it.
The remaining obstacle is not this `L²` comparison but constructing and
estimating the componentwise source-field candidate.

The finite Hilbert-field assembly of such a candidate is now also available:
the linear canonical injection of each scalar `L²` field into an
output/response component maps the scalar shifted-Legendre subspace into the
Hilbert one.  Hence the finite sum of all degree-bounded polynomial component
candidates is a member of the exact compression subspace.  This removes only
the algebraic assembly issue; constructing the source-specific polynomials
and establishing their error remains open.

Combining that membership with the generic projection-minimum theorem now
gives the corresponding Hilbert-field error comparison.  Thus any future
degree-bounded componentwise analytic candidate controls the actual finite
Legendre projection error immediately.  No such candidate or bound is yet
constructed for the source field.

The scalar handoff now also accepts a direct analytic estimate: an
everywhere, or merely almost-everywhere, uniform error between any `L²`
source component and an affine polynomial candidate gives the identical
normalized-`L²` norm error.  The proof uses Mathlib's `Lp` uniform-bound
lemma and the already-proved unit mass of the source measure.  It constructs
neither a Taylor polynomial nor a source-field analytic estimate; it only
removes the measure-theoretic conversion that those estimates would otherwise
repeat.

The Taylor candidate is now a concrete affine-coordinate polynomial rather
than an abstract `PolynomialModule` object.  Mathlib's Taylor remainder,
combined with its degree bound and the normalized-source support, proves that
any displayed `(M+1)`-st derivative envelope `C` gives a degree-`≤ M`
candidate with `L²` error at most `C / M!`.  This is the shortest verified
route from a real-variable derivative estimate to the existing compression
subspace.  It does not establish the required polynomial-size derivative
envelope for the actual nested-sine source columns, nor does it substitute for
the manuscript's `H^10` tail where that stronger norm is genuinely used.

The first source-specific Taylor envelope is also compiled for the affine
inner sine feature.  Rescaling doubles its frequency, and Mathlib's
iterated-derivative formula plus `|sin|, |cos| <= 1` gives the exact bound
`|2 omega|^m`; the resulting degree-`M` candidate has `L²` error at most
`|2 omega|^(M+1) / M!`.  This does not yet control the outer sine of a finite
sum of such features, which is the actual remaining composition step in the
source column envelope.

The next deterministic layer is now compiled as well.  Mathlib's
`iteratedDerivWithin_fun_sum` and the triangle inequality give a weighted
affine-sine sum the rescaled derivative envelope
`sum_j |a_j| |2 omega_j|^m`, hence its direct degree-`M` Taylor error is at
most `(sum_j |a_j| |2 omega_j|^(M+1)) / M!` in normalized `L²`.  This is
precisely the nonconstant portion of one MMNN hidden coordinate.  It does not
bound the outer sine of that hidden coordinate, build an environment event,
or establish an `H^10` tail.

That generic calculation is now instantiated for the literal MMNN
`hiddenCoordinate`.  Its rescaling keeps the hidden bias constant, doubles
each fixed inner frequency, and makes the positive-order derivative envelope
`sum_j |hiddenWeight i j| |2 innerFrequency j|^m`.  The direct factorial
`L²` Taylor remainder follows without new analytic infrastructure.  The
outer phase and the outer sine composition remain unproved.

The fixed outer linear map is now discharged too.  Its positive-order
derivative envelope is the outer-row weighted sum of the hidden envelopes,
`sum_i |outerWeight k i| sum_j |hiddenWeight i j|
|2 innerFrequency j|^m`; it has the corresponding factorial direct Taylor
remainder in normalized `L²`.  Thus the analytic work has reached the exact
argument of each outer sine.  It has not yet established any derivative bound
for the outer sine itself.

The final outer-sine derivative step is now also proved, using Mathlib's
installed Faà di Bruno theorem rather than a custom nested-derivative
expansion.  For each order it gives the exact finite sum over ordered
partitions of products of the outer-phase envelopes; the sine derivative
factor is bounded by one.  The generic Taylor bridge consequently gives a
direct normalized-`L²` remainder for each actual outer feature.  This is a
deterministic columnwise statement: it does not bound the partition sum on a
high-probability coefficient event, assemble output/response components, or
establish the source `H^10`/Hilbert--Schmidt tail.

The cosine--outer-weight response columns now reuse this result without a
second derivative expansion: shifting every outer bias by `pi/2` turns the
outer sine into the original outer cosine, while leaving the derivative
envelope unchanged.  A fixed outer-weight factor then scales the envelope.
Thus both the output-feature and response-feature source columns have direct
Taylor `L²` bounds.  The missing analytic tail is their quantitative,
simultaneous assembly on the initialization event, not another elementary
nested-sine differentiation identity.

Those two direct Taylor estimates now feed the actual scalar
shifted-Legendre star projections by Mathlib's projection-minimum theorem.
Each output or response column has a verified projection-tail bound with its
explicit envelope.  What is still missing is a finite-field estimate that
sums these componentwise errors in the project’s Hilbert realization and
then bounds the resulting random envelope on the entry event.

The generic finite-Hilbert summation bound is now proved: after writing a
`PiLp` field as the finite sum of its singleton components, the norm of its
error from arbitrary component candidates is at most the sum of their scalar
errors.  This gives a short, intentionally coarse assembly route.  It has
not yet been instantiated for the initialized amplitude field or combined
with the random coefficient bounds.

The next deterministic connection is now in place.  A generic finite
amplitude combination lemma turns all scalar Taylor remainders into their
amplitude-weighted `L¹` sum.  Applying it to the literal outer-feature and
cosine--outer-weight columns bounds the actual output synthesis and every
hidden-bias tangent-coordinate `L²` field.  The latter equality is proved at
the `Lp` level, so it is the genuine initialized response field rather than a
pointwise surrogate.  What remains is to put these component candidates into
one degree-bounded `PiLp` candidate and control the resulting random scalar
envelope on a high-probability event.

The last deterministic assembly is now also proved.  The output candidate
and every response candidate are combined into one degree-`≤ M`
shifted-Legendre `PiLp` field, and its subspace membership is checked from
the finite polynomial degree closure.  The actual initialized Hilbert field
is then bounded by the explicit output envelope plus the sum of all response
envelopes.  Thus the direct `L²` Taylor route is no longer missing a field
assembly lemma: its analytic gap is the high-probability control of this
single random envelope (and, separately, any source `H^10` or
Hilbert--Schmidt estimate required by later manuscript modules).

The direct `L²` tail has now been made quantitative on the already-proved
full-entry event.  Frequency support, outer-weight bounds, hidden-weight
bounds, and output-amplitude bounds first dominate every outer-phase
derivative by `r W (n H 2^m)`.  Applying this termwise through Mathlib's
ordered-partition envelope removes every random coefficient without requiring
a closed form for the ordered-partition count.  The result bounds the genuine
finite Hilbert shifted-Legendre projection by one deterministic threshold-only
scalar.  Since `initialization_fullEntry_measure_lower_bound` already proves
the event's explicit finite Gaussian-union probability lower bound, this is a
genuine high-probability normalized-`L²` tail, not merely a conditional
interface.  It does not establish the manuscript's stronger `H^10` or
Hilbert--Schmidt tail where those are independently necessary.

The probability transfer is now an exported theorem rather than an implicit
composition of the two preceding facts:
`initialization_initializedAmplitudeL2TaylorTailGoodEvent_measure_lower_bound`
uses full-entry containment and `measureReal_mono` to give the exact finite
Gaussian-union lower bound for the actual projected-tail event.  It makes no
claim that the direct envelope has the source's required `n^-20` scaling or
that it controls an `H^10` Hilbert--Schmidt norm.

The subsequent finite projection is now placed in the correct Hilbert space.
The repository's raw `L² × (Fin r → L²)` product has neither the required
Hilbert nor Borel structure, so the field pair is instead realized as the
finite `PiLp 2` direct sum indexed by `Option (Fin r)`. The componentwise
shifted-Legendre span has at most `(r + 1)(M + 1)` generators; Mathlib's
orthogonal projection gives its actual finite `L²` compression and its
finite-subspace Borel structure permits the standard Gaussian continuous-image
theorem. This is the physical-amplitude version of the source's `S_0` in
`L²`, and was not yet its standardized `xi` or its required `H^10` tail
bound; no SVD threshold or conditional-independence conclusion follows yet.

The source normalization is now also literal in Lean.  At nonzero width the
standardized vector `xi = sqrt n A_0` has product law `N(0, I / 3)`, proved by
Mathlib's scalar Gaussian scaling and finite-product independence theorem.
The Hilbert field and finite Legendre compression are rescaled by
`(sqrt n)^(-1)` as maps on `xi`, and applying the standardized coordinate
recovers the original physical field exactly.  Thus future singular values
and threshold projectors will be attached to the source-normalized operator,
not to an unnormalized coefficient representation.  This still supplies no
Sobolev tail, finite-SVD projector, conditional independence, or adaptive
entry estimate.

The finite SVD must also use the right domain geometry.  The raw Lean type
`Fin n -> R` has a product/sup norm, so it cannot be assigned the Euclidean
inner product used by the manuscript without changing its normed-space
structure.  The standardized coordinate and both source maps are therefore
transferred through Mathlib's `EuclideanSpace R (Fin n)` equivalence.  The
source compression now has Mathlib's decreasing nonnegative singular-value
sequence, with support cardinality at most `(r + 1)(M + 1)` and zero tail from
that index.  This is a genuine finite SVD ledger, but it does not construct
singular vectors or threshold subspaces, so no conditional independence claim
is available yet.

The corresponding Gram operator `S_0^* S_0` is now an explicit finite
Euclidean linear map.  Mathlib proves its symmetry and identifies its
quadratic form with the squared compression norm; its kernel is exactly the
kernel of `S_0`, while its range retains the same finite-rank bound.  These
are the exact reusable facts needed to separate zero, small, and large
spectral directions.

The finite threshold split is now instantiated directly from that one Gram
operator.  High and small spaces are the suprema of the eigenspaces with
eigenvalues respectively at least `tau^2` and strictly between `0` and
`tau^2`; the null space is the zero eigenspace.  Mathlib's finite-dimensional
self-adjoint spectral theorem, plus Gram positivity, proves that these three
spaces span the entire Euclidean amplitude space.  Their standard orthogonal
projections have the declared ranges, and the high-plus-small rank is at most
`(r + 1)(M + 1)`.  The compression also annihilates the null projector
exactly, giving the source equation `S_0 P_0 = 0`.  The three threshold
spaces are pairwise orthogonal at positive threshold; reusing Mathlib's
finite orthogonal-family projection sum now proves the displayed identity
`P_h + P_s + P_0 = I`.  Expanding a small-space vector as its finite
orthogonal eigenspace sum then proves `||S_0 P_s||_op <= tau` directly from
the Gram quadratic-form identity.  Thus the entire deterministic finite
spectral split is compiled; it has not supplied an `H^10` tail or any
conditional Gaussian conclusion.

The immediate tail-transfer reduction is also now compiled in the current
ambient `L²` realization.  After coercing the finite compression into the
ambient Hilbert field, `L_0 P_0 = (L_0-S_0)P_0`; its null-sector operator norm
is therefore bounded by any supplied ambient compression-error operator norm.
This is deliberately a reduction, not the manuscript's estimate: the latter
is an `H^10` Hilbert--Schmidt tail and can instantiate this pattern only after
the interval Sobolev realization and analytic tail are formalized.

The exact `L²` best-approximation bridge is now compiled as well: for every
field `g` in the finite componentwise shifted-Legendre subspace, the ambient
compression error of `L_0 xi` is at most `||L_0 xi - g||`.  It packages
Mathlib's orthogonal-projection minimum once, so a later Taylor/ellipse
candidate need only establish finite-subspace membership and an analytic
norm bound.  It does not establish either prerequisite, and it makes no
statement in `H^10`.

The Gaussian part of the finite split is now also proved for each fixed
environment.  The standardized Euclidean amplitude vector has covariance
`I/3`; Mathlib's Gaussian independence criterion then turns the pairwise
orthogonality of the three fixed projector ranges into mutual independence of
`P_h xi`, `P_s xi`, and `P_0 xi`, with the corresponding projected covariance
formula.  This is not silently upgraded to conditioning on a random
environment or adaptive shell: that regular-conditional interface remains
open.

The raw conditioning order is now also stated through Mathlib's literal
regular-conditional interface: given the complete non-amplitude tuple, the
standardized Euclidean amplitude vector has its unchanged marginal law through
a constant kernel.  This is an exact finite-product consequence, not a claim
about the environment-dependent threshold projections.  Their conditional
law still requires a joint measurability theorem for the spectral construction.

The analytic compression remains the dominant source-facing gap.  An audit
found no installed bounded-interval `H^10`/Legendre-tail or Bernstein-ellipse
theorem in Mathlib.  The direct source-faithful Legendre route therefore
requires a bespoke analytic development.  A shorter candidate is to derive a
finite Taylor compression from Mathlib's complex power-series and Cauchy
derivative APIs, then prove a faithful bridge to the manuscript's compression
interface.  Taylor degree membership alone does not identify the source's
exact Legendre projection: that route still needs a formal inverse inequality
and best-approximation bridge to the required `H^10` tail.  It remains a
roadmap option, not a replacement claim for the stated Legendre lemma.
Mathlib does provide the economical ingredients `Submodule.starProjection_minimal`,
the now-instantiated polynomial degree-span and evaluation-to-`L²` membership
algebra, Taylor remainders, and geometric-series identities, but not the
interval Sobolev norm, shifted-Legendre approximation, or inverse
inequality.  The economical analytic route is therefore Taylor membership,
`L²` best approximation, and one bespoke polynomial inverse inequality;
the nested-sine analytic envelope event remains a separate dominant gap.

## Scale estimate

The line ledger counts module sources under `MMNNTrain/` **excluding** the
separately reported `AxiomAudit.lean`, so the total has no double count.  At
the finite-rank operator bridge it was 11,586 module lines, 116 facade lines,
and 154 audit lines (11,856 total).  After the Gram/range/target-`L²`
reduction it was 11,735 module lines, 119 facade lines, and 157 audit lines
(12,011 total).  After the synthesis/analysis/target-subspace refinement it
was 11,872 module lines, 122 facade lines, and 160 audit lines (12,154
total).  At the current output-covariance/residual-split milestone it is
**12,051** module lines, **125** facade-import lines, and **164** audit lines
(**12,340 Lean lines** total).  After the synthesis/range refinement it is
**12,194** module lines, **128** facade-import lines, and **167** audit lines
(**12,489 Lean lines** total).  After the Gram/action/residual refinement it
is **12,307** module lines, **131** facade-import lines, and **170** audit
lines (**12,608 Lean lines** total).

After the product-conditioning, joint-amplitude-Gaussian, and Gaussian-phase
interfaces it is **12,638** module lines, **135** facade-import lines, and
**174** audit lines (**12,947 Lean lines** total).

After the full amplitude/environment split and decoder-invariance interfaces
it is **12,887** module lines, **138** facade-import lines, and **177** audit
lines (**13,202 Lean lines** total).

After the canonical lift and direct initial-feature measurability interfaces
it is **13,111** module lines, **140** facade-import lines, and **179** audit
lines (**13,430 Lean lines** total).

After the exact raw-amplitude field split it is **13,329** module lines,
**141** facade-import lines, and **180** audit lines (**13,650 Lean lines**
total).

After the initial output-field `L²` realization it is **13,429** module
lines, **142** facade-import lines, and **181** audit lines (**13,752 Lean
lines** total).

After the coordinatewise initial hidden-response `L²` realization it is
**13,576** module lines, **143** facade-import lines, and **182** audit lines
(**13,901 Lean lines** total).

After pairing the initial `L²` fields it is **13,629** module lines, **144**
facade-import lines, and **183** audit lines (**13,956 Lean lines** total).

After the initial affine residual `L²` field it is **13,674** module lines,
**145** facade-import lines, and **184** audit lines (**14,003 Lean lines**
total).

After the normalized first-kick rate identity it is **13,734** module lines,
**146** facade-import lines, and **185** audit lines (**14,065 Lean lines**
total).

After finite Euclidean analysis of the paired initial field it is **13,818**
module lines, **147** facade-import lines, and **186** audit lines (**14,151
Lean lines** total).

After finite-analysis rank bookkeeping it is **13,867** module lines,
**148** facade-import lines, and **188** audit lines (**14,203 Lean lines**
total).

After concrete shifted-Legendre finite analysis it is **13,952** module lines, **149** facade-import lines, and **189** audit lines (**14,290 Lean lines** total).

After the Hilbert direct-sum Legendre compression it is **14,252** module
lines, **152** facade-import lines, and **193** audit lines (**14,597 Lean
lines** total).

After the standardized source-amplitude bridge it is **14,408** module lines,
**153** facade-import lines, and **197** audit lines (**14,758 Lean lines**
total).

After the Euclidean-domain and source-singular-value bridge it is **14,580**
module lines, **155** facade-import lines, and **202** audit lines (**14,937
Lean lines** total).

After the source Gram-operator interface it is **14,665** module lines,
**156** facade-import lines, and **206** audit lines (**15,027 Lean lines**
total).

After the positive-Gram and threshold-subspace milestone it is **14,903**
module lines, **157** facade-import lines, and **213** audit lines
(**15,273 Lean lines** total).

After the projector-sum refinement it is **14,984** module lines, **157**
facade-import lines, and **214** audit lines (**15,355 Lean lines** total).

After the finite small-projector contraction it is **15,189** module lines,
**158** facade-import lines, and **216** audit lines (**15,563 Lean lines**
total).

After the null-sector compression-error transfer it is **15,289** module
lines, **159** facade-import lines, and **218** audit lines (**15,666 Lean
lines** total).

After the fixed-projector Gaussian split it is **15,484** module lines,
**160** facade-import lines, and **221** audit lines (**15,865 Lean lines**
total).

After carrying amplitude/environment independence through standardization and
the Euclidean equivalence it is **15,501** module lines, **160** facade-import
lines, and **222** audit lines (**15,883 Lean lines** total).

After adding the reusable ambient `L²` best-approximation bridge it is
**15,547** module lines, **161** facade-import lines, and **224** audit lines
(**15,932 Lean lines** total).

After instantiating the polynomial shifted-Legendre degree-span theorem it is
**15,612** module lines, **162** facade-import lines, and **226** audit lines
(**16,000 Lean lines** total).

After transferring that degree span to the scalar normalized-`L²` test
subspace it is **15,726** module lines, **163** facade-import lines, and
**227** audit lines (**16,116 Lean lines** total).

After linking degree-bounded scalar candidates to the orthogonal-projection
minimum it is **15,757** module lines, **164** facade-import lines, and
**228** audit lines (**16,149 Lean lines** total).

After adding the finite Hilbert assembly of component polynomial candidates
it is **15,822** module lines, **165** facade-import lines, and **229** audit
lines (**16,216 Lean lines** total).

After carrying those candidates through the Hilbert projection-minimum
interface it is **15,852** module lines, **166** facade-import lines, and
**230** audit lines (**16,248 Lean lines** total).

After exposing the pointwise/`L²` candidate compatibility API it is
**15,865** module lines, **166** facade-import lines, and **232** audit lines
(**16,263 Lean lines** total).

After adding the a.e./uniform pointwise-to-`L²` polynomial error bridge it is
**15,917** module lines, **167** facade-import lines, and **234** audit lines
(**16,318 Lean lines** total).

After adding the raw amplitude regular conditional-law interface it is
**15,977** module lines, **168** facade-import lines, and **235** audit lines
(**16,380 Lean lines** total).

After adding the direct Taylor candidate and normalized-`L²` remainder
interface it is **16,076** module lines, **169** facade-import lines, and
**238** audit lines (**16,483 Lean lines** total).

After proving the affine-sine Taylor envelope it is **16,157** module lines,
**170** facade-import lines, and **240** audit lines (**16,567 Lean lines**
total).

After proving the weighted affine-sine Taylor envelope it is **16,268**
module lines, **171** facade-import lines, and **243** audit lines
(**16,682 Lean lines** total).

After instantiating that envelope for actual hidden coordinates it is
**16,350** module lines, **172** facade-import lines, and **245** audit lines
(**16,767 Lean lines** total).

After carrying the envelope through the fixed outer affine phase it is
**16,469** module lines, **173** facade-import lines, and **248** audit lines
(**16,890 Lean lines** total).

After applying Faà di Bruno to the actual outer sine it is **16,620** module
lines, **174** facade-import lines, and **250** audit lines (**17,044 Lean
lines** total).

After transferring that bound to cosine-response columns it is **16,748**
module lines, **175** facade-import lines, and **253** audit lines
(**17,176 Lean lines** total).

After transferring both column families to their actual shifted-Legendre
projections it is **16,800** module lines, **176** facade-import lines, and
**255** audit lines (**17,231 Lean lines** total).

After adding the finite-Hilbert component-error assembly bridge it is
**16,867** module lines, **177** facade-import lines, and **256** audit lines
(**17,300 Lean lines** total).

After assembling the actual output and response field-coordinate Taylor
tails it is **17,043** module lines, **179** facade-import lines, and **260**
audit lines (**17,482 Lean lines** total).

After assembling the complete initialized Hilbert Taylor candidate and tail
it is **17,182** module lines, **180** facade-import lines, and **262** audit
lines (**17,624 Lean lines** total).

After controlling the actual projected Taylor tail on the full-entry event
it is **17,396** module lines, **181** facade-import lines, and **265** audit
lines (**17,842 Lean lines** total).

After packaging that actual `L²` projected-tail event with its explicit
full-entry probability lower bound it is **17,439** module lines, **181**
facade-import lines, and **266** audit lines (**17,886 Lean lines** total).

After adding the finite output-feature ridge normal equations it is
**17,513** module lines, **182** facade-import lines, and **268** audit lines
(**17,963 Lean lines** total).

After adding the bounded-interval smooth-core `H^10` jet and finite-column
Hilbert--Schmidt square identity it is **17,633** module lines, **183**
facade-import lines, and **271** audit lines (**18,087 Lean lines** total).

After adding parametric conditional-law transport for jointly measurable
environment/input maps it is **17,704** module lines, **184** facade-import
lines, and **272** audit lines (**18,160 Lean lines** total).

After carrying direct Taylor remainders from derivative envelopes into the
smooth-core `H^10` jet it is **17,789** module lines, **185** facade-import
lines, and **274** audit lines (**18,248 Lean lines** total).

After adding the unprojected finite source-coordinate Gram measurability
layer it is **17,935** module lines, **186** facade-import lines, and **276**
audit lines (**18,397 Lean lines** total).

After adding measurable fixed shifted-Legendre test analysis and its finite
coordinate `CᵀC` Gram, it is **18,055** module lines, **186** facade-import
lines, and **276** audit lines (**18,517 Lean lines** total).  This layer is
an analysis-coordinate object, not a replacement for the Hilbert projector
Gram used by the source threshold split.

After adding the finite target `span {1,g}` generator/projector core, it is
**18,187** module lines, **186** facade-import lines, and **276** audit lines
(**18,649 Lean lines** total).  The target projector supplies deterministic
finite-dimensional geometry only; the population parametrix remains open.

After adding the amplitude-linear direct Taylor finite compression, it is
**18,389** module lines, **186** facade-import lines, and **276** audit lines
(**18,851 Lean lines** total).  It has the same finite polynomial range/rank
budget as the existing compression but has not yet received an `H^10` error
or a comparison with the orthogonal projection.

After lifting actual outer and response Taylor candidates to derivative-level
smooth-core `H^10` bounds, it is **18,696** module lines, **186** facade-import
lines, and **276** audit lines (**19,158 Lean lines** total).  This provides
the columnwise direct-Taylor error needed by the new finite compression, but
not a simultaneous Hilbert--Schmidt bound or an analytic rate.

After transferring those direct `H^10` column bounds to the full entry event,
it is **18,893** module lines, **186** facade-import lines, and **276** audit
lines (**19,355 Lean lines** total).  The result remains columnwise and does
not yet form a Hilbert--Schmidt/operator tail.

After assembling the finite source-normalized direct-Taylor remainder jets
into their deterministic `H^10` Hilbert--Schmidt bound, it is **19,164**
module lines, **186** facade-import lines, and **276** audit lines (**19,626
Lean lines** total).  This is still an envelope sum, without a full-entry
substitution, probability event, or asymptotic degree choice.

After applying the full-entry event to that finite source `H^10`
Hilbert--Schmidt sum, it is **19,275** module lines, **186** facade-import
lines, and **276** audit lines (**19,737 Lean lines** total).  The remaining
tail issue is now the explicit threshold/degree asymptotic, not field assembly.

After identifying the actual source-map/direct-Taylor difference with its
finite standardized remainder-column synthesis, it is **19,501** module
lines, **186** facade-import lines, and **276** audit lines (**19,963 Lean
lines** total).  This joins the finite compression to the real source map in
`L²`; an `H^10` synthesis/operator realization remains separate.

After formally recording the atomic-partition obstruction in the current
full-entry certificate, it is **19,574** module lines, **186** facade-import
lines, and **276** audit lines (**20,036 Lean lines** total).  This is a
negative closure audit: it prevents an invalid logarithmic-degree tail claim
from that certificate but does not bound the actual remainder below.

After adding the geometric-Cauchy direct-Taylor `H^10` interface, it is
**19,644** module lines, **186** facade-import lines, and **276** audit lines
(**20,106 Lean lines** total).  The remaining source-specific analytic task
is exactly to prove its high-probability envelope premise with `q < 1`.

After adding the Euclidean direct-Taylor Gram and singular-value package, it
is **19,855** module lines, **186** facade-import lines, and **276** audit
lines (**20,317 Lean lines** total).  The finite compression now has the
spectral bookkeeping needed for a later direct threshold split, but that
split's projector measurability and the analytic tail event remain open.

After adding direct-Taylor high/small/null threshold subspaces and their
projectors, it is **20,090** module lines, **186** facade-import lines, and
**276** audit lines (**20,552 Lean lines** total).  This completes the
deterministic finite spectral split for the direct compression, but not its
environment measurability, probabilistic tail, or any dynamical use.

After adding the hidden-row Taylor-coefficient conditional Gaussian law, it
is **20,294** module lines, **186** facade-import lines, and **276** audit
lines (**20,756 Lean lines** total).  This isolates one genuine finite
probabilistic input to the analytic event, while the simultaneous all-order
and nonlinear outer-composition envelope remains open.

After adding the complex Cauchy-to-geometric-envelope bridge, it is
**20,380** module lines, **186** facade-import lines, and **276** audit lines
(**20,842 Lean lines** total).  The complex-analysis step now reuses
Mathlib's Cauchy estimate exactly; proving the MMNN entire extension and its
high-probability uniform circle bound remains the source-specific gap.

After restricting the geometric tail interface to its used derivative order,
it is **20,421** module lines, **186** facade-import lines, and **276** audit
lines (**20,883 Lean lines** total).  This removes an unnecessary all-orders
analytic premise: the remaining random event need only control the selected
order `M+1` for each Taylor degree used in the proof.

After adding the outer-weight-row conditional Gaussian law, it is **20,551**
module lines, **186** facade-import lines, and **276** audit lines
(**21,013 Lean lines** total).  Both Gaussian rows occurring in the nested
analytic column calculation can now be exposed against their full finite
complements, while the required nonlinear coefficient/tail argument is open.

After adding the entire complex hidden-coordinate extension, it is **20,638**
module lines, **186** facade-import lines, and **276** audit lines
(**21,100 Lean lines** total).  This supplies the exact restriction premise
for the Cauchy bridge at the hidden layer; its uniform complex circle bound
and the outer composition are still open.

After adding the fixed-order hidden Taylor derivative tail, it is **20,847**
module lines, **186** facade-import lines, and **276** audit lines
(**21,309 Lean lines** total).  This is the first actual finite probability
estimate on the analytic route, but it conditions only on a deterministic
fixed block and has not been unioned across orders, rows, or outer columns.

After adding the entire complex outer-phase/feature extension, it is
**20,966** module lines, **186** facade-import lines, and **276** audit lines
(**21,428 Lean lines** total).  The Cauchy bridge is now connected to the
actual hidden and outer sine columns; the missing analytic result is a useful
uniform circle bound (and the response extension) rather than continuation.

After adding the sharp complex-sine envelope, it is **21,027** module lines,
**186** facade-import lines, and **276** audit lines (**21,489 Lean lines**
total).  The deterministic complex growth estimate needed for circle bounds
is now available, but no parameter event has yet made it uniformly useful.

After adding the entire complex response-column extension, it is **21,098**
module lines, **186** facade-import lines, and **276** audit lines
(**21,560 Lean lines** total).  All initialized scalar column families now
meet the continuation/restriction premise of the Cauchy bridge; their useful
circle-bound event remains open.

After specializing the Cauchy bridge to the actual outer column families, it
is **21,150** module lines, **186** facade-import lines, and **276** audit
lines (**21,612 Lean lines** total).  Any verified simultaneous circle event
now feeds directly into the compiled geometric Taylor tails with no remaining
analytic translation layer.

After adding the deterministic hidden complex-circle envelope, it is
**21,273** module lines, **186** facade-import lines, and **276** audit lines
(**21,735 Lean lines** total).  This exposes the exact finite parameter cost
of a circle bound, but its coordinate `ℓ¹` form is not claimed to deliver the
required logarithmic-degree rate without a sharper probabilistic refinement.

After adding the Cauchy-to-`H^10` outer-column handoff, it is **21,377**
module lines, **186** facade-import lines, and **276** audit lines
(**21,839 Lean lines** total).  A quantitative circle event now closes the
per-column analytic tail directly; simultaneous probability, degree rate, and
field synthesis remain separate obligations.

After adding the fixed-complex-point hidden Gaussian tail, it is **21,580**
module lines, **186** facade-import lines, and **276** audit lines
(**22,042 Lean lines** total).  This begins the missing circle-event
probability calculation at a single point, without claiming any continuum
control or conditioning on the randomized fixed block.

After adding the uniform fixed-block/hidden-row conditional-law bridge, it
is **21,757** module lines, **186** facade-import lines, and **276** audit
lines (**22,219 Lean lines** total).  The deterministic-fixed-block tail now
has the exact conditional-law setting required for transport, but the
conditional inequality and simultaneous event are still open.

After adding the hidden Taylor variance envelope, it is **21,821** module
lines, **186** facade-import lines, and **276** audit lines (**22,283 Lean
lines** total).  On the unit-frequency support its exact derivative variance
scale is now uniformly at most `4^m / 3`; applying the conditional kernel to
obtain a tail inequality and making it simultaneous are still open.

After transferring that envelope to the actual initialization support event,
it is **21,861** module lines, **186** facade-import lines, and **276** audit
lines (**22,323 Lean lines** total).  The scale now holds almost everywhere
for decoded fixed blocks, but it remains only an input to the unproved
conditional tail transport and its simultaneous closure.

After adding the complex hidden variance envelope, it is **21,998** module
lines, **186** facade-import lines, and **276** audit lines (**22,460 Lean
lines** total).  A bounded complex disk has the explicit real/imaginary
variance scale `exp (2 Ω R) / 3`; converting it into a sharp tail and a finite
circle discretization is still open.

After adding the uniform fixed-block conditional kernel tail, it is **22,114**
module lines, **186** facade-import lines, and **276** audit lines (**22,576
Lean lines** total).  The exact one-row, one-order tail is now an actual
regular conditional-kernel estimate; support-uniform simplification, block
integration, and all finite/continuum simultaneous closures remain open.

After adding the fixed-block finite hidden Taylor union tail, it is **22,211**
module lines, **186** facade-import lines, and **276** audit lines (**22,673
Lean lines** total).  The finite combinatorial closure over selected positive
orders and rows is now exact for a deterministic block; transporting it to
the randomized block and closing any complex-circle or outer event remain
open.

After adding conditional-kernel event integration, it is **22,276** module
lines, **186** facade-import lines, and **276** audit lines (**22,738 Lean
lines** total).  The standard regular-conditional integration step is now a
reusable verified interface; it still needs an MMNN-specific support-uniform
kernel bound before it yields a random-block hidden-tail estimate.

After adding the zero-variance hidden Taylor tail branch, it is **22,353**
module lines, **186** facade-import lines, and **276** audit lines (**22,815
Lean lines** total).  The degenerate proxy case now has its correct null-tail
conclusion, clearing the case split required to turn a positive uniform
variance envelope into a quantitative kernel tail.

After adding the uniform hidden Taylor tail, it is **22,419** module lines,
**186** facade-import lines, and **276** audit lines (**22,881 Lean lines**
total).  A unit-frequency deterministic block now has the explicit one-row,
one-order Gaussian tail with scale `4^m / 3`; random-block transport and
finite/complex/outer simultaneous closures remain open.

After adding the uniform finite hidden Taylor union tail, it is **22,482**
module lines, **186** facade-import lines, and **276** audit lines (**22,944
Lean lines** total).  The selected positive orders and all hidden rows now
have the same explicit deterministic-block union bound; conditioning on the
random block, complex continuum control, and outer propagation remain open.

After adding the uniform fixed-block conditional hidden Taylor tail, it is
**22,568** module lines, **186** facade-import lines, and **276** audit lines
(**23,030 Lean lines** total).  The regular conditional kernel itself now
has the support-uniform one-row/order tail; its verified integration and the
finite conditional union are the next discrete steps.

After integrating the uniform fixed-block hidden Taylor tail, it is **22,628**
module lines, **186** facade-import lines, and **276** audit lines (**23,090
Lean lines** total).  The one-row/order support-intersected event now has an
actual initialization-law bound; removing the almost-sure support intersection
and forming the finite conditional union remain open.

After removing the support intersection, it is **22,719** module lines,
**186** facade-import lines, and **276** audit lines (**23,181 Lean lines**
total).  One randomized fixed block, row, and positive order now have the
unconditional explicit tail; only the finite union and the complex/outer
closures remain on this analytic branch.

After adding the uniform fixed-block derivative bridge, it is **22,757**
module lines, **186** facade-import lines, and **276** audit lines (**23,219
Lean lines** total).  The unconditional tail is now for the actual decoded
hidden-coordinate derivative at every positive order, not merely a surrogate
row functional; its finite union is the next discrete closure.

After adding the unconditional uniform fixed-block finite hidden Taylor tail,
it is **22,854** module lines, **186** facade-import lines, and **276** audit
lines (**23,316 Lean lines** total).  The random fixed-block functional has
the explicit selected-order/all-row union bound; applying the deterministic
derivative bridge turns this into the actual hidden-derivative event next.

After transferring the finite tail to actual hidden derivatives, it is
**22,932** module lines, **186** facade-import lines, and **276** audit lines
(**23,394 Lean lines** total).  The finite selected-order/all-row event now
controls the genuine initialized derivatives; complex-circle and outer-column
closures remain the next analytic work.

After allowing order-dependent derivative thresholds, it is **23,023** module
lines, **186** facade-import lines, and **276** audit lines (**23,485 Lean
lines** total).  The finite actual-derivative tail can now expose its true
order-dependent Gaussian scale; choosing and summing a useful infinite or
circle-compatible threshold family remains open.

After complementing the finite actual-derivative tail, it is **23,186** module
lines, **186** facade-import lines, and **276** audit lines (**23,648 Lean
lines** total).  This supplies the measurable simultaneous finite good event
and its real lower bound, but it has no all-order, circle, or outer-field
content.

After adding the all-positive-order hidden derivative union, it is **23,261**
module lines, **186** facade-import lines, and **276** audit lines (**23,723
Lean lines** total).  Its product-indexed Gaussian `tsum` leaves the analytic
choice and summability proof for a useful threshold schedule explicit; it is
not yet a complex-circle or outer-column event.

After adding the deterministic complex outer envelope, it is **23,393**
module lines, **186** facade-import lines, and **276** audit lines (**23,855
Lean lines** total).  Any uniform hidden disk estimate now has a direct
pointwise outer sine/response propagation interface, while the probability
event needed to make those bounds rate-useful remains open.

After adding the Taylor-series majorant interface, it is **23,543** module
lines, **186** facade-import lines, and **276** audit lines (**24,005 Lean
lines** total).  The generic geometric remainder now states its exact
analyticity premise rather than inferring it from central derivatives; proving
that premise for the initialized entire continuations remains source-specific
work.

After adding the outer-row linear conditional tail, it is **23,705** module
lines, **186** facade-import lines, and **276** audit lines (**24,167 Lean
lines** total).  Deterministic coefficient vectors now have their exact
outer-row Gaussian kernel/tail interface; making the hidden analytic
coefficients eligible random environment functions remains open.

After adding complex hidden Taylor recovery, it is **23,768** module lines,
**186** facade-import lines, and **276** audit lines (**24,230 Lean lines**
total).  The actual initialized hidden coordinate now satisfies the exact
Taylor-series premise required by the majorant interface; its all-order random
derivative envelope and outer propagation remain open.

After adding the summable threshold schedule, it is **23,871** module lines,
**186** facade-import lines, and **276** audit lines (**24,333 Lean lines**
total).  The variance-matched all-order tail has a finite numerical series,
but this schedule is not yet the factorial Cauchy-scale envelope required for
a geometric Taylor remainder.

After adding the hidden good-event geometric majorant, it is **23,966**
module lines, **186** facade-import lines, and **276** audit lines (**24,428
Lean lines** total).  The all-positive factorial Cauchy event now directly
controls the genuine hidden Taylor remainder once its zeroth derivative is
bounded; the schedule's probability estimate and every outer closure remain
open.

After adding factorial Cauchy threshold summability, it is **24,081** module
lines, **186** facade-import lines, and **276** audit lines (**24,543 Lean
lines** total).  The `m! 2^-m` schedule has an eventually geometric numerical
tail, but its transfer to the positive-order event and the zeroth-order
hidden-coordinate bound are intentionally still separate.

After restricting that schedule to positive orders, it is **24,117** module
lines, **186** facade-import lines, and **276** audit lines (**24,579 Lean
lines** total).  The numerical summability now matches the derivative-event
index type; joining its finite row multiplicity and the separate zeroth-order
event remains open.

After packaging the finite row index, it is **24,186** module lines, **186**
facade-import lines, and **276** audit lines (**24,648 Lean lines** total).
The actual all-positive hidden derivative factorial event now has a finite
Gaussian tail series over both rows and orders; only the zeroth-order event
and a useful quantitative failure budget remain on this hidden branch.

After transferring the full-entry coordinate bounds to the hidden Taylor
center, it is **24,246** module lines, **186** facade-import lines, and
**276** audit lines (**24,708 Lean lines** total).  The full-entry event now
supplies the zeroth-order input for the hidden geometric majorant; joining it
with the factorial positive-order event and quantifying their probability are
the remaining hidden-event tasks.

After joining full entry with the factorial positive-order event, it is
**24,318** module lines, **186** facade-import lines, and **276** audit lines
(**24,780 Lean lines** total).  Their intersection gives every actual hidden
coordinate the stated geometric Taylor remainder; only its quantitative
probability and subsequent outer/field aggregation remain open.

After adding the finite-measure intersection bridge, it is **24,349** module
lines, **186** facade-import lines, and **276** audit lines (**24,811 Lean
lines** total).  The standard final probability composition is reusable; it
still needs the factorial-tail real upper bound and the existing full-entry
lower bound as inputs.

After converting the factorial all-order tail to real measure, it is
**24,390** module lines, **186** facade-import lines, and **276** audit lines
(**24,852 Lean lines** total).  Both sides of the hidden-event probability
composition are now available as interfaces; their MMNN intersection is the
next direct assembly.

After assembling the full-entry factorial hidden analytic good event, it is
**24,466** module lines, **186** facade-import lines, and **276** audit lines
(**24,928 Lean lines** total).  This closes the hidden-coordinate analytic
tail implication and its event-level lower-bound interface, but it does not
control the randomized outer rows, assemble a field tail, calibrate a
polynomially small failure bound, or prove the target/dynamical certificate.

After transferring that tail to the source interval, it is **24,516** module
lines, **186** facade-import lines, and **276** audit lines (**24,978 Lean
lines** total).  The actual hidden source polynomial now has the compiled
pointwise remainder on the hidden analytic good event; converting it into
uniform/outer/field estimates remains open.

After uniformizing the hidden source tail, it is **24,568** module lines,
**186** facade-import lines, and **276** audit lines (**25,030 Lean lines**
total).  Its explicit `2^(-(M+1))` envelope is ready for finite outer-row
summation; outer affine/sine and field closures remain open.

After propagating that envelope through the literal finite outer affine phase,
it is **24,686** module lines, **186** facade-import lines, and **276** audit
lines (**25,148 Lean lines** total).  The finite `r W` amplification is now
an explicit proved bound; outer sine, field synthesis, and the analytic
probability calibration remain open.

After the sine-Lipschitz transfer, it is **24,728** module lines, **186**
facade-import lines, and **276** audit lines (**25,190 Lean lines** total).
The actual outer feature is now compared to the sine of the finite hidden
Taylor phase candidate at the same geometric rate.  That candidate is not a
polynomial, so an outer analytic approximation and all field-level closure
remain open.

After the cosine-response transfer, it is **24,794** module lines, **186**
facade-import lines, and **276** audit lines (**25,256 Lean lines** total).
Every actual outer-weight cosine response is now compared to its finite
hidden-Taylor phase candidate with the entry outer-weight factor retained.
It is a pointwise nonlinear response estimate, not an outer Taylor or field
approximation.

After the calibrated initialization probability assembly, it is **24,860**
module lines, **186** facade-import lines, and **276** audit lines (**25,322
Lean lines** total).  The finite full-entry Gaussian budget and the summable
factorial all-order tail are now displayed in one lower bound with no
independence assertion.  Threshold/dimension calibration and any
trajectory-time probability argument remain open.

After adding the centered target Gram parametrix, it is **24,988** module
lines, **186** facade-import lines, and **276** audit lines (**25,450 Lean
lines** total).  The constant-plus-centered-target coordinate Gram is exactly
diagonal and has an explicit inverse under nonzero centered energy.  This is
finite deterministic preparation only: population/empirical covariance
comparison, ridge, and target-energy lower bounds remain open.

After deriving the full-entry complex outer Cauchy tail, it is **25,142**
module lines, **186** facade-import lines, and **276** audit lines (**25,604
Lean lines** total).  Radius-two source circles give the actual outer feature
a geometric `H^10` Taylor tail with factor `1/2`; the fully explicit
amplitude `exp (pi + r W (H + n H exp 7))` is deliberately coarse, so it
does not yet provide the required economical degree or field rate.

After adding the finite Gaussian-count, target-energy, and stopped-ball
tangent modules, it is **25,361** module lines, **186** facade-import lines,
and **276** audit lines (**25,823 Lean lines** total).  The entry budget now
has its exact finite multiplicity, the target Gram's nonzero-energy condition
has a coefficient criterion, and the tangent diagonal has a true stopped-ball
envelope.  Threshold calibration, covariance/ridge, and uniform
Hessian/descent certification remain open.

After sharing the complex outer-phase disk bound with the cosine response
columns, it is **25,487** module lines, **186** facade-import lines, and
**276** audit lines (**25,949 Lean lines** total).  Every actual initialized
outer and response column has a radius-two, factor-`1/2` Cauchy `H^10` tail
on full entry.  The remaining analytic task is finite field aggregation with
a usable degree/rate calibration, not existence of a columnwise tail.

After assembling the complex Cauchy field, it is **25,601** module lines,
**186** facade-import lines, and **276** audit lines (**26,063 Lean lines**
total).  The standardized output/response direct-Taylor remainder family now
has one finite Hilbert--Schmidt `H^10` envelope with factor `1/2`.  The
remaining analytic work is an economical degree/rate calibration and its
connection to the target-space compression, not field-tail assembly.

After adding the direct-Taylor `L²`--`H^10` bridge, it is **25,710** module
lines, **186** facade-import lines, and **276** audit lines (**26,172 Lean
lines** total).  The Cauchy field now controls the actual normalized `L²`
remainder columns through their zeroth jet coordinates.  The remaining
compression task is a finite operator/projection rate, not a representative
or source-normalization identification.

After adding the direct-Taylor Hilbert--Schmidt bound, it is **25,801**
module lines, **186** facade-import lines, and **276** audit lines (**26,263
Lean lines** total).  The exact source-column identity now has a finite
Cauchy--Schwarz compression-error estimate.  The remaining work is to insert
the full-entry Cauchy field envelope and calibrate the resulting projection
rate.

After substituting the smooth-core jet norm into that finite
Hilbert--Schmidt bound, it is **25,884** module lines, **186** facade-import
lines, and **276** audit lines (**26,346 Lean lines** total).  The actual
direct-compression error is now bounded by Euclidean input energy times the
squared standardized `H^10` jet Hilbert--Schmidt norm at the exact
non-amplitude environment lift.  Transferring this lifted statement to a
full initialization sample and then choosing a useful degree/rate remain
separate obligations.

After adding the centered target-coordinate functional and the conditional
factorial-series calibration, it is **26,001** module lines, **186**
facade-import lines, and **276** audit lines (**26,463 Lean lines** total).
The target side now has a normalized functional that kills the constant and
takes the nonzero centered target to one; the probability side converts any
proved factorial-series tail comparison into an exponential-form event lower
bound.  Neither module supplies the population/empirical ridge, a threshold
choice, or an independence claim.

After adding the exact centered target-span/Riesz algebra and the actual
factorial-tail exponential comparison, it is **26,138** module lines,
**186** facade-import lines, and **276** audit lines (**26,600 Lean lines**
total).  The target's two-dimensional space now has literal centered
coordinates, while every explicit lower bound for the factorial Cauchy
exponent gives a corresponding tail bound.  A global useful tail series still
needs a finite-prefix or stronger factorial-growth argument; covariance,
ridge, and threshold scheduling remain open.

After proving direct-Taylor non-amplitude invariance, it is **26,342** module
lines, **186** facade-import lines, and **276** audit lines (**26,804 Lean
lines** total).  The actual sample and its canonical non-amplitude lift have
identical direct remainder functions, standardized `H^10` jets, and finite
Hilbert--Schmidt norm.  This is an exact transfer identity, not a new tail or
rate: it enables the already proved full-entry Cauchy field bound to enter
the source-compression inequality.

After composing that equality with the full-entry complex Cauchy field, it
is **26,411** module lines, **186** facade-import lines, and **276** audit
lines (**26,873 Lean lines** total).  On literal full entry, the actual
source direct-Taylor compression error is bounded by input Euclidean energy
times the squared explicit Cauchy Hilbert--Schmidt envelope.  This is the
analytic-tail closure for the finite direct compression; degree selection,
target covariance/ridge, and stopped GD certification remain open.

After exposing the finite Cauchy envelope, centered-target norm, and
per-order tail-probability interfaces, it is **26,577** module lines, **186**
facade-import lines, and **276** audit lines (**27,039 Lean lines** total).
The Cauchy field is exactly `sqrt (n*output² + r*n*response²)`, the target
coordinates have their exact weighted norm, and an explicit summable
per-order exponential majorant yields a good-event lower bound.  Selecting
such a majorant, a useful Taylor degree, the covariance/ridge comparison,
and all stopped-trajectory estimates remain open.

After extracting the common Cauchy factor and lifting the error to a
Euclidean continuous operator, it is **26,811** module lines, **186**
facade-import lines, and **276** audit lines (**27,273 Lean lines** total).
Both column envelopes contain the exact factor `(1/2)^(M+1)`, and literal
full entry bounds the Euclidean direct-compression error in both fixed-vector
and operator norm by the assembled envelope.  The residual finite
factorial/threshold expression still requires a justified degree schedule;
this does not establish covariance, ridge, or GD descent.

After factoring the full field and transferring its error to the direct
null sector, it is **27,009** module lines, **186** facade-import lines, and
**276** audit lines (**27,471 Lean lines** total).  The entire Cauchy
Hilbert--Schmidt envelope is exactly `(1/2)^(M+1)` times a finite residual,
and it bounds the actual source operator on the direct Taylor null
projection.  The target subspace is also formally rank at most two in the
centered basis.  Quantitative control of the residual, covariance/ridge, and
the stopped GD theorem remain open.

After exposing that factor at the Euclidean error-operator level, it is
**27,042** module lines, **186** facade-import lines, and **276** audit lines
(**27,504 Lean lines** total).  The full-entry direct-compression operator
error is bounded by `(1/2)^(M+1)` times the explicit residual field.  This is
the precise conditional degree-calibration interface; it does not bound the
residual or choose `M`.

After factoring the direct null tail and adding the centered Riesz bound, it
is **27,130** module lines, **186** facade-import lines, and **276** audit
lines (**27,592 Lean lines** total).  The source operator on the direct null
sector has the same explicit residual factor, while every centered target
coordinate is Cauchy--Schwarz controlled at the reciprocal-energy scale.
Neither fact is a population covariance/ridge estimate or a degree choice.

After packaging the scalar degree certificate, it is **27,183** module
lines, **186** facade-import lines, and **276** audit lines (**27,645 Lean
lines** total).  The one explicit condition
`(1/2)^(M+1) * residual <= ε`, together with `10 <= M`, now simultaneously
certifies the full Euclidean direct-error and direct-null source operator
bounds on full entry.  Establishing that scalar condition for an economical
degree and thresholds is still open.

After adding Cauchy-factor degree monotonicity, it is **27,220** module
lines, **186** facade-import lines, and **276** audit lines (**27,682 Lean
lines** total).  The radius-two factor decreases with degree, and any scalar
degree bound persists at larger degree under an explicitly uniform residual
bound.  This is elementary degree algebra only: the required residual bound,
threshold calibration, covariance/ridge, and stopped GD estimates remain
unproved.

After reducing the residual field to component bounds, it is **27,367**
module lines, **186** facade-import lines, and **276** audit lines (**27,829
Lean lines** total).  Every order through `H^10` has a polynomial factorial
ratio bound, the response amplitude is exactly `W` times the output
amplitude, and output/response residual bounds aggregate monotonically into
the Hilbert--Schmidt residual.  An explicit component-residual bound and an
economical degree/threshold calibration remain the active analytic gap.

After proving the two component residual bounds, it is **27,582** module
lines, **186** facade-import lines, and **276** audit lines (**28,044 Lean
lines** total).  For `M >= 10`, both output and response residual components
are bounded by their actual Cauchy amplitudes times
`|sqrt(n)^(-1)| sqrt(11) (M+1)^11`; the finite output/response aggregate is
also exactly factored by `sqrt(n)`.  The next step is substitution into the
full residual and cancellation of the source normalization, followed by a
threshold-aware degree choice.

After substituting those components into the full residual, it is **27,632**
module lines, **186** facade-import lines, and **276** audit lines (**28,094
Lean lines** total).  The complete residual is now bounded by the exact
`sqrt(n)*sqrt(U^2+r V^2)` expression with both explicit polynomial component
envelopes.  Only scalar cancellation of `sqrt(n)|sqrt(n)^(-1)|`, amplitude
simplification, and the resulting degree/threshold calibration remain on
this tail branch.

After proving the scalar normalization and response-amplitude algebra, it
is **27,727** module lines, **186** facade-import lines, and **276** audit
lines (**28,189 Lean lines** total).  For nonzero width,
`sqrt(n)|sqrt(n)^(-1)| = 1`; a common nonnegative factor exits the
output/response square root; and the exact response relation gives the
remaining `sqrt(1+r W^2)` factor.  The next theorem can therefore state one
fully explicit polynomial residual envelope before selecting thresholds and
degree.

After collecting the full residual explicitly, it is **27,793** module
lines, **186** facade-import lines, and **276** audit lines (**28,255 Lean
lines** total).  For `n != 0`, `M >= 10`, and `W >= 0`, the complete
source-normalized residual is at most
`sqrt(11) * A_out * (M+1)^11 * sqrt(1+r W^2)`.  This closes the missing
finite analytic residual estimate itself; only its multiplication by the
geometric factor and the threshold-aware degree calibration remain.

After propagating that residual through the radius-two Cauchy factor, it is
**27,864** module lines, **186** facade-import lines, and **276** audit lines
(**28,326 Lean lines** total).  On full entry, both the Euclidean
direct-compression error and the direct-null source operator are bounded by
`2^(-(M+1)) sqrt(11) A_out (M+1)^11 sqrt(1+r W^2)`.  The analytic tail is
therefore explicit and compiled; only a threshold-aware scalar choice of
degree, followed by covariance/ridge and stopped-dynamics work, remains.

The earlier **25,000--45,000** line estimate was a pre-tail inventory and is
now obsolete: the current line count is close to its lower endpoint while the
target parametrix/empirical ridge and stopped-ball tangent/Hessian certificate
remain largely open.  The revised axiom-free estimate is **32,000--55,000
Lean lines**, so approximately **4,136--27,136 additional lines** from this
milestone.  Raw line count is not semantic completion; the economic path
remains direct finite sums, shared interval-integral lemmas, and Mathlib
probability/analysis theorems rather than a new abstract operator layer.

## Reproduce verification

```sh
lake build MMNNTrain.TargetCenteredCoordinateFunctional
lake build MMNNTrain.InitializationFullEntryFactorialSeriesCalibration
lake build MMNNTrain.TargetCenteredSpanRiesz
lake build MMNNTrain.InitializationFactorialCauchyTailExponentialComparison
lake build MMNNTrain.InitializationDirectTaylorNonAmplitudeInvariance
lake build MMNNTrain.InitializationFullEntryDirectTaylorCompressionCauchyBound
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10EnvelopeSum
lake build MMNNTrain.TargetCenteredSynthesisNorm
lake build MMNNTrain.InitializationFullEntryFactorialExponentProbability
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10EnvelopeFactor
lake build MMNNTrain.TargetCenteredCoordinateCoercivity
lake build MMNNTrain.InitializationFullEntryDirectTaylorEuclideanErrorCauchy
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10EnvelopeHSFactor
lake build MMNNTrain.TargetCenteredFiniteRank
lake build MMNNTrain.InitializationFullEntryDirectTaylorNullCauchy
lake build MMNNTrain.InitializationFullEntryDirectTaylorEuclideanErrorCauchyFactor
lake build MMNNTrain.InitializationFullEntryDirectTaylorNullCauchyFactor
lake build MMNNTrain.TargetCenteredRieszBound
lake build MMNNTrain.InitializationFullEntryDirectTaylorDegreeCertificate
lake build MMNNTrain.InitializationDirectTaylorCauchyFactorMonotonicity
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10FactorialRatio
lake build MMNNTrain.InitializationFullEntryComplexEnvelopeAmplitudeRelation
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10ResidualAggregation
lake build MMNNTrain.InitializationFullEntryComplexEnvelopeAggregation
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10OutputResidualBound
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10ResponseResidualBound
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10ResidualBound
lake build MMNNTrain.InitializationSourceNormalizationCancellation
lake build MMNNTrain.InitializationFullEntryComplexEnvelopeCommonFactor
lake build MMNNTrain.InitializationFullEntryComplexEnvelopeResponseFactor
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10ResidualExplicitBound
lake build MMNNTrain.InitializationFullEntryComplexTaylorH10ExplicitTail
```

Subsequent verification is restricted to modified Lean files.  `AxiomAudit.lean`
is checked only when that file itself is modified.

## Candidate-envelope and second-variation milestone

Five new targeted modules make the stopped-candidate part of the final proof
more concrete without hiding an analytic provider behind a certificate.

- `InitializationFullEntryTailRate.lean` specializes the existing full-entry
  direct-Taylor certificate to
  `logarithmicTailTolerance n zeta = (log n)^(-zeta)` for `1 < n`.  It proves
  the two actual source-operator bounds at that tolerance.  It does **not**
  prove that the resulting explicit degree is `O(log n)`.
- `PopulationGradientEnvelope.lean` proves the exact estimate
  `||populationGradient||^2 <= 2 * H * populationLoss` from a uniform
  absolute tangent-kernel envelope.  Its proof uses the product-kernel energy,
  Young's inequality, Fubini, and the unit mass of the normalized source
  measure.
- `InitializedStoppedRegionPL.lean` removes the abstract gradient-field
  equality from the stopped-ball PL transfer for the recursively defined
  exact population-gradient run.  The ballwise product-tangent-energy lower
  bound itself remains an unproved analytic input.
- `InitializedCandidateStepEnvelope.lean` applies the gradient envelope to
  the literal exact run and composes it with the existing manuscript
  weighted-energy/radius cross-kernel bound.  Under its displayed scalar
  margin, this proves containment of every actual candidate fraction; it does
  not establish that margin or a loss Taylor inequality.
- `SecondVariation.lean` defines the literal pointwise second variation and
  proves the corresponding derivatives of the network first variation and
  squared-residual derivative.  No population-level second-derivative
  interchange or quantitative Hessian estimate is claimed.

The current source inventory is **79,259** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**79,728 Lean lines** total).  The revised
planning estimate for an unconditional finite-width first-hitting theorem is
**123,000--148,000** direct Lean lines, or about **43,741--68,741** more
lines.  This is a budgeting estimate, not a semantic proof percentage: the
remaining covariance/ridge and stopped-Hessian providers are the decisive
mathematical work.

Targeted verification for this milestone passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryTailRate
lake build MMNNTrain.PopulationGradientEnvelope
lake build MMNNTrain.InitializedStoppedRegionPL
lake build MMNNTrain.InitializedCandidateStepEnvelope
lake build MMNNTrain.SecondVariation
```

## Population second-variation interchange milestone

`SecondVariationRegularity.lean` proves joint continuity of the affine-line
outer phase, the literal network second variation, and the derivative of the
squared-residual derivative.  `PopulationLossSecondVariation.lean` then uses
the existing compact-rectangle domination theorem and Mathlib's dominated
parametric-integral differentiation theorem to prove, at the base of every
affine parameter line, that the explicit population-loss line derivative has
derivative

```text
integral (firstVariation^2 + residual * secondVariation).
```

This is a genuine population-level second-derivative identity, not merely a
pointwise calculation.  It is intentionally local and quantitative-free: no
uniform-in-segment version, no upper bound by a stopped-ball Hessian constant,
and no discrete Taylor/descent inequality is asserted.  Those are the next
analytic obligations.

The current source inventory is **79,470** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**79,939 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.SecondVariationRegularity
lake build MMNNTrain.PopulationLossSecondVariation
```

## Affine-line all-time calculus milestone

`PopulationLossLineCalculus.lean` re-centers the already verified base-point
population identities along an arbitrary affine parameter line.  It proves
that population loss has its explicit line derivative at every real time and
that this derivative has the literal integral

```text
integral (firstVariation^2 + residual * secondVariation)
```

as derivative at every real time.  This uses only affine composition of
`parameterPerturb` and the compiled base-point interchange; it adds no second
dominated-convergence argument and no analytic assumption.  In particular,
the remaining Hessian obligation is now solely quantitative: bound this
concrete integral uniformly on the accepted candidate segment by the squared
update norm.  No such bound, Taylor descent, or PL inequality is claimed.

The current source inventory is **79,576** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**80,045 Lean lines** total).  Targeted
verification passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.PopulationLossLineCalculus
```

## Curvature, Taylor, and stopped-ball covariance milestone

Five targeted modules remove three remaining formal interfaces while leaving
their genuinely quantitative inputs visible.

- `SecondVariationEnvelope.lean` gives literal finite `ℓ¹` envelopes for
  the first and second network variations.  With a supplied pointwise residual
  cap it bounds the exact population line curvature by
  `firstEnvelope^2 + residualCap * secondEnvelope`.  It does not prove that
  this quantity is uniformly small along a GD candidate segment or quadratic
  in the update norm.
- `PopulationLossLineTaylorDescent.lean` uses Mathlib's
  `taylor_mean_remainder_lagrange` to turn an upper line-curvature bound on
  `[0,1]` into the exact Taylor inequality, and combines it with a negative
  initial slope for strict descent.  This is a normalized affine-line result;
  the negative-time/step-size reparameterization and a useful bound for the
  actual candidate direction remain to be supplied.
- `OuterFeatureL2StoppedBall.lean` proves deterministic feature continuity on
  the genuine Euclidean/Frobenius ball:
  `||phi_k(center)-phi_k(theta)||_2` is at most
  `(sum_i |W_ki|) * (n+1) * radius`.
- `OuterCovarianceStoppedBallPL.lean` carries any center covariance ridge and
  any such uniform feature bound to the exact product-tangent-energy lower
  bound required by the stopped-ball PL interface.
- `OuterCovarianceExplicitStoppedBallPL.lean` discharges that uniform feature
  premise from an explicit row-sum envelope `sum_i |W_ki| <= W`, yielding the
  ballwise PL constant `n * 2 * (kappa - 2 * W * (n+1) * radius)`.

Thus the center covariance ridge, its finite-width probability estimate, the
uniform directional/residual bounds needed to make curvature a Hessian
constant, and the actual candidate-step scaling remain analytic providers;
none has been replaced by an assumption-free theorem.

The current source inventory is **80,337** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**80,806 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.OuterCovarianceStoppedBallPL
lake build MMNNTrain.OuterFeatureL2StoppedBall
lake build MMNNTrain.SecondVariationEnvelope
lake build MMNNTrain.PopulationLossLineTaylorDescent
lake build MMNNTrain.OuterCovarianceExplicitStoppedBallPL
```

## Actual-step Taylor and uniform-envelope milestone

`PopulationLossSimultaneousStepTaylor.lean` reparameterizes the verified
normalized Lagrange-remainder theorem to the true candidate interval
`[-eta, 0]`.  Its population-gradient endpoint theorem has the exact scale

```text
Loss(theta - eta * grad) <= Loss(theta) - eta * ||grad||^2 + eta^2 * H / 2.
```

The curvature premise is explicitly required throughout that negative-time
interval; it is not silently replaced by a bound on `[0, 1]`.

`SecondVariationUniformEnvelope.lean` makes the existing finite first- and
second-variation envelopes uniform over an arbitrary supplied time set from
pointwise residual and output-amplitude caps.  It exposes the resulting
time-independent curvature constant, but does not assert that those caps or
that constant are quadratic in the update norm.

`InitializationFullEntryOuterCovarianceStoppedBallPL.lean` specializes the
deterministic stopped-ball covariance transport to `fullEntryEvent`: the
event's coordinatewise outer-weight cap supplies the row-sum bound
`r * W`.  A center covariance ridge is still an explicit hypothesis, and no
new probability estimate is claimed.

These modules close the actual-step scaling and two deterministic interface
gaps.  The remaining decisive providers are a stopped-segment cap/curvature
bound quadratic in the actual update norm, a finite-width center covariance
ridge, and the joint tail/event/horizon ledger.  Thus the main theorem remains
conditional.

The current source inventory is **80,621** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**81,090 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.PopulationLossSimultaneousStepTaylor
lake build MMNNTrain.SecondVariationUniformEnvelope
lake build MMNNTrain.InitializationFullEntryOuterCovarianceStoppedBallPL
```

## Candidate-segment caps and residual-local covariance milestone

`NegativeTimeOutputAmplitudeCap.lean` proves the exact affine bound
`|a_k(t)| <= |a_k(0)| + eta * |d_k|` on `[-eta, 0]`.
`NegativeTimeResidualCap.lean` then uses Mathlib's convex mean-value
inequality, rather than an assumed nonlinear Lipschitz property, to turn a
uniform first-variation cap into a network-displacement and residual cap on
that same interval.

`PopulationLossUniformCurvatureDescent.lean` and
`PopulationLossCandidateSegmentCurvature.lean` compose those facts with the
uniform variation envelopes and the actual-step Taylor theorem.  Base
residual and coordinate caps now discharge both moving candidate-segment
caps, and the exact scalar condition

```text
eta * curvatureEnvelope <= ||populationGradient||^2
```

gives one-half descent.  This condition is deliberately still a hypothesis:
the formalization has not claimed a false norm-quadratic curvature estimate.

The covariance route is corrected to respect finite rank.
`OuterCovarianceResidualLocalPerturbation.lean` transports a covariance lower
bound only at the current residual through an operator-norm or outer-feature
perturbation and converts it to PL.  A positive lower form on every ambient
`Lp` vector cannot hold for a finite output-feature covariance.  The existing
target-projection determinant theorem can supply the required local lower
form when the current residual has the stated target-projection estimate.

The remaining analytic work is therefore: establish the scalar curvature
margin on the stopped path; prove and probabilistically charge the
target-projection residual condition and feature stability along that path;
and finish the tail/horizon ledger.  The unconditional main theorem remains
unproved.

The current source inventory is **81,095** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**81,564 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.NegativeTimeOutputAmplitudeCap
lake build MMNNTrain.NegativeTimeResidualCap
lake build MMNNTrain.PopulationLossUniformCurvatureDescent
lake build MMNNTrain.PopulationLossCandidateSegmentCurvature
lake build MMNNTrain.OuterCovarianceResidualLocalPerturbation
```

## Full-entry descent and stopped residual-local PL milestone

`InitializationFullEntryCandidateCurvature.lean` specializes candidate-segment
half descent to the literal full-entry initialization.  The event supplies
the base residual envelope `B + n * A + coefficientSum`, the output-amplitude
cap `A`, and the output-gradient cap by that same residual envelope.  The
only remaining premise is the displayed scalar curvature margin.

`PopulationLossCurvatureMargin.lean` isolates that margin economically:
a quadratic envelope bound `curvatureEnvelope <= H * ||gradient||^2` and
the scalar stability inequality `eta * H <= 1` imply the exact condition
needed for one-half descent.  Present full-entry gradient estimates are
upper bounds, so they cannot prove this required quadratic domination.

`InitializationStoppedResidualLocalPL.lean` evaluates the determinant-based
target-projection covariance form at an arbitrary current residual and
transports it across the literal trainable ball.  With row bound `W`, the
explicit PL loss is `2 * W * (n + 1) * radius`; it does not assume an
impossible all-space covariance ridge.  The moving relative
target-projection residual property and its probability remain open.

The current source inventory is **81,282** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**81,751 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryCandidateCurvature
lake build MMNNTrain.InitializationStoppedResidualLocalPL
lake build MMNNTrain.PopulationLossCurvatureMargin
```

## Quadratic curvature-envelope milestone

`OuterPhaseDirectionalEnvelopeQuadratic.lean` replaces the previous rowwise
`l1` phase estimate by finite Cauchy--Schwarz.  From the static row-energy
bound `sum_i outerWeight k i ^ 2 <= E`, it proves

```text
outerPhaseDirectionalEnvelope k ^ 2 <= (n + 1) * E * trainableNormSq.
```

`NetworkFirstVariationUniformEnvelopeQuadratic.lean` and
`NetworkSecondVariationUniformEnvelopeQuadratic.lean` then make the two
uniform variation envelopes quadratic in the trainable direction under only
scalar output-amplitude and row-energy caps.  Finally,
`PopulationLossUniformCurvatureQuadratic.lean` combines them with the exact
population second-variation formula.  For scalar residual cap `R`, output cap
`U`, and row energy `E`, it supplies the named coefficient

```text
H = 4 * (n + 1) + 2 * (n * U * sqrt ((n + 1) * E))^2
    + R * n * (2 * sqrt ((n + 1) * E)
        + U * (sqrt ((n + 1) * E))^2)
```

such that uniform curvature is at most `H * trainableNormSq`.  Together with
the previously compiled scalar bridge, `eta * H <= 1` now gives the exact
one-half descent margin without a new analytic axiom.

This is a deterministic finite-sum closure, not a stopped-path theorem: the
remaining work is to produce those scalar caps and row energy uniformly along
the accepted candidate segment, establish the schedule inequality, and join
that event to residual-local PL and the tail/horizon probability ledger.  The
unconditional main theorem remains unproved.

The current source inventory is **81,733** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**82,202 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.OuterPhaseDirectionalEnvelopeQuadratic
lake build MMNNTrain.NetworkFirstVariationUniformEnvelopeQuadratic
lake build MMNNTrain.NetworkSecondVariationUniformEnvelopeQuadratic
lake build MMNNTrain.PopulationLossUniformCurvatureQuadratic
```

## Full-entry static curvature-schedule milestone

`InitializationFullEntryQuadraticCurvature.lean` derives the literal row
energy `E = r * W^2` from the coordinatewise full-entry outer-weight cap and
specializes the quadratic curvature theorem.  The curvature coefficient is
also proved monotone in its nonnegative residual cap.

`InitializationFullEntryStaticCurvatureSchedule.lean` removes the remaining
gradient-dependent quantity from the first candidate-step schedule.  It names
the full-entry base residual cap `R0`, four-block gradient-norm cap `G`, and
the candidate amplitude cap `U = A + eta * R0`.  Finite Cauchy--Schwarz and
the existing gradient-norm estimate prove the uniform first-variation cap

```text
F <= sqrt ((4 * (n + 1) + 2 * (n * U * sqrt ((n + 1) * r * W^2))^2) * G).
```

Consequently the candidate residual cap is the scalar `R0 + eta * F`, and
`eta * H_entry <= 1` gives the exact one-half population-loss decrease for
the first full-entry gradient step.  This is no longer a curvature or
gradient-dependent hypothesis; it is a completely displayed scalar schedule
condition in the entry parameters, width, and target coefficients.

It is deliberately only a first-step result.  It does not prove that outer
row energy, gradient caps, the same schedule, residual-local PL, or their
probability event persist along a stopped trajectory.  The unconditional main
theorem remains unproved.

The current source inventory is **82,033** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**82,502 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.PopulationLossUniformCurvatureQuadratic
lake build MMNNTrain.InitializationFullEntryQuadraticCurvature
lake build MMNNTrain.InitializationFullEntryStaticCurvatureSchedule
```

## Full-entry stopped-ball quadratic descent milestone

`InitializationFullEntryStoppedBallCaps.lean` proves that a genuine
Euclidean/Frobenius ball of radius `rho` about decoded full entry has the
pointwise caps

```text
|outputAmplitude k| <= A + rho
|residual x| <= B + rho + n * (A + rho) + coefficientSum.
```

The proof uses the exact Euclidean coordinate distance, the finite output
block, and `|sin| <= 1`; no hidden-coordinate or probabilistic assumption is
inserted.  The fixed outer row energy remains `r * W^2` throughout the ball.

`PopulationLossQuadraticCurvatureDescent.lean` composes literal
candidate-segment residual/output caps, row energy, and `eta * H <= 1` into
one-half descent.  `InitializationFullEntryStoppedBallQuadraticDescent.lean`
then specializes it: if every parameter on the actual negative-time candidate
segment lies in that full-entry ball, the fully explicit stopped-ball scalar
schedule gives exact population-loss half descent.

The segment-in-ball premise is intentionally retained.  Establishing it for
the full stopped trajectory, proving its schedule inequality at every
post-entry rate, and combining it with the residual-local covariance good
event and probability ledger are still open.  The unconditional main theorem
remains unproved.

The current source inventory is **82,299** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**82,768 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.PopulationLossQuadraticCurvatureDescent
lake build MMNNTrain.InitializationFullEntryStoppedBallCaps
lake build MMNNTrain.InitializationFullEntryStoppedBallQuadraticDescent
```

## Full-entry post-entry stopped-ball bridge milestone

`InitializationFullEntryPostEntryBallBridge.lean` now connects the decoded
full-entry center to the *actual* initialized post-entry run.  The first kick
has exact Euclidean/Frobenius displacement at most

```text
etaKick * sqrt (fullEntryGradientNormSqCap).
```

Triangle inequality transfers every post-entry candidate ball to the decoded
entry ball after adding that one displayed kick radius.  The existing identity
between a forward candidate segment and its negative-time affine perturbation
then discharges the stopped-ball Taylor interval without redoing calculus.
Consequently a post-entry-centered candidate certificate and the explicit
stopped-ball scalar schedule yield one-half descent for the actual next
post-entry iterate of `initializedPopulationGradientRun`.

This remains conditional on the post-entry candidate containment and scalar
schedule at the chosen time.  In particular, it does not establish uniform
trajectory containment, persistent curvature, the residual-local covariance
event, its probability charge, or the analytic tail.  The unconditional main
theorem remains unproved.

The current source inventory is **82,497** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**82,966 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryPostEntryBallBridge
```

## Full-entry manuscript-budget descent milestone

`InitializationFullEntryManuscriptBudgetDescent.lean` composes the prior
manuscript weighted-energy/radius candidate-containment theorem with the new
decoded-to-post-entry bridge.  Thus the existing accepted-path bound,
weighted-energy budget, loss bound, tangent margin, and explicit stopped-ball
schedule now give the literal one-half descent inequality for the actual
initialized post-entry step.  No duplicate Taylor or kernel proof is used.

The listed energy, accepted-path, loss, tangent-margin, and scalar-schedule
conditions are still hypotheses.  Proving them uniformly on the required
good event, then combining them with residual-local PL and the probability
ledger, remains the analytic closure problem.  The unconditional main theorem
remains unproved.

The current source inventory is **82,563** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,032 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetDescent
```

## Full-entry manuscript-budget finite-prefix milestone

`InitializationFullEntryManuscriptBudgetPrefix.lean` now closes the finite
post-entry half-descent loop without assuming a full-horizon path certificate.
For every `t < N`, strong induction supplies the earlier half-descent steps;
their telescoped weighted energy provides the manuscript accepted-path bound
at prefix length `t`.  The compiled manuscript-budget descent bridge then
gives the actual step-`t` one-half decrease.  This is a genuine finite prefix
closure, not an all-time tail theorem.

The theorem still takes the full-entry event, entry-loss bound, scalar budget,
candidate tangent margin, and explicit stopped-ball schedule as hypotheses.
It does not establish the residual-local covariance/PL condition, the
uniform Taylor/curvature inputs, or their probability charges.  The
unconditional main theorem remains unproved.

The current source inventory is **82,682** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,151 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetPrefix
```

## Full-entry manuscript-budget finite-hitting milestone

`InitializationFullEntryManuscriptBudgetHitting.lean` feeds the compiled
full-entry finite-prefix descent theorem into the existing initialized
stopped-prefix capture theorem, with its radius instantiated as `3 rho / 4`.
Consequently the full-entry event, entry and scalar prefix budget, candidate
margin, explicit stopped-ball schedule, first-time capture-or-PL alternative,
and positive-time residual-local PL input imply `HitsBy` at the exact paper
horizon for the actual initialized run.  No second trajectory induction or
post-horizon tail condition is introduced.

The residual-local PL field, its persistence under the stopped path, and the
probability event supporting all scalar inputs remain hypotheses.  This is a
conditional deterministic first-hitting bridge; the unconditional main
theorem remains unproved.

The current source inventory is **82,752** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,221 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetHitting
```

## Full-entry manuscript-budget scalar-schedule milestone

`InitializationFullEntryManuscriptBudgetSchedule.lean` proves that the exact
full-entry stopped-ball quadratic curvature coefficient is nonnegative.
Together with `learningRate_lt_twiceInfinity`, a single scalar inequality
`2 * etaInfinity * C <= 1` then supplies the needed schedule inequality for
every post-entry time.  The finite-prefix and hitting bridges consequently no
longer need an independently supplied rate condition at each time.

The scalar calibration for this exact coefficient is still an analytic input:
the manuscript's existing asymptotic curvature coefficient has not been
identified with `C`.  The tangent candidate margin, residual-local PL, and
their probability event remain open, so the unconditional main theorem is
unproved.

The current source inventory is **82,841** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,310 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.Schedule
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetSchedule
```

## Full-entry post-entry tangent-envelope milestone

`InitializationFullEntryPostEntryTangentEnvelope.lean` bounds the literal
stopped-ball tangent diagonal envelope about the actual post-entry center by
`fullEntryPostEntryTangentDiagonalCap`.  Its proof uses the exact first
population-gradient update, the full-entry output-amplitude/outer-weight
bounds, and finite summation only.  The candidate-step margin consequently
follows from one explicit scalar inequality involving this cap and `E`.

No tangent lower bound, residual-local PL inequality, or asymptotic scalar
calibration follows from this upper envelope.  The unconditional main theorem
remains unproved.

The current source inventory is **82,993** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,462 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryPostEntryTangentEnvelope
```

## Full-entry manuscript-budget scalar-hitting milestone

`InitializationFullEntryManuscriptBudgetScalarHitting.lean` composes the
finite-prefix/hitting theorem with the scalar schedule and post-entry tangent
cap reductions.  Its exact paper-horizon conclusion for an initialized sample
now needs only the entry/budget and first-time capture-or-PL inputs, the two
displayed scalar calibrations, and positive-time residual-local PL on the
accepted subball.  It contains no per-time schedule family, candidate segment
premise, or finite-sum tangent-envelope hypothesis.

The two scalar calibrations and the residual-local PL/probability event are
still genuine analytic obligations.  The unconditional main theorem remains
unproved.

The current source inventory is **83,060** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,529 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetScalarHitting
```

## Full-entry manuscript-budget product-energy hitting milestone

`InitializationFullEntryManuscriptBudgetScalarHittingPL.lean` replaces the
remaining positive-time PL family in the scalar hitting bridge by one
`ProductTangentKernelEnergyLowerOnTrainableBall` condition on the accepted
`3 rho / 4` ball.  This is the exact conclusion supplied by the existing
full-entry covariance lower-bound route, so no pointwise PL reproof is needed.

Establishing that ballwise product-energy lower bound with its residual-local
covariance event and probability charge remains the central analytic gap.
The unconditional main theorem remains unproved.

The current source inventory is **83,117** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,586 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetScalarHittingPL
```

## Full-entry covariance-to-hitting milestone

`InitializationFullEntryManuscriptBudgetCovarianceHitting.lean` now composes
the existing full-entry covariance-to-product-energy theorem with the scalar
manuscript-budget hitting bridge.  Its named coefficient is exactly
`n * (2 * (kappa - 2 * (r * W * (n + 1) * (3 * rho / 4))))`, so a uniform
covariance lower inequality on the actual post-entry center and accepted ball
gives the exact paper-horizon `HitsBy` conclusion without a separate PL proof.

This is a conditional composition only: it does not establish the covariance
lower inequality, its positive coefficient/rate calibration, residual-local
persistence, or a probability charge.  The unconditional main theorem remains
unproved.

The current source inventory is **83,190** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,659 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetCovarianceHitting
```

## Full-entry residual-local determinant hitting milestone

`InitializationFullEntryManuscriptBudgetResidualLocalHitting.lean` supplies
the scalar hitting bridge from the existing determinant-certified
target-projection PL theorem at each current residual.  Its coefficient uses
the transported radius `etaKick * sqrt(gradientCap) + 3 rho / 4`, explicitly
adding the first-kick displacement before applying the decoded-entry ball
theorem.  This removes the unrealizable all-ambient-`L2` covariance premise
from the positive-time route.

The theorem still assumes uniform relative target-projection residual control
on that transported ball, the determinant/direct-Taylor data, the separate
time-zero capture-or-PL alternative, and all scalar calibrations.  Constructing
and charging that moving good event remains the central analytic task; the
unconditional main theorem remains unproved.

The current source inventory is **83,315** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,784 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetResidualLocalHitting
```

## Full-entry residual-local lower-shell entry milestone

`InitializationFullEntryResidualLocalEntryAlternative.lean` now derives the
time-zero capture-or-PL alternative from the same transported-ball
relative target-projection condition used by the positive-time residual-local
bridge.  On the existing full-entry/lower-residual shell, the entry theorem
uses the tail PL coefficient directly, so no independent entry-PL hypothesis
remains in this route.

The entry scale and positivity conditions, uniform transported-ball residual
condition, determinant/direct-Taylor data, and probability of their joint good
event are still hypotheses.  The unconditional main theorem remains unproved.

The current source inventory is **83,402** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,871 Lean lines** total).  Targeted build
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryResidualLocalEntryAlternative
```

## Full-entry post-entry energy-cap milestone

`InitializationFullEntryPostEntryEnergy.lean` makes the canonical entry
budget `E0 = (B + n * A + coefficientSum)^2 / 2` available directly at the
actual post-entry iterate.  It combines the existing full-entry loss bound
with the existing one-step population-gradient descent theorem under the
single scalar first-kick condition `etaKick * Ckick <= 1`.

The scalar curvature calibration, the positive-time residual-local condition,
and the probability event remain open.  This establishes only a deterministic
initial-energy interface; the unconditional main theorem remains unproved.

The current source inventory is **83,462** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**83,931 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryPostEntryEnergy
```

## Canonical-energy residual-local hitting milestone

`InitializationFullEntryCanonicalEnergyResidualLocalHitting.lean` specializes
the determinant-certified residual-local hitting theorem to the canonical
post-entry cap.  Thus full entry and the scalar first-kick curvature condition
now discharge the separate entry-energy premise in that route.

The transported residual condition, determinant/direct-Taylor data, scalar
budget, margin, and schedule calibrations remain explicit hypotheses.  No
probability claim or unconditional main theorem is obtained.

The current source inventory is **83,542** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**84,011 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalEnergyResidualLocalHitting
```

## Canonical lower-shell residual-local hitting milestone

`InitializationFullEntryCanonicalResidualLocalHitting.lean` combines the
canonical energy cap with the lower-shell entry theorem.  On that shell, one
transported target-projection condition now supplies both time-zero
capture-or-PL and every later local PL use; callers no longer provide either
as an opaque field.

`InitializationFullEntryCanonicalResidualLocalLogDegreeHitting.lean` further
sets the source Taylor degree to the existing full-entry Cauchy logarithmic
degree and proves its `delta` error bound.  The remaining direct-Taylor input
is the high-Gram determinant, rather than an arbitrary Taylor-error premise.

The moving residual condition, determinant/margin, scalar budget, margin and
schedule calibrations, and a joint probability estimate remain open.  In
particular, this fixed-envelope logarithmic degree is not yet calibrated to
the manuscript's width-rate ledger; the unconditional main theorem remains
unproved.

The current source inventory is **83,748** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**84,217 Lean lines** total).  Targeted builds
passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalResidualLocalHitting
lake build MMNNTrain.InitializationFullEntryCanonicalResidualLocalLogDegreeHitting
```

## Literal high-Gram determinant milestone

`InitializationFullEntryCanonicalResidualLocalSelfDetHitting.lean` sets the
auxiliary determinant lower bound equal to the literal direct-Taylor high-target
Gram determinant.  Positive semidefiniteness supplies its nonnegativity, so the
canonical lower-shell hitting route has no arbitrary `d <= det` field.

What remains is substantive: a useful positive determinant/margin, the moving
relative-residual condition, the scalar calibrations, and their joint
probability estimate.  The unconditional main theorem remains unproved.

The current source inventory is **83,853** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**84,322 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalResidualLocalSelfDetHitting
```

## Full-entry stopped-ball residual motion milestone

`InitializationFullEntryResidualL2StoppedBallMovement.lean` proves a direct
deterministic transport bound from a decoded full-entry initialization.  At a
trainable Euclidean/Frobenius distance at most `R`, the outer-feature synthesis
changes by at most

```text
n * R + n * A * (r * W * (n + 1) * R),
```

and the normalized residual changes by at most that quantity plus `R` for the
output-bias displacement.  The proof uses the existing rowwise feature-motion
and output-decomposition theorems; it introduces no probability or dynamics
hypothesis.

This is only a numerator/denominator transport ingredient.  It does not prove
the initial relative target-projection event, a residual floor on the full
stopped ball, the scalar inequality needed to preserve a relative ratio, or
their probability estimate.  Thus the moving-residual condition and the
unconditional main theorem remain open.

The current source inventory is **84,045** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**84,514 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryResidualL2StoppedBallMovement
```

## Stopped-ball relative-residual transport milestone

`InitializationFullEntryResidualL2StoppedBallRelativeTransport.lean` packages
the previous displacement estimate as

```text
D(R) = R + n * R + n * A * (r * W * (n + 1) * R).
```

It proves that the target-projection defect is two-Lipschitz in normalized
`L²`, the residual norm loses at most `D(R)`, and an initialized lower-shell
point satisfies the exact ballwise relative-residual condition from an initial
relative defect and the displayed scalar comparison.  Full entry itself now
supplies the formerly separate ceiling `B + n * A + coefficientSum`.  Thus
these inputs provide a compiled proof term for the universal stopped-ball
premise consumed by the residual-local hitting route.

The theorem does not establish the initial relative defect, the needed scalar
calibration, or their joint high-probability event.  It does not by itself
prove the unconditional main theorem.

The current source inventory is **84,331** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**84,800 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryResidualL2StoppedBallRelativeTransport
```

## Canonical self-determinant initial-relative hitting milestone

`InitializationFullEntryCanonicalResidualLocalSelfDetInitialRelativeHitting.lean`
feeds the full-entry stopped-ball transport theorem directly into the literal
high-Gram-determinant hitting route.  It replaces the previous universal
moving-residual field by precisely an initial relative target-projection
defect and the displayed scalar transport inequality at radius
`etaKick * sqrt(gradientCap) + 3 rho / 4`.

This is an interface reduction, not a probability proof: the initial defect,
its scalar calibration, high-Gram/margin data, remaining dynamics scalars,
and their joint good event remain genuine hypotheses.  The unconditional main
theorem remains unproved.

The current source inventory is **84,447** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**84,916 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalResidualLocalSelfDetInitialRelativeHitting
```

## Canonical self-determinant projected-high-shell hitting milestone

`InitializationFullEntryCanonicalResidualLocalSelfDetHighShellHitting.lean`
replaces the initial relative-defect field in the preceding theorem with the
existing direct-Taylor projected-high shell.  Its explicit scalar shell budget
converts the high approximation radius, source-amplitude radius, and existing
lower residual floor into the required initialized relative residual bound.

The remaining analytic/probabilistic obligation is now concrete: calibrate
that shell, the stopped-ball transport scalar inequality, the high-Gram and
dynamics scalars, and their joint good-event probability.  This does not
prove the unconditional main theorem.

The current source inventory is **84,558** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**85,027 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalResidualLocalSelfDetHighShellHitting
```

## Uniform-determinant projected-high-shell hitting milestone

`InitializationFullEntryCanonicalResidualLocalHighShellHitting.lean` uses a
fixed lower bound `d` for the direct-Taylor high-target Gram determinant,
rather than defining the tail coefficient by the sample's literal determinant.
Together with the projected-high shell and stopped-ball transport, this gives
the same exact `HitsBy` conclusion with a coefficient that can be uniform over
a good event.

It leaves the uniform determinant lower-tail estimate, shell calibration,
stopped-ball scalar comparison, and joint probability ledger open.  Thus the
unconditional main theorem is still unproved.

The current source inventory is **84,673** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**85,142 Lean lines** total).  The targeted
build passed with Lean `4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalResidualLocalHighShellHitting
```

## Amplitude-tail projected-high shell probability milestone

The projected-high shell now has a genuine upper-tail construction.  On full
entry, the off-target direct-Taylor high approximation is at most
`(1 + delta + tau) * ||xi||`; the standardized amplitude-energy shell supplies
`||xi|| <= sqrt(n) * amplitudeCap` with its existing finite Gaussian union
tail.  Intersecting that event with any compiled lower-residual shell yields a
real-measure lower bound for the projected-high shell.  The trigonometric
five-row-Gram lower-residual ledger is instantiated as one such input.

This is deliberately distinct from the fifth-singular-value small-ball bound:
that bound remains anti-concentration information and is not used to claim a
likely small high output.  The new bridge also does not relate the five-row
residual Gram determinant to the required direct-Taylor 2-by-2 target Gram.
The remaining unconditional obligations include that target-Gram lower tail,
the scalar radius comparison, stopped-ball calibration, and their joint
probability ledger.

The following changed Lean modules passed targeted builds with Lean
`4.34.0-rc2`:

```sh
lake build MMNNTrain.InitializationTargetProjectionDirectTaylorHigh
lake build MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellBridge
lake build MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability
```

The current source inventory is **84,843** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**85,312 Lean lines** total).

## Joint projected-high shell and target-Gram ledger

`InitializationTargetProjectionDirectTaylorHighJointProbability.lean` names
the environment-only event on which the direct-Taylor 2-by-2 target Gram has
determinant at least `d`.  A measurable determinant event and its environment
tail can now be intersected with the projected-high shell while charging that
tail exactly once.  The concrete trigonometric lower-residual and
amplitude-energy ledger is also composed into this joint event.

This is the correct probability endpoint for the remaining Gram analysis.  It
does not prove that the determinant event is measurable or likely; those are
still the missing analytic target-Gram lower-tail results.  It also does not
discharge the independent scalar and stopped-path dynamics hypotheses.

The changed module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationTargetProjectionDirectTaylorHighJointProbability
```

The current source inventory is **85,000** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**85,469 Lean lines** total).

## Target-Gram determinant measurability reduction

`InitializationTargetProjectionDirectTaylorHighJointMeasurability.lean`
reduces measurability of the target-Gram lower event to measurability of the
four scalar entries of its literal `2 x 2` direct-Taylor high Gram.  It also
proves measurability of the complete-initialization pullback of that event.

This does not claim that the hard spectral-cutoff construction has measurable
entries, and does not give any determinant lower tail.  Those are separate
analytic obligations; the reduction only fixes their precise finite form.

The changed module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationTargetProjectionDirectTaylorHighJointMeasurability
```

The current source inventory is **85,068** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**85,537 Lean lines** total).

## Direct-Taylor high-cutoff error milestone

`InitializationDirectTaylorHighCompressionError.lean` separates the hard
spectral cutoff error from the pre-existing source-to-direct-Taylor error. It
defines the uncut finite direct-Taylor compression as a continuous map and
proves, for `0 < tau`, that its difference from the literal high-sector map
has operator norm at most `tau`. The same bound is proved after taking the
output coordinate.

This is an economical deterministic bridge toward replacing hard spectral
selectors in the remaining probability analysis with an uncut finite
compression. It does **not** prove a transfer of a target-Gram determinant
lower bound, measurability of the hard cutoff, or any determinant lower tail.
Those remain the analytic closure obligations.

The changed module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationDirectTaylorHighCompressionError
```

The current source inventory is **85,195** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**85,664 Lean lines** total).

## Uncut direct-Taylor target-Gram milestone

`TargetDirectTaylorCompressionGram.lean` defines the output covariance and
literal `2 x 2` target Gram of the uncut finite direct-Taylor compression. It
proves that source-map error `delta` gives covariance error
`2 * delta + delta^2`, with no spectral-cutoff term. A raw determinant and
trace certificate consequently yields the corresponding lower form for the
actual initialized output covariance on the target space.

This is a stronger deterministic route than transferring a raw certificate
through the hard high-sector selector: the finite raw compression can be used
directly. It does not prove measurability or a lower-tail estimate for that
raw Gram determinant, nor does it yet connect the new certificate to the
stopped-path hitting theorem. The unconditional main theorem remains unproved.

The changed module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.TargetDirectTaylorCompressionGram
```

The current source inventory is **85,483** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**85,952 Lean lines** total).

## Raw direct-Taylor residual-local dynamics milestone

`TargetDirectTaylorCompressionResidual.lean` transports the uncut finite
direct-Taylor target-Gram determinant/trace certificate from the target
projection to an arbitrary relatively aligned residual.  It also gives the
initial population-gradient PL inequality with the exact raw loss
`2 * delta + delta^2`.

`InitializationFirstKickRawTaylorTargetResidual.lean` and
`InitializationStoppedRawTaylorResidualLocalPL.lean` then reuse the existing
general covariance transports to supply, respectively, the literal first-kick
gradient-energy lower form and stopped-ball residual-local PL.  Thus a raw
finite-Gram certificate has a compiled dynamics route without any high-sector
spectral selector.

This does not establish that the raw Gram determinant event is measurable or
likely, nor the relative-residual, scalar-budget, or joint stopped-path event
closures.  The unconditional main theorem remains unproved.

The changed modules passed their targeted Lean `4.34.0-rc2` builds:

```sh
lake build MMNNTrain.TargetDirectTaylorCompressionResidual
lake build MMNNTrain.InitializationFirstKickRawTaylorTargetResidual
lake build MMNNTrain.InitializationStoppedRawTaylorResidualLocalPL
```

The current source inventory is **85,603** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**86,072 Lean lines** total).

## Raw determinant-only analytic interface

`TargetDirectTaylorCompressionTraceUpper.lean` proves that the uncut
direct-Taylor covariance has norm at most `(1 + delta)^2`.  Its literal
two-coordinate Gram therefore has trace at most
`(1 + delta)^2 * (1 + centeredTargetL2Energy)`.  The determinant alone now
gives the raw target coercivity and relative-residual covariance forms; no
separate trace tail is required.

`InitializationTargetProjectionDirectTaylorCompressionMeasurability.lean`
defines the raw determinant event and reduces its Borel measurability to the
four finite scalar Gram entries.  Unlike the old high-sector event, this
reduction contains no spectral-projector selection.

The remaining analytic input is a measurable lower-tail bound for that raw
determinant, followed by the already-explicit relative-residual, scalar, and
joint stopped-path closures.  The unconditional main theorem remains
unproved.

The changed modules passed their targeted Lean `4.34.0-rc2` builds:

```sh
lake build MMNNTrain.TargetDirectTaylorCompressionTraceUpper
lake build MMNNTrain.TargetDirectTaylorCompressionResidual
lake build MMNNTrain.InitializationTargetProjectionDirectTaylorCompressionMeasurability
```

The current source inventory is **85,893** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**86,362 Lean lines** total).

## Raw determinant-to-hitting milestone

`InitializationFullEntryManuscriptBudgetResidualLocalHitting.lean` now exposes
the certificate-independent stopped-ball local-PL-to-`HitsBy` bridge.
`InitializationStoppedRawTaylorResidualLocalPL.lean` instantiates the raw
direct-Taylor stopped-ball PL form using the deterministic trace cap, so it
requires no trace-tail premise.  Finally,
`InitializationFullEntryRawTaylorResidualLocalHitting.lean` composes these
results: a full-entry raw determinant lower bound, direct-Taylor error,
relative target-projection control on the stopped ball, and the displayed
scalar/entry conditions imply capture by the literal paper horizon.

This is an end-to-end deterministic conditional bridge, not the main theorem.
It leaves four independent closures open: measurability and a lower-tail bound
for the raw determinant, stopped-path relative-residual transport, scalar
calibration (including the entry alternative), and a joint probability ledger.

The changed modules passed their targeted Lean `4.34.0-rc2` builds:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetResidualLocalHitting
lake build MMNNTrain.InitializationStoppedRawTaylorResidualLocalPL
lake build MMNNTrain.InitializationFullEntryRawTaylorResidualLocalHitting
```

The current source inventory is **86,133** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**86,602 Lean lines** total).

## Canonical raw log-degree hitting milestone

`InitializationFirstKickRawTaylorTargetResidual.lean` now carries the raw
first-kick energy lower form through the existing relative-residual transport.
The deterministic raw trace cap is supplied internally.  On the full-entry
lower-residual shell,
`InitializationFullEntryRawTaylorEntryAlternative.lean` consequently derives
the literal time-zero capture-or-PL alternative from the raw determinant.

`InitializationFullEntryCanonicalRawTaylorResidualLocalHitting.lean` then
uses the established canonical post-entry energy cap, and
`InitializationFullEntryCanonicalRawTaylorLogDegreeHitting.lean` substitutes
the explicit Cauchy logarithmic degree.  Its conditional `HitsBy` conclusion
has no independent source-error, entry-energy, or time-zero alternative
premise.

The unconditional main theorem remains unproved.  The endpoint still assumes
a raw determinant lower bound, transported relative-residual control, all
scalar margins/budgets, and the lower shell.  Proving those conditions jointly
measurable and likely is the remaining analytic-probabilistic closure.

The changed modules passed their targeted Lean `4.34.0-rc2` builds:

```sh
lake build MMNNTrain.InitializationFirstKickRawTaylorTargetResidual
lake build MMNNTrain.InitializationFullEntryRawTaylorEntryAlternative
lake build MMNNTrain.InitializationFullEntryCanonicalRawTaylorResidualLocalHitting
lake build MMNNTrain.InitializationFullEntryCanonicalRawTaylorLogDegreeHitting
```

The current source inventory is **86,571** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,040 Lean lines** total).

## Joint environment-source regularity milestone

`InitialFeatureEnvironmentMeasurability.lean` now proves joint continuity and
joint Borel measurability of the direct outer feature in the finite
non-amplitude environment and source coordinate.  The companion
`InitializationHiddenResponseL2Fields.lean` theorem does the same for the
cosine--outer-weight response feature.  Consequently,
`InitializationSourceGramMeasurability.lean` no longer needs its private
Caratheodory argument: its finite source-column field is directly jointly
measurable, which shortens the existing source-Gram proof.

This is preparatory regularity for the raw direct-Taylor determinant event,
not its claimed closure.  The raw Taylor polynomial still evaluates
`iteratedDerivWithin` at a boundary point; joint measurability of those
parameter-dependent derivatives, hence actual measurability and a lower-tail
bound for the raw determinant, remain open.

The changed modules passed targeted Lean `4.34.0-rc2` builds:

```sh
lake build MMNNTrain.InitialFeatureEnvironmentMeasurability
lake build MMNNTrain.InitializationHiddenResponseL2Fields
lake build MMNNTrain.InitializationSourceGramMeasurability
```

## Parametric boundary Taylor-coefficient measurability milestone

`InitializationParametricTaylorMeasurability.lean` proves the economical
generic lemma needed at the boundary of `[0,1]`: if `F (e, x)` is jointly
smooth, then every function
`e ↦ iteratedDerivWithin m (F e) (Icc 0 1) 0` is Borel measurable.  Its proof
uses `ContDiff.fderiv_apply` inductively and replaces the within-derivative by
the ordinary derivative using the `UniqueDiffOn` property of the interval.

The direct outer feature and cosine--outer-weight response are now jointly
smooth in the finite non-amplitude environment and source variable.  After
the affine source rescaling, the generic lemma therefore supplies every
boundary Taylor coefficient for both literal canonical-lift source columns
used by the raw direct-Taylor compression.

This closes derivative-coefficient measurability, not raw determinant
measurability or its lower tail.  Still required are a measurable finite
polynomial/Gram-entry assembly, a quantitative lower-tail estimate, the
stopped-path relative-residual condition, scalar calibration, and their joint
probability ledger.

The changed modules passed targeted Lean `4.34.0-rc2` builds:

```sh
lake build MMNNTrain.InitialFeatureEnvironmentMeasurability
lake build MMNNTrain.InitializationHiddenResponseL2Fields
lake build MMNNTrain.InitializationParametricTaylorMeasurability
```

The current source inventory is **86,865** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,334 Lean lines** total).

## Raw direct-Taylor determinant measurability milestone

`InitializationDirectTaylorTargetGramMeasurability.lean` closes the finite
measurability assembly for the literal uncut direct-Taylor target Gram.  It
reuses the existing `sourceTaylorCoefficient` API and rewrites each direct
Taylor adjoint coordinate as a finite real Taylor correlation.  Thus no
measurable-space structure on `Lp` is assumed: the four raw Gram entries are
finite sums of products of scalar measurable coefficients.  The existing
two-by-two determinant reduction then proves both the environment determinant
event and its complete-initialization pullback measurable.

This closes only the Borel side of the raw determinant condition.  It gives no
positive determinant lower bound, no lower-tail probability estimate, and no
stopped-path or scalar-calibration conclusion.  The unconditional main theorem
therefore remains unproved; its remaining dominant closures are the raw
determinant lower tail, transported relative-residual control, scalar budgets,
and one joint probability ledger.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationDirectTaylorTargetGramMeasurability
```

The current source inventory is **87,094** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,563 Lean lines** total).

## Raw direct-Taylor initial-relative transport milestone

`InitializationFullEntryCanonicalRawTaylorInitialRelativeHitting.lean` removes
the raw route's universal stopped-ball relative-residual premise.  It composes
the existing full-entry residual movement estimate with the canonical raw
direct-Taylor hitting theorem: an initial target-projection ratio and the one
explicit movement/floor scalar comparison imply the required relative ratio at
every stopped-ball parameter.

The raw determinant lower-tail problem is untouched.  The new theorem still
assumes an initial relative defect, the displayed transport calibration, the
raw determinant lower bound, and the remaining scalar data.  Establishing a
jointly likely initialization event for those hypotheses remains necessary for
the unconditional main theorem.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalRawTaylorInitialRelativeHitting
```

The current source inventory is **87,211** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,680 Lean lines** total).

## Raw direct-Taylor shell/determinant probability milestone

`InitializationDirectTaylorRawJointProbability.lean` gives the exact
probability ledger for the existing projected-high residual shell intersected
with the raw direct-Taylor determinant event.  The now-proved measurability of
the raw event is used internally to pull its environment-tail charge through
the non-amplitude projection.  Consequently a future raw lower-tail estimate
is subtracted exactly once from the shell lower probability.

This is a probability composition theorem, not a raw determinant lower-tail
estimate.  It retains that tail as its analytic hypothesis and does not yet
include the remaining scalar-calibration good events, so the unconditional
main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationDirectTaylorRawJointProbability
```

The current source inventory is **87,277** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,746 Lean lines** total).

## Raw direct-Taylor projected-high-shell hitting milestone

`InitializationFullEntryCanonicalRawTaylorHighShellHitting.lean` feeds the
existing projected-high source shell directly into the raw direct-Taylor
determinant route.  The shell supplies full entry, the residual floor, and the
initial target-projection ratio; the compiled stopped-ball transport supplies
the later ratio.  Thus a raw determinant lower bound and the named scalar
calibrations give the exact paper-horizon `HitsBy` conclusion.

The theorem is intentionally conditional: it does not prove the raw
determinant lower-tail or any displayed scalar calibration.  Those are now the
remaining inputs to a high-probability endgame, alongside their final ledger.
The unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalRawTaylorHighShellHitting
```

The current source inventory is **87,388** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,857 Lean lines** total).

## Raw direct-Taylor concrete shell-ledger milestone

The raw shell/determinant ledger now has its concrete trigonometric five-test
specialization.  It inserts the existing full-entry lower-residual and
amplitude-energy charges, leaving one explicit additional `gramTail` for the
raw determinant event.  No independence assertion is used, and no raw tail is
silently claimed.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build:

```sh
lake build MMNNTrain.InitializationDirectTaylorRawJointProbability
```

The current source inventory is **87,451** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,920 Lean lines** total).

## Manuscript-budget width-to-margin milestone

`InitializationFullEntryManuscriptBudgetMargin.lean` proves the exact scalar
conversion behind the candidate-step margin.  The existing manuscript energy
budget, together with the single displayed width calibration
`225 * etaInfinity * tangentCap <= 2 * paperHorizon`, implies
`4 * etaInfinity^2 * (2 * tangentCap * E) <= (rho / 10)^2`.  Its full-entry
specialization uses the literal post-entry tangent cap, so the scalar hitting
bridge can now receive the candidate margin from this one calibration instead
of assuming it separately.

This is an algebraic reduction, not an asymptotic calibration proof.  The
formalization does not establish the width inequality in the manuscript
parameter regime, the raw determinant lower tail, the remaining stopped-path
relative-residual/scalar conditions, or their joint probability ledger.  The
unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationFullEntryManuscriptBudgetMargin
```

The current source inventory is **87,503** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**87,972 Lean lines** total).

## High-to-raw direct-Taylor quadratic transfer milestone

`InitializationDirectTaylorHighRawQuadratic.lean` identifies the high spectral
direct-Taylor compression as the uncut compression after its orthogonal source
projection.  Consequently, for every output test function, the high covariance
quadratic form is at most the raw direct-Taylor covariance quadratic form, with
no cutoff or approximation loss.  The same fact is specialized to the two
centered target coordinates: the high target-Gram quadratic form is at most the
raw target-Gram quadratic form.

This supplies the economical deterministic direction needed to reuse a future
high-sector coercivity estimate as raw quadratic coercivity.  The module also
packages the corresponding initialized-covariance transfer: a high-Gram lower
form gives the raw covariance lower form with error loss `2 * delta + delta^2`,
rather than the high-route loss involving `delta + tau`.  The cutoff may still
occur in the assumed high-Gram form; it contributes no additional transfer
loss.  The result does not prove that high-sector lower bound, a raw Gram
determinant comparison or lower tail, or any probability conclusion.  The
unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationDirectTaylorHighRawQuadratic
```

The current source inventory is **87,620** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**88,089 Lean lines** total).

## High-to-raw direct-Taylor determinant transfer milestone

`TwoByTwoGramDeterminantMonotonicity.lean` proves the reusable finite fact
that adding a positive-semidefinite real `2 x 2` matrix cannot decrease its
determinant.  `InitializationDirectTaylorHighRawDeterminant.lean` applies it
to the high and uncut direct-Taylor target Grams.  The already compiled
quadratic comparison makes their difference positive semidefinite, hence
the literal high determinant is at most the raw determinant.  Consequently,
every lower threshold for the high target Gram is immediately a lower
threshold for the raw target Gram.

This is a deterministic interface only.  It does not supply a positive high
or raw determinant threshold, prove either determinant lower tail, or turn a
samplewise threshold into a probability statement.  It does make a future
high-sector determinant analysis directly usable by the existing raw
covariance and hitting route.  The unconditional main theorem remains
unproved.

The changed Lean modules passed their targeted Lean `4.34.0-rc2` build and
axiom audits with only standard axioms:

```sh
lake build MMNNTrain.InitializationDirectTaylorHighRawDeterminant
```

The current source inventory is **88,024** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**88,493 Lean lines** total).

## High-determinant tail reuse milestone

`InitializationDirectTaylorHighRawDeterminantProbability.lean` turns the
deterministic high-to-raw determinant comparison into the exact probability
ledger needed by the raw route.  The high determinant event is contained in
the raw event, so its complement controls the raw-event complement after the
non-amplitude-environment pushforward.  The compiled raw shell intersection
ledger can therefore consume a high determinant-tail charge directly.

No lower-tail bound is supplied: the module transfers a proposed charge
without measurability or independence assumptions beyond those already used
by the raw ledger.  In particular, this does not establish that either
determinant event has probability tending to one.  The unconditional main
theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationDirectTaylorHighRawDeterminantProbability
```

The current source inventory is **88,109** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**88,578 Lean lines** total).

## Raw-Gram, scalar, and nonvacuous stopped-transport milestone

The next economical audit closes three finite interfaces and removes one
vacuous composition.  `RawGramTailCandidate.lean` identifies positive
definiteness and nonzero determinant of the raw two-coordinate target Gram
with linear independence of its two literal adjoint target vectors.  It also
proves pointwise determinant nonnegativity and strict positivity from a
nonzero determinant.  This is qualitative only: it does not provide the
uniform positive threshold or probability lower tail still needed by the
main theorem.

`ManuscriptScalarCandidate.lean` discharges the exact width cancellation
`etaInfinity * n = (log n)^(-M)` and its two immediate rate consequences.
The remaining inputs are explicitly finite bounds on the actual PL or
spectral coefficient; no such analytic bound is inferred here.

`StoppedResidualCandidate.lean` proves that the three former same-error
high-shell wrappers are impossible at a positive stopped radius: their
transport scalar inequality forces the movement allowance to vanish.  The
new `InitializationFullEntryCanonicalDistinctInitialHighShellHitting.lean`
uses the already compiled initial-relative hitting interface with separate
`initialRelativeError` and moving `relativeError`.  It reduces the future
analysis to two explicit calibrations: a stricter source-shell budget for the
initial error, and the distinct-error stopped-ball transport inequality.  It
does not assert either calibration.

Finally, the raw two-coordinate Gram is structurally degenerate for a
constant target because the centered target direction vanishes.  Since the
LaTeX theorem allows constant norm-one targets, its eventual proof must split
off a one-dimensional constant-target branch (or include an additional bias
coordinate); the present two-by-two determinant path cannot cover that case.

All four changed modules passed targeted Lean `4.34.0-rc2` builds and axiom
audits using standard axioms only:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalDistinctInitialHighShellHitting
lake build MMNNTrain.ManuscriptScalarCandidate
lake build MMNNTrain.RawGramTailCandidate
lake build MMNNTrain.StoppedResidualCandidate
```

The current source inventory is **88,429** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**88,898 Lean lines** total).

## Calibrated distinct-error and determinant-stability milestone

`DistinctInitialRelativeTransportCalibrationCandidate.lean` gives an
economical sufficient condition for the nonvacuous stopped-ball transport.
With moving error `e`, choose the initial error `e / 2`; it is enough that
the entry ceiling is at most `3 * floor / 2` and that
`12 * movementCap <= e * floor`.  The module proves the resulting transport
inequality in both abstract scalars and the literal full-entry variables.
Thus the distinct-error wrapper no longer needs an opaque transport premise;
the two displayed ceiling and movement calibrations are the exact remaining
requirements.

`DirectTaylorGramDeterminantStabilityCandidate.lean` supplies the finite
two-by-two perturbation step absent from Mathlib: four entrywise raw-Gram
errors transfer a reference determinant lower bound with the exact
first- and second-order error loss.  It is ready to consume a future
reference-Gram concentration theorem.  It does not assert that such a
reference, concentration estimate, or determinant-tail probability exists.

The constant-target audit confirms a separate required branch.  The output
bias provides only a width-independent mean-residual direction; it cannot
give the manuscript's width-scaled PL rate.  A constant target therefore
still needs a high-probability one-coordinate *output-feature covariance*
lower tail, together with the same stopped-path residual transport.  No
bias-only shortcut has been claimed.

Both changed modules passed targeted Lean `4.34.0-rc2` builds and axiom
audits using standard axioms only:

```sh
lake build MMNNTrain.DistinctInitialRelativeTransportCalibrationCandidate
lake build MMNNTrain.DirectTaylorGramDeterminantStabilityCandidate
```

The current source inventory is **88,561** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**89,030 Lean lines** total).

## Finite empirical Hoeffding core milestone

`FiniteEmpiricalMeanHoeffding.lean` packages the exact bounded independent
empirical-sum step needed by the five-mode row-Gram route.  It proves that
centering a finite `iIndepFun` family preserves independence and then applies
Mathlib's `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` with the literal
Hoeffding variance proxy `((||b - a||_+ / 2)^2)`.  Thus a future conditional
row-pair law can use one compiled lemma for every empirical covariance entry,
without reproving centering or the MGF argument.

This does not assert an MMNN tail estimate.  The next specialization still
needs the measurable conditionally independent joint `(outerBias k,
outerWeight k)` family, the bounded entry functions, a conditional population
five-mode margin, and a finite perturbation/union argument.  The uniform
shell/chord estimate and the separate one-dimensional constant-target branch
remain open.  The unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.FiniteEmpiricalMeanHoeffding
```

The current source inventory is **88,602** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**89,071 Lean lines** total).

## Joint outer-feature-row conditional-law milestone

`InitializationOuterFeatureRowConditionalLaw.lean` packages one complete outer
feature row as the pair `(outerBias k, outerWeightRow k)`.  It proves that the
pair is independent of every complementary initialization coordinate and has
its literal constant conditional distribution given that complement.  This is
the exact local probability primitive needed to expose one trigonometric row
without separately conditioning its phase and weights.

The result is deliberately a one-row law: its conditioning tuple contains all
other rows, so its fibers differ with `k` and it does not supply an
`iIndepFun` family across rows.  It therefore proves neither an empirical
Gram tail nor a population five-mode margin.  A shared-fiber product law, or
the planned two-stage bias/weight concentration argument, is still required;
the shell/chord, stopped-path, and constant-target closures remain open.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureRowConditionalLaw
```

The current source inventory is **88,697** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**89,166 Lean lines** total).

## Outer-bias product conditional-law milestone

`InitializationOuterBiasVectorConditionalLaw.lean` isolates the full vector
of initialized outer phases.  It proves coordinatewise independence, its
literal `Fin n` product law with marginal `fullPeriodUniformMeasure`,
independence from every non-bias initialization coordinate, and the resulting
constant conditional kernel after that complement is exposed.

This is the first stage of the economical two-stage covariance route: the
outer phases can now be averaged or concentrated on one common conditional
fiber before handling the Gaussian outer weights.  It does not give a joint
phase/weight row product law, factor a trigonometric coefficient through that
fiber, prove a covariance tail, or resolve the population margin and the
later shell/chord, stopped-path, and constant-target obligations.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasVectorConditionalLaw
```

The current source inventory is **88,822** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**89,291 Lean lines** total).

## Outer-bias fiber-lift milestone

`InitializationOuterBiasVectorEnvironmentLift.lean` gives the canonical raw
representative of a non-bias environment by setting all outer phases to zero.
It proves exact recovery of the environment tuple, agreement with a raw
sample on every non-bias coordinate, and measurability of that finite lift.
Together with the product conditional law, this is the deterministic base
needed to write a phase-only row functional on one common conditional fiber.

The lift alone neither reconstructs arbitrary phase vectors nor proves that
an actual trigonometric coefficient is row-local.  Thus it adds no covariance
tail, population margin, or first-kick shell/chord conclusion.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasVectorEnvironmentLift
```

The current source inventory is **88,876** `MMNNTrain` lines, **186** facade
lines, and **283** audit lines (**89,345 Lean lines** total).

## Lower finite empirical Hoeffding tail milestone

`FiniteEmpiricalMeanHoeffdingTwoSided.lean` derives the lower-tail companion
to the existing finite empirical Hoeffding lemma by applying that lemma to the
negated family.  The interval proxy is proved invariant under
`[a, b] ↦ [-b, -a]`, so the resulting exponent is exactly the existing
Hoeffding proxy and not a second estimate with altered constants.

Together, the two modules supply the two one-sided scalar bounds needed for a
future entrywise covariance deviation.  They still do not supply the common
row fiber, bounded MMNN coefficient family, 25-entry union, finite-five
perturbation, population margin, first-kick shell/chord estimate, stopped-path
transport, or constant-target branch.  The unconditional main theorem remains
unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.FiniteEmpiricalMeanHoeffdingTwoSided
```

After this milestone, the committed source inventory is **88,940** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**89,409 Lean lines**
total).

## Outer-bias fiber reassembly milestone

`InitializationOuterBiasFiberReassembly.lean` now reconstructs an exact raw
initialization sample from a complete non-bias environment and a full
outer-bias vector.  It proves both projections, exact split/reassembly,
compatibility with the zero-bias canonical lift, and joint measurability.  On
that fixed fiber it gives the literal formula
`sin (b k + outerBiasFiberPhaseOffset e k x)` for row `k`, hence proves that
changing all bias entries away from `k` leaves that initialized feature
unchanged.

This removes the deterministic phase-fiber ambiguity, but it is not a
coefficient integral, conditional concentration theorem, covariance tail, or
population margin.  The finite five-mode union/perturbation, the actual
first-kick shell/chord estimate, stopped transport, and constant-target branch
remain open; the unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberReassembly
```

After this milestone, the committed source inventory is **89,076** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**89,545 Lean lines**
total).

## Outer-weight row product-fiber milestone

`InitializationOuterWeightRowsFiberIndependence.lean` proves that all raw
outer-weight row vectors are an `iIndepFun` family, identifies the matrix law
as the finite product of their Gaussian row laws, and rewrites the existing
non-weight conditional kernel in exactly that product form.  This is the
second probability fiber required by the economical two-stage route.

It deliberately concerns only raw outer weights.  It neither produces joint
`(outerBias, outerWeight)` row independence nor factors a nonlinear
trigonometric coefficient through either fiber.  Consequently no empirical
five-mode tail, population margin, first-kick shell/chord event, transport
closure, or constant-target result follows; the unconditional main theorem
remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterWeightRowsFiberIndependence
```

After this milestone, the committed source inventory is **89,194** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**89,663 Lean lines**
total).

## Outer-bias fiber five-coefficient milestone

`InitializationOuterBiasFiberFiveCoefficient.lean` connects the deterministic
bias-fiber reassembly to the *actual* five-mode source coefficient.  It proves
joint measurability, its literal phase-offset integral formula, and invariance
of row `k` under all phase-vector changes away from coordinate `k`.  Thus the
common bias product fiber now reaches the coefficient that appears in the
five-by-five Gram, rather than only an abstract outer feature.

The result is deterministic/measurable bookkeeping only.  It does not provide
a conditional independent family of those nonlinear coefficients, an entry
tail, a 25-entry union, a finite perturbation transfer, or a positive
population margin.  The first-kick shell/chord, stopped-path, and
constant-target branches remain open; the unconditional main theorem remains
unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveCoefficient
```

After this milestone, the committed source inventory is **89,269** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**89,738 Lean lines**
total).

## Normalized five-mode row-statistic milestone

`InitializationOuterBiasFiberFiveRowStatistic.lean` defines the literal
width-rescaled contribution of one row to a five-mode Gram entry and proves it
lies in `[-1, 1]` whenever the width is nonzero.  The proof reuses the existing
coefficient bound and exact source-normalization cancellation, so this is the
short interval interface required by the finite Hoeffding bridge.

The interval bound is pointwise only.  It does not establish that these row
statistics form a conditionally independent family, nor an empirical tail,
25-entry union, perturbation/margin transfer, first-kick shell/chord result,
stopped-path transport, or the constant-target branch.  The unconditional main
theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveRowStatistic
```

After this milestone, the committed source inventory is **89,345** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**89,814 Lean lines**
total).

## Normalized row-sum to Gram-entry milestone

`InitializationOuterBiasFiberFiveGramDecomposition.lean` proves the exact
identity between the finite sum of normalized row products and width times the
actual five-mode Gram entry on a reassembled bias fiber.  Any future tail for
the row sum therefore transfers algebraically to the literal Gram entry, with
no determinant expansion or approximation.

This identity does not provide the required conditional row independence,
tail estimate, finite union, perturbation/margin transfer, first-kick
shell/chord event, stopped-path transport, or constant-target conclusion.  The
unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveGramDecomposition
```

After this milestone, the committed source inventory is **89,378** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**89,847 Lean lines**
total).

## Bias-fiber five-coefficient independence milestone

`InitializationOuterBiasFiberCoefficientIndependence.lean` proves that, after
the complete non-bias environment is frozen, the actual five-mode row
coefficients are jointly independent under the literal product phase law.  It
also proves the same fact for every fixed pairwise Gram summand.  This closes
the shared-fiber independence gap; together with the normalized interval bound
and row-sum identity, the compiled Hoeffding theorem is now applicable on
each fixed bias fiber.

It still does not establish a numerical tail for the original initialization
law: the rescaled-summand wrapper, conditional-kernel integration, and—most
importantly—the quantitative population-margin estimate are still needed.
The 25-entry union/perturbation, first-kick shell/chord, stopped-path, and
constant-target branches also remain open.  The unconditional main theorem is
unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberCoefficientIndependence
```

After this milestone, the committed source inventory is **89,486** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**89,955 Lean lines**
total).

## Fixed-bias-fiber five-mode Hoeffding milestone

`InitializationOuterBiasFiberFiveHoeffding.lean` applies the compiled upper
and lower finite Hoeffding bounds to the *actual* width-rescaled five-mode Gram
row sums on every frozen non-bias fiber.  It proves the needed measurability,
independence, and `[-1,1]` boundedness interface, retaining the exact
centered product-fiber mean in both tails.

This is still a conditional/fiberwise result.  It has no evaluated population
mean, no uniform quantitative margin over the non-bias environment, and no
conditional-kernel integration back to initialization.  It also does not yet
make the 25-entry union or perturbation transfer, nor address first-kick
shell/chord, stopped transport, or the constant-target branch.  The
unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveHoeffding
```

After this milestone, the committed source inventory is **89,587** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,056 Lean lines**
total).

## Finite-five entrywise perturbation milestone

`FiniteFiveGramEntrywisePerturbation.lean` gives the economical deterministic
closure from an entrywise error bound to a quadratic five-mode margin: an
`ε` error costs at most `5ε`.  With positive semidefiniteness of the perturbed
matrix, it also transfers that bound directly to every Hermitian eigenvalue.
This uses the operator/quadratic route rather than an expanded determinant.

The module requires a supplied population quadratic margin and supplied
entrywise error bounds.  It proves neither of them, performs no 25-entry
union, and does not yield an initialization event.  The population analysis,
conditional integration, first-kick shell/chord, stopped transport, and
constant-target branch remain open; the unconditional main theorem is
unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.FiniteFiveGramEntrywisePerturbation
```

After this milestone, the committed source inventory is **89,714** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,183 Lean lines**
total).

## Fixed-bias-fiber literal Gram-tail milestone

`InitializationOuterBiasFiberFiveGramTail.lean` rewrites both fixed-fiber
Hoeffding inequalities directly for width times the literal five-mode Gram
entry.  The conversion uses the compiled normalized row-sum identity and
finite sum-subtraction distributivity; it introduces neither a determinant
expansion nor an approximation loss.

The center is still the unevaluated product-phase integral, so this is not an
unconditional initialization tail or a uniform population margin.  Kernel
integration, a quantitative uniform population margin, the 25-entry union,
and the downstream first-kick shell/chord, stopped transport, and
constant-target branches remain open.  The unconditional main theorem remains
unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveGramTail
```

After this milestone, the committed source inventory is **89,780** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,249 Lean lines**
total).

## Parametric outer-bias-fiber conditional-law milestone

`InitializationOuterBiasFiberParametricConditionalLaw.lean` turns the
complete outer-bias product law into an explicit conditional kernel for any
jointly measurable functional of a frozen non-bias environment and the full
phase vector.  It also identifies each kernel evaluation as the pushforward of
the literal product-phase measure.  This is the economical bridge needed to
integrate a measurable fiberwise tail without reproving conditional
probability theory for each statistic.

It does not provide the required joint measurability of the centered five-mode
deviation, an unconditional tail, a uniform population margin, or a 25-entry
union.  The first-kick shell/chord, stopped transport, and constant-target
branches remain open; the unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberParametricConditionalLaw
```

After this milestone, the committed source inventory is **89,862** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,331 Lean lines**
total).

## Centered bias-fiber five-mode measurability milestone

`InitializationOuterBiasFiberFiveCenteredMeasurability.lean` names the
product-phase row sum, its fiber mean, and its centered deviation.  It proves
joint measurability in the environment and phase vector, measurability of the
fiber mean, and restates both compiled fixed-fiber Hoeffding tails for this
named statistic.  These are precisely the measurable inputs to the already
compiled parametric conditional-law kernel.

The mean remains unevaluated and no environment event with a uniform margin is
proved.  Consequently there is still no unconditional Gram tail, 25-entry
union, spectral margin, first-kick shell/chord conclusion, stopped transport,
or constant-target result.  The unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveCenteredMeasurability
```

After this milestone, the committed source inventory is **90,029** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,498 Lean lines**
total).

## Finite five-by-five entrywise-union milestone

`FiniteFiveGramEntrywiseUnion.lean` gives the exact finite union ledger for
all `25` entries of a real five-by-five Gram matrix.  It proves measurability
of the union, bounds its real measure by the sum of entry measures and then by
`25 * c` under a common entry bound, and packages the complementary event as
the literal entrywise `|G-A| ≤ ε` condition.

This is generic finite bookkeeping: it supplies no MMNN entry tail, no
population margin, and no initialization event on its own.  Combining it with
the fiber kernel still requires a quantitative uniform population-margin
lemma.  The first-kick shell/chord, stopped transport, and constant-target
branches remain open; the unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.FiniteFiveGramEntrywiseUnion
```

After this milestone, the committed source inventory is **90,127** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,596 Lean lines**
total).

## Centered literal five-mode Gram identity milestone

`InitializationOuterBiasFiberFiveGramCenteredIdentity.lean` identifies the
named centered fiber statistic exactly with width times the literal five-mode
Gram entry minus the coordinatewise product-phase means.  This eliminates the
last notational gap between the measurable centered statistic, the fixed-fiber
Hoeffding tail, and the actual Gram entry.

It is an equality only: the phase means remain unevaluated, so it supplies no
uniform population margin, unconditional tail, or spectral conclusion.  The
first-kick shell/chord, stopped transport, and constant-target branches remain
open; the unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveGramCenteredIdentity
```

After this milestone, the committed source inventory is **90,163** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,632 Lean lines**
total).

## Centered five-mode conditional-law milestone

`InitializationOuterBiasFiberFiveCenteredConditionalLaw.lean` specializes the
parametric outer-bias kernel to one actual centered five-mode Gram entry.  It
proves the initialized statistic's `HasCondDistrib` statement and identifies
the frozen-environment kernel as the product-phase pushforward of the centered
fiber statistic.

This supplies the exact conditional-law object needed by kernel integration,
but does not itself integrate a tail or establish a uniform population margin.
There is therefore still no unconditional Gram/spectral event.  The first-kick
shell/chord, stopped transport, and constant-target branches remain open; the
unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveCenteredConditionalLaw
```

After this milestone, the committed source inventory is **90,223** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,692 Lean lines**
total).

## Finite five-by-five two-sided-union milestone

`FiniteFiveGramTwoSidedUnion.lean` converts separate upper and lower entrywise
tails into the literal absolute-deviation event, then applies the existing
finite union ledger.  A common one-sided charge `c` gives the exact
five-by-five charge `50 * c`; unequal charges give `25 * (cUpper + cLower)`.

This is still generic finite-event arithmetic.  It does not establish either
one-sided MMNN tail, integrate a conditional kernel, or prove a population
margin.  The first-kick shell/chord, stopped transport, and constant-target
branches remain open; the unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.FiniteFiveGramTwoSidedUnion
```

After this milestone, the committed source inventory is **90,330** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,799 Lean lines**
total).

## Initialized centered five-mode measurability milestone

`InitializationOuterBiasFiberFiveInitializedMeasurability.lean` records that
the actual initialized centered five-mode statistic is almost-everywhere
measurable under the initialization law.  The proof reuses the exact
conditional distribution rather than re-elaborating the large raw coordinate
map.

This is an event-interface fact, not an integrated tail: a uniform fiber-tail
bound on a measurable environment event and the quantitative population margin
remain the next analytic work.  No unconditional Gram/spectral event,
first-kick shell/chord conclusion, stopped transport, or constant-target
result is claimed; the unconditional main theorem remains unproved.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveInitializedMeasurability
```

After this milestone, the committed source inventory is **90,361** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,830 Lean lines**
total).

## Fiberwise five-mode concentration and margin-event milestone

`InitializationOuterBiasFiberFiveGramEntrywiseTail.lean` packages the actual
centered five-mode Gram entries into one `5 × 5` matrix on each frozen
non-bias fiber.  Its literal simultaneous absolute-deviation bad event has
the verified charge
`50 * exp (-epsilon^2 / (2 * sum_k boundedIntervalSubgaussianVariance (-1) 1))`.
The center is still the exact product-phase fiber mean, and the result is only
a real-measure estimate on that one fiber.

`FiniteFiveGramMarginEvent.lean` supplies the complementary deterministic
closure: a supplied population quadratic lower margin, together with an
entrywise `epsilon` estimate, gives the `gamma - 5 * epsilon` quadratic
margin.  The corresponding quadratic-margin failure event is a subset of the
entrywise bad event, and the same good event bounds every eigenvalue when the
empirical matrix is PSD.

Neither module evaluates the product-phase population matrix, integrates the
fiber tail over initialization, or proves a positive population margin.  An
attempted direct unconditional integration wrapper was not retained: the
current parametric kernel does not expose the needed finite/s-finite instance,
and its raw map pullback exceeded the local heartbeat budget.  Thus the
unconditional Gram/spectral event, first-kick shell/chord conclusion, stopped
transport, constant-target branch, and main theorem all remain unproved.

The two changed Lean modules passed targeted Lean `4.34.0-rc2` builds and
axiom audits with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveGramEntrywiseTail
lake build MMNNTrain.FiniteFiveGramMarginEvent
```

After this milestone, the committed source inventory is **90,495** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**90,964 Lean lines**
total).

## Literal fiber-Gram margin closure milestone

`InitializationOuterBiasFiberFiveGramFiberMargin.lean` now defines the actual
width-rescaled five-mode row-Gram matrix and its product-phase fiber-mean
matrix.  It identifies their difference with the already concentrated centered
matrix, so the existing `50`-fold fixed-fiber Hoeffding charge is stated for
the literal Gram-minus-mean bad event.  Given a fiber-mean quadratic lower
margin as a hypothesis, it proves the `gamma - 5 * epsilon` actual quadratic
margin and gives the same `50`-fold charge for failure of that transferred
margin.

`InitializationOuterBiasFiberParametricKernelMarkov.lean` also exposes the
Markov property of the explicit parametric outer-bias kernel.  This supplies
the finite and s-finite kernel instances required by the general integration
interface, rather than leaving that absence as a typeclass gap.

The direct initialized centered-entry integration was tested but deliberately
not retained: converting the concrete kernel event back to its fiber measure
still reached Lean's 200,000-heartbeat `isDefEq`/`whnf` limit and exposed an
eager measurable-space synthesis issue.  No heartbeat limit was increased.
The global tail, a quantitative uniform fiber-mean population margin, and all
first-kick/stopped-dynamics/main-theorem conclusions therefore remain unproved.

The two changed Lean modules passed targeted Lean `4.34.0-rc2` builds and
axiom audits with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveGramFiberMargin
lake build MMNNTrain.InitializationOuterBiasFiberParametricKernelMarkov
```

After this milestone, the committed source inventory is **90,684** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**91,153 Lean lines**
total).

## Initialized centered five-mode tail-integration milestone

`ConditionalKernelTailIntegrationUniform.lean` gives the short global form of
the existing conditional-kernel integration theorem.  It transports a bound
holding on every kernel fiber directly to the unconditional target event.

`InitializationOuterBiasFiberFiveCenteredKernelTail.lean` applies the
rewrite-first ENNReal conversion to the explicit outer-bias kernel: both
one-sided centered-entry events have the same fixed-fiber Hoeffding charge.
`InitializationOuterBiasFiberFiveInitializedTailENNReal.lean` then combines
that kernel result with the conditional distribution and its Markov interface.
It proves unconditional initialization-law upper and lower tails for every
one centered five-mode Gram entry, with no heartbeat increase and no raw
`Measure.real` pullback in the final theorem.

The center remains the random non-bias-environment-dependent product-fiber
mean.  Thus this is not yet a 25-entry unconditional matrix event, a
deterministic population-centered Gram tail, or a quantitative population
margin.  Those items, followed by first-kick shell/chord and stopped dynamics,
remain unproved; so does the main theorem.

The three changed Lean modules passed targeted Lean `4.34.0-rc2` builds and
axiom audits with only standard axioms:

```sh
lake build MMNNTrain.ConditionalKernelTailIntegrationUniform
lake build MMNNTrain.InitializationOuterBiasFiberFiveCenteredKernelTail
lake build MMNNTrain.InitializationOuterBiasFiberFiveInitializedTailENNReal
```

After this milestone, the committed source inventory is **90,863** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**91,332 Lean lines**
total).

## Initialized simultaneous centered-entry tail milestone

`FiniteFiveGramEntrywiseUnionENNReal.lean` supplies the native-`ENNReal`
version of the reusable finite-union ledger: the literal `5 × 5` union costs
the sum of its `25` entry charges, hence `25 * c` under a uniform bound.  It
also specializes this statement to the generic Gram-entry deviation event.

`InitializationOuterBiasFiberFiveInitializedEntrywiseTail.lean` applies that
ledger to the actual initialized centered five-mode entries.  Its frozen
literal bad event is the union over all `Fin 5 × Fin 5` entries of deviations
from the exact environment-dependent product-phase fiber means.  It proves
the unconditional initialization-law charge
`50 * exp (-epsilon^2 / (2 * sum_k boundedIntervalSubgaussianVariance (-1) 1))`.
The frozen event wrapper prevents the large MMNN expression from being
unfolded during polymorphic unification; the proof explicitly unfolds it once
and then uses Mathlib's finite union bound.

This is not a concentration bound around a deterministic population matrix,
and it does not prove a positive quadratic or spectral margin.  In particular,
the needed sufficiently likely environment event giving a uniform lower bound
for the fiber-mean matrix is still analytic work.  The first-kick shell/chord,
stopped transport, constant-target branch, and unconditional main theorem
remain unproved.

The two changed Lean modules passed targeted Lean `4.34.0-rc2` builds and
axiom audits with only standard axioms:

```sh
lake build MMNNTrain.FiniteFiveGramEntrywiseUnionENNReal
lake build MMNNTrain.InitializationOuterBiasFiberFiveInitializedEntrywiseTail
```

After this milestone, the committed source inventory is **91,046** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**91,515 Lean lines**
total).

## Initialized dynamic fiber-mean margin ledger milestone

`FiniteFiveGramDynamicCenterMarginEvent.lean` isolates the economical
deterministic transfer that permits the center matrix to depend on the sample.
On any supplied event carrying a quadratic lower bound for that center, a
failure of the transferred `gamma - 5 * epsilon` margin is contained in the
same finite entrywise-deviation event.

`InitializationOuterBiasFiberFiveInitializedEntrywiseEventBridge.lean` and
`InitializationOuterBiasFiberFiveInitializedEntrywiseMeasurability.lean`
respectively identify the frozen initialized 25-entry union with the generic
centered matrix event and prove its null measurability under the initialization
law.  The latter correctly uses the existing a.e.-measurable entry API rather
than claiming ambient set measurability.

`InitializationOuterBiasFiberFiveInitializedGramMargin.lean` then identifies
the actual initialized width-rescaled Gram matrix minus its random exact
fiber-mean matrix with that frozen centered event.  Hence the already proved
unconditional `50 * exp (-epsilon^2 / (2 * sum_k variance_k))` charge applies
directly to the actual dynamic-center deviation event.  More importantly, for
every explicitly supplied environment event `E` on which the fiber mean has
the stated quadratic lower margin, Lean now proves the exact global ledger

```text
P(margin failure) <= 50 * exp (-epsilon^2 / (2 * sum_k variance_k)) + P(Eᶜ).
```

This is a conditional interface, not a population-margin theorem: no concrete
event `E`, lower bound for the fiber mean on it, measurability of that future
environment event, or upper bound for `P(Eᶜ)` has been proved here.  Thus no
spectral, first-kick, stopped-dynamics, constant-target, or main-theorem claim
is added.

The four changed Lean modules passed targeted Lean `4.34.0-rc2` builds and
axiom audits with only standard axioms:

```sh
lake build MMNNTrain.FiniteFiveGramDynamicCenterMarginEvent
lake build MMNNTrain.InitializationOuterBiasFiberFiveInitializedEntrywiseEventBridge
lake build MMNNTrain.InitializationOuterBiasFiberFiveInitializedEntrywiseMeasurability
lake build MMNNTrain.InitializationOuterBiasFiberFiveInitializedGramMargin
```

After this milestone, the committed source inventory is **91,380** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**91,849 Lean lines**
total).

## Canonical fiber-margin and residual-local coefficient milestone

`InitializationOuterBiasFiberFiveInitializedFiberMeanMarginEvent.lean` turns
the formerly arbitrary environment event in the initialized dynamic-center
ledger into the literal event that the exact random fiber-mean matrix has
quadratic lower margin `gamma`.  The matrix-valued center and this event are
measurable: the lower-form condition is closed in the finite `5 × 5` matrix
entries.  The ledger is consequently stated with exactly the canonical
complement charge, not an opaque event parameter.

`InitializationOuterBiasFiberFiveFiberMeanPSD.lean` also proves that the
fiber-mean matrix is positive semidefinite.  It is an integral of the
width-rescaled positive-semidefinite row Grams; this supplies no strictly
positive margin, but records the precise deterministic baseline.

On the separate direct-Taylor route,
`InitializationFullEntryResidualLocalCoefficient.lean` proves that positivity
of the already-required residual-local PL constant forces the determinant
coefficient defining `qTail` to be nonnegative.
`InitializationFullEntryCanonicalResidualLocalLogDegreeCoefficient.lean`
therefore exports the canonical log-degree hitting theorem without its former
redundant `hcoefficient` premise; every other hypothesis is unchanged.

The remaining analytic gaps are still substantive: bound the complement of
the canonical positive fiber-margin event, establish a fixed lower tail for
the high target-Gram determinant, and prove the later stopped-trajectory
Taylor/PL conditions.  This milestone does not assert any of these estimates
or the unconditional main theorem.

The four changed Lean modules passed targeted Lean `4.34.0-rc2` builds and
axiom audits with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterBiasFiberFiveInitializedFiberMeanMarginEvent
lake build MMNNTrain.InitializationOuterBiasFiberFiveFiberMeanPSD
lake build MMNNTrain.InitializationFullEntryResidualLocalCoefficient
lake build MMNNTrain.InitializationFullEntryCanonicalResidualLocalLogDegreeCoefficient
```

After this milestone, the committed source inventory is **91,806** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**92,275 Lean lines**
total).

## Nonvacuous self-determinant stopped-path bridge milestone

`InitializationFullEntryCanonicalSelfDetDistinctInitialHighShellHitting.lean`
corrects the remaining self-determinant high-shell interface.  The older
same-error handoff used its moving relative error also at initialization; its
transport inequality is vacuous at positive stopped-ball movement.  The new
theorem instead asks the source shell for the strictly smaller initial defect
`relativeError / 2`.

It derives the stopped-ball transport from the two concrete scalar checks

```text
B + n * A + coefficientSum <= 3 * residualFloor / 2,
12 * movementCap <= relativeError * residualFloor.
```

It also reuses positive residual-local PL to derive the formerly explicit
determinant-coefficient sign.  Therefore the proof is a nonvacuous
deterministic handoff from the projected-high shell to `HitsBy`, without a
new trajectory assumption or duplicate scalar algebra.

The quantitative content is unchanged and remains open: the projected-high
shell probability, a positive target-Gram determinant (or another covariance)
tail, the two displayed scalar calibrations, and a uniform probability ledger.
In particular, the self-determinant coefficient remains sample-dependent and
does not prove the unconditional main theorem or the separate constant-target
branch.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationFullEntryCanonicalSelfDetDistinctInitialHighShellHitting
```

After this milestone, the committed source inventory is **91,927** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**92,396 Lean lines**
total).

## Fiber-mean determinant reduction milestone

`FiniteFiveGramEigenvalueLowerBound.lean` now supplies the reusable real
`5 x 5` determinant/trace-to-quadratic-form theorem.  It diagonalizes a
positive-semidefinite matrix and proves

```text
(d / T^4) * ||x||^2 <= x^T G x
```

from `d <= det G`, `trace G <= T`, and `0 < T`.
`InitializationOuterBiasFiberFiveFiberMeanPSD.lean` proves the new explicit
trace cap `trace M_e <= 5 * n` for the exact width-rescaled fiber mean.

`InitializationOuterBiasFiberFiveFiberMeanDeterminantMargin.lean` therefore
defines a measurable determinant event `E_delta` and proves the concrete
reduction

```text
E_delta => M_e >= [delta / (5 * n)^4] I,
P(actual Gram margin failure) <= 50 * exp(-epsilon^2 / (2 * sum variance_k))
  + P(E_delta^c).
```

This is a deterministic/probability-ledger reduction only.  It does not prove
that `E_delta` has high probability: an arbitrary frozen fiber can be
rank-deficient, so its determinant tail is a genuine remaining random
outer-weight problem.  The economical analytic mainline is consequently to
condition on the shared non-outer-row environment and center directly at the
complete-row population Gram, rather than attempting a uniform tail for every
frozen outer-weight fiber.  The unconditional main theorem remains unproved.

The changed Lean modules passed targeted Lean `4.34.0-rc2` builds and axiom
audits with only standard axioms:

```sh
lake build MMNNTrain.FiniteFiveGramEigenvalueLowerBound
lake build MMNNTrain.InitializationOuterBiasFiberFiveFiberMeanPSD
lake build MMNNTrain.InitializationOuterBiasFiberFiveFiberMeanDeterminantMargin
```

After this milestone, the committed source inventory is **92,151** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**92,620 Lean lines**
total).

## Common-environment complete-row product-law milestone

`InitializationOuterFeatureMatrixConditionalLaw.lean` now removes the
structural conditioning defect of the outer-bias-only fiber.  It groups every
outer phase and every outer-weight coordinate into one complete row
`(B_k, W_k)`, proves that the whole row array is independent of the common
complementary initialization environment, and gives its constant conditional
law there.

More specifically, the module proves that the raw complete rows are an
`iIndepFun` family and that their array law is the finite product of the
individual row-pair laws.  The proof reuses the existing full bias-vector and
outer-weight-matrix product laws, then applies Mathlib's measurable
equivalence between a row-pair array and a pair of arrays.  The conditional
kernel is consequently rewritten in exactly this row-product form.

This is the probability interface needed for the economical analytic route:
given the common environment, each empirical five-mode Gram summand may now
depend on its entire random pair `(B_k, W_k)`, while the `n` summands remain
independent.  No complete-row Gram statistic, boundedness theorem, Hoeffding
tail, deterministic-given-environment population matrix, or positive
population margin has been proved in this module.  In particular, it does not
bound the determinant tail of the earlier frozen outer-weight fiber, establish
the first-kick/stopped-path branches, or prove the unconditional main theorem.

The changed Lean module passed its targeted Lean `4.34.0-rc2` build and an
axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixConditionalLaw
```

After this milestone, the committed source inventory is **92,436** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**92,905 Lean lines**
total).

## Complete-row five-mode statistic milestone

`InitializationOuterFeatureMatrixReassembly.lean` now gives the literal
inverse of the common-environment/complete-row split: it reassembles the raw
initialization coordinates from the common environment and an array of pairs
`(B_k, W_k)`, is jointly measurable, and proves that row `k`'s initialized
outer feature is unchanged when all other rows change.

`InitializationOuterFeatureMatrixFiberFiveCoefficient.lean` uses that
locality economically.  It defines the actual five-mode coefficient of one
complete row by replacing every row with that pair, proves equality with the
literal coefficient in an arbitrary reassembled or raw initialized sample,
and proves measurability without repeating integral-measurability arguments.
It then defines the width-rescaled five-mode Gram summand, proves its exact
`[-1, 1]` Hoeffding bound using the existing source normalization lemma, and
proves its `iIndepFun` law under the exact finite product of complete-row
marginals.

This is the concentration-ready interface for all 25 Gram entries.  It does
not yet construct their product-kernel means, apply Hoeffding conditionally,
assemble the finite union, or prove the required strictly positive
complete-row population margin.  The first-kick shell/chord, stopped-path,
and constant-target branches also remain open; the unconditional main theorem
is unproved.

The changed Lean modules passed targeted Lean `4.34.0-rc2` builds and axiom
audits with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixReassembly
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveCoefficient
```

After this milestone, the committed source inventory is **92,755** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**93,224 Lean lines**
total).

## Complete-row centered concentration and union milestone

`InitializationOuterFeatureMatrixFiberFiveCentered.lean` now defines the
exact product law of all complete outer rows `(B_k, W_k)`, the corresponding
common-environment fiber mean, and its centered five-mode statistic.  The
literal centered statistic is proved equal to the sum of its product-law
centered row contributions.  Each contribution remains in `[-1, 1]`, so the
existing generic two-sided Hoeffding theorem supplies both fixed-fiber tails.

`InitializationOuterFeatureMatrixFiberFiveConditionalLaw.lean` gives the
conditional distribution of the actual initialized statistic given the common
environment, and proves its mapped row-product kernel Markov.  The kernel tail
and integration modules convert the two fixed-fiber estimates into actual
initialized one-entry ENNReal tails.  Finally,
`InitializationOuterFeatureMatrixFiberFiveInitializedEntrywiseTail.lean`
forms the literal union of all twenty-five absolute centered-entry events and
proves the `50`-charge Hoeffding bound.

The center is deliberately the exact complete-row population matrix depending
on the common environment.  No lower margin for that matrix, complement tail
for a good environment event, uncentered spectral bound, stopped-path result,
or unconditional main theorem is claimed.  The remaining analytic tail is
precisely the TeX `K_*`/finite-convergence population-strictness argument.

The changed Lean modules passed targeted Lean `4.34.0-rc2` builds and axiom
audits with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveCoefficient
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveCentered
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveConditionalLaw
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveCenteredKernelTail
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveInitializedTailENNReal
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveInitializedEntrywiseTail
```

After this milestone, the committed source inventory is **93,416** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**93,885 Lean lines**
total).

## Complete-row population determinant reduction milestone

`InitializationOuterFeatureMatrixFiberFiveInitializedGramMargin.lean` first
identifies the literal width-rescaled initialized five-mode Gram with the
existing row-Gram, proves it positive semidefinite, and instantiates the
generic dynamic-center ledger around the exact complete-row population mean.
`InitializationOuterFeatureMatrixFiberFiveMeanMarginEvent.lean` registers its
quadratic-margin event and the measurability needed to use it probabilistically.

`InitializationOuterFeatureMatrixFiberFiveMeanPSD.lean` proves that the
complete-row product population mean is positive semidefinite, by integrating
the pointwise positive-semidefinite normalized row Grams, and that its trace
is at most `5 * n`.  Finally,
`InitializationOuterFeatureMatrixFiberFiveMeanDeterminantMargin.lean` reuses
the generic five-dimensional determinant/trace theorem.  Its measurable event
`delta <= det(M)` gives the margin `delta / (5 * n)^4`, yielding the literal
ledger

```text
P(actual Gram misses that margin)
  <= 50 * exp(-epsilon^2 / (2 * sum_k variance_k)) + P(delta > det(M)).
```

The four changed modules passed targeted Lean `4.34.0-rc2` builds and axiom
audits with only standard axioms.  No positive determinant, determinant
lower-tail estimate, stopped-path conclusion, or unconditional main theorem
is asserted.  The sole new analytic obligation is to make this displayed
complete-row population determinant event sufficiently likely, which is the
finite `K_*`/population-strictness step in the TeX proof.

After this milestone, the committed source inventory is **94,082** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**94,551 Lean lines**
total).

## Complete-row reference-convergence reduction milestone

`FiniteFiveMatrixDeterminantStability.lean` now supplies the economical
topological splice for a real `5 x 5` reference matrix `A` with `0 < det A`:
there are 25 strictly positive entrywise tolerances `rho i j` such that an
entrywise `rho`-close matrix has determinant at least `det A / 2`.  This uses
continuity of the existing determinant, not a new matrix norm or a bespoke
five-by-five determinant expansion.

`InitializationOuterFeatureMatrixFiberFiveMeanReferenceMargin.lean` defines
and proves measurable the corresponding complete-row product-mean event.  It
then composes determinant stability with the existing centered 25-entry
Hoeffding ledger.  For any supplied positive-determinant reference `A`, the
literal initialized Gram failure event obeys

```text
P(actual Gram misses det(A) / (2 * (5 * n)^4))
  <= 50 * exp(-epsilon^2 / (2 * sum_k variance_k))
     + P(the complete-row mean is not entrywise rho-close to A).
```

The changed modules passed targeted Lean `4.34.0-rc2` builds and axiom audits
with only standard axioms.  This does not construct `A`, prove `det A > 0`, or
bound the new reference-event complement.  Those are exactly the manuscript's
remaining finite-covariance convergence and strict `K_*` population-margin
steps; the unconditional main theorem remains unproved.

After this milestone, the committed source inventory is **94,243** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**94,712 Lean lines**
total).

## Canonical complete-row population-reference milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReference.lean` now names
the deterministic reference matrix as the unconditional expectation of the
common-environment-dependent complete-row population mean.  Its entrywise
identity with the unconditional expectation of the actual width-rescaled
five-mode Gram is proved by the already compiled independence/product law and
Mathlib's `integral_map` and Fubini theorem.  The proof uses the existing
`[-1, 1]` row-summand bound to establish exactly the integrability that Fubini
requires; it does not duplicate a concentration argument.

The changed module passed its targeted Lean `4.34.0-rc2` build and axiom audit
with only standard axioms.  This identifies the reference canonically but does
not prove its positive determinant, identify its TeX limiting kernel, or bound
the probability that the environment-dependent mean is entrywise close to it.
Those finite-covariance convergence and strict-population-margin results remain
the exact analytic gap before the existing determinant-transfer ledger can
yield an unconditional initialized margin.

After this milestone, the committed source inventory is **94,373** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**94,842 Lean lines**
total).

## Complete-row population-reference Hermitian milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferenceHermitian.lean`
proves that the canonical unconditional five-by-five reference is Hermitian.
This follows directly by integrating the Hermitian identity already proved for
each common-environment population mean; it introduces no separate covariance
calculation.  The module passed its targeted Lean `4.34.0-rc2` build and axiom
audit with only standard axioms.

Hermitian structure is necessary for the later finite spectral route, but it
does not imply a positive determinant or supply an eigenvalue margin.  The
remaining analytic work is unchanged: identify the TeX `K_*` limit and prove
the finite common-environment convergence tail that gives it a strict margin.

After this milestone, the committed source inventory is **94,405** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**94,874 Lean lines**
total).

## Complete-row population-reference PSD milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD.lean` proves
that the canonical unconditional five-by-five population reference is positive
semidefinite.  The economical proof exports the existing integrability fact
for a bounded complete-row summand, uses Mathlib Fubini to move the finite
quadratic form through the unconditional expectation, and then integrates the
already compiled pointwise PSD inequality for every common-environment fiber.
No new covariance estimate or matrix expansion is introduced.

The changed population-reference modules passed their targeted Lean
`4.34.0-rc2` build and axiom audit with only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD
```

Positive semidefiniteness alone supplies neither a positive determinant nor a
strict eigenvalue margin.  The remaining analytic gap is unchanged: identify
the TeX `K_*` reference with a strictly positive finite margin and prove the
finite common-environment covariance-convergence tail needed to transfer that
margin through the existing 25-entry ledger.  The unconditional main theorem
is not claimed here.

After this milestone, the committed source inventory is **94,545** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,014 Lean lines**
total).

## Complete-row population-reference trace milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD.lean` now
also proves the deterministic cap

```text
trace(reference) <= 5 * n.
```

The proof moves the finite diagonal sum through the unconditional integral and
applies the already compiled `5 * n` bound for every common-environment fiber.
The entry-integrability lemma used by that Fubini step is now a documented
public API, so downstream finite spectral arguments can reuse it without
reconstructing the complete-row product law.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD
```

This upper trace bound combines with PSD only after a genuine positive
determinant or lower-eigenvalue certificate is supplied.  It does not prove
such a certificate, the TeX `K_*` identification, the finite covariance tail,
or the unconditional main theorem.

After this milestone, the committed source inventory is **94,576** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,045 Lean lines**
total).

## Canonical population-reference margin splice milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferenceMargin.lean`
connects the named unconditional reference to the existing initialized
five-mode ledger.  A supplied determinant lower bound for that exact reference
now gives the explicit quadratic lower bound

```text
(delta / (5 * n)^4) * ||x||^2 <= x^T reference x,
```

using its compiled PSD and trace structure.  More importantly, a positive
determinant of this specific reference—not an arbitrary replacement matrix—now
reduces empirical margin failure to the existing 25-entry Hoeffding charge and
the complement of the event that the common-environment fiber mean is
entrywise close to this reference.

The changed Lean `4.34.0-rc2` target and axiom audit passed with only standard
axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferenceMargin
```

This removes the final abstract reference choice from the finite reduction. It
does not prove its required positive determinant or the finite
common-environment convergence tail, so it does not supply an unconditional
margin or the main theorem.

After this milestone, the committed source inventory is **94,639** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,108 Lean lines**
total).

## Canonical population-reference strictness interface milestone

The canonical reference margin module now proves that, because the reference
is PSD, its three natural strictness formulations agree at the required
interface: positive definiteness is equivalent to nonzero determinant, and a
nonzero determinant is automatically positive.  The initialized empirical
five-mode margin ledger consequently accepts reference nonsingularity
directly.

This is the formulation supplied by the manuscript's intended injectivity
argument: establish that no nonzero five-mode combination lies in the kernel.
Lean then supplies the determinant sign and the previously compiled
determinant-continuity/25-entry transfer without a separate positivity proof.

The changed Lean `4.34.0-rc2` target and axiom audit passed with only standard
axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferenceMargin
```

The actual injectivity/nonsingularity proof and the finite
common-environment convergence tail remain unproved; this does not establish
the unconditional margin or main theorem.

After this milestone, the committed source inventory is **94,681** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,150 Lean lines**
total).

## Complete-row population entry-bound milestone

`InitializationOuterFeatureMatrixFiberFiveMeanBound.lean` now proves the
uniform entrywise bounds

```text
|fiberMean[i,j]| <= n,       |canonicalReference[i,j]| <= n.
```

The proof is deliberately economical: it applies the existing `[-1, 1]` bound
to the finite normalized row sum, uses Mathlib's integral absolute-value
inequality, and then reuses the already exported integrability theorem for the
outer expectation.  It adds no covariance expansion or concentration result.

The new Lean `4.34.0-rc2` target passed its targeted build and axiom audit with
only standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveMeanBound
```

These are boundedness prerequisites for a future finite
common-environment covariance tail; they do not show that the fiber mean is
close to the reference, prove reference nonsingularity, or establish an
unconditional margin or the main theorem.

After this milestone, the committed source inventory is **94,785** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,254 Lean lines**
total).

## Canonical population-reference energy-support bridge milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD.lean` now
proves that the canonical five-by-five reference is positive definite when
every nonzero five-mode vector has positive-measure quadratic energy under the
common-environment fiber measure.  The companion theorem turns this exact
energy-support criterion into a strictly positive determinant.

The proof is deliberately finite and reuses existing work: entry
integrability, the finite Fubini identity for the reference quadratic form,
fiberwise positive semidefiniteness, Mathlib's
`integral_pos_iff_support_of_nonneg`, and `Matrix.PosDef.det_pos`.  No
covariance expansion or new concentration lemma is introduced.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD
```

This is an analytic interface, not an injectivity proof.  The positive-support
premise still requires the manuscript's phase/Gaussian argument, and the
separate finite common-environment covariance-convergence tail is still needed
to transfer the strict reference margin to the random fiber mean.  Therefore
it does not establish an unconditional initialized margin or the main theorem.

After this milestone, the committed source inventory is **94,836** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,305 Lean lines**
total).

## Hidden-row quadratic Chernoff milestone

`InitializationHiddenWeightRowsQuadraticChernoff.lean` now proves the exact
one-parameter lower-tail Chernoff bound for a deterministic weighted sum of
squares of all initialized hidden-weight row linear forms.  It reuses the
compiled independent-row Gaussian Laplace product and Mathlib's generic
`measure_le_le_exp_mul_mgf`; no new Gaussian integral or concentration theorem
is introduced.

`InitializationUniformFixedBlockHiddenChordQuadraticChernoff.lean` transports
that result through the literal conditional hidden-coordinate chord kernel at
each fixed uniform block.  Thus the actual chord-vector squared energy has the
same explicit product bound, with the sine-chord coefficient as its variance
profile.  The transport is only a measurable pushforward calculation.

The changed Lean `4.34.0-rc2` target and both axiom audits passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationUniformFixedBlockHiddenChordQuadraticChernoff
```

This gives a genuine lower-tail ingredient for the manuscript's
hidden-coordinate-square step.  It remains pointwise in the fixed block: it
does not prove a source mesh bound, the common-environment covariance tail,
the positive energy-support condition for the five-mode reference, an
initialized margin, or the main theorem.

After this milestone, the committed source inventory is **95,004** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,473 Lean lines**
total).

## Fixed-fiber outer-row covariance milestone

`InitializationOuterFeatureMatrixFiberRowPopulationCovariance.lean` now
proves the exact conditional covariance identity for one outer row.  For every
fixed common environment, integrating only that row's uniform outer phase and
Gaussian outer-weight vector gives one half of the Gaussian damping factor
whose exponent is the squared chord energy of the fiber hidden coordinates.

The proof reuses the existing phase-product integral and the parametric
Gaussian law of a weighted outer row; the environment stays a parameter
throughout.  This is therefore a conditional identity, not a restatement of
the already available unconditional raw covariance formula.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberRowPopulationCovariance
```

It does not yet assemble a source-test covariance formula, prove a random
common-environment tail, build a finite source mesh, establish positive
reference energy, or prove the main theorem.  Those remain the analytic
closure work.

After this milestone, the committed source inventory is **95,190** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,659 Lean lines**
total).

## Fiber hidden-chord conditional-law milestone

`InitializationOuterFeatureMatrixFiberHiddenChordConditionalLaw.lean` now
defines the hidden-coordinate chord as an observable of the common
outer-feature environment.  It proves that evaluating this observable on a
raw initialization sample recovers the literal hidden-coordinate chord, and
that the observable has the existing exact conditional Gaussian law given the
uniform fixed block.

The module also restates the fixed-fiber outer-row covariance through this
named chord.  Thus the covariance damping factor and the hidden-row quadratic
Chernoff kernel now refer to the same random quantity, without integrating
away the common environment.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberHiddenChordConditionalLaw
```

This is an exact distributional bridge, not a lower-tail estimate.  A finite
source mesh, uniform-block chord control, and the resulting 25-entry
common-environment covariance tail remain unproved.

After this milestone, the committed source inventory is **95,291** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**95,760 Lean lines**
total).

## Fixed-fiber source covariance milestone

`InitializationOuterFeatureMatrixFiberRowSourceCoefficient.lean` now exposes
the literal source integral behind one five-mode outer-row coefficient.  A
bounded Fubini argument, using only the existing fixed-fiber row covariance,
proves that the expectation of each width-normalized row Gram summand is the
double source integral of the named Gaussian hidden-chord kernel.  The width
normalization is cancelled exactly by the existing source-normalization lemma.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberRowSourceCoefficient
```

This is a fixed-fiber, one-row identity.  It does not control the random
common environment on a source mesh, sum the row expectations into a
five-by-five fiber-mean tail, establish strict positivity of the canonical
reference, or prove the main theorem.

After this milestone, the committed source inventory is **95,620** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**96,089 Lean lines**
total).

## Fixed-fiber mean source-kernel milestone

`InitializationOuterFeatureMatrixFiberFiveMeanSourceKernel.lean` now lifts
the one-row source covariance formula through the exact product law of all
outer rows.  Each entry of the fixed-fiber five-mode mean is exactly width
times the double source integral of the named Gaussian hidden-chord kernel.
The proof reuses Mathlib's `integral_comp_eval` for the product-measure
marginals and the previously verified one-row identity.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFiveMeanSourceKernel
```

This completes the finite five-mode reassembly, but not its analytic
closure.  It supplies no source-mesh/quadrature bound, no tail for the random
common environment, and no positive-energy-support certificate for the
canonical reference; those remain necessary for the main theorem.

After this milestone, the committed source inventory is **95,709** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**96,178 Lean lines**
total).

## Fixed-fiber Gaussian-kernel stability milestone

`InitializationOuterFeatureMatrixFiberGaussianChordKernel.lean` gives the
remaining common-environment integrand a single bounded name.  Its source
measurability and exact range `[0, 1/2]` are proved, and the five-mode fiber
mean is restated through that kernel.

More importantly, a uniform two-source kernel error `epsilon` now transfers
to each fiber-mean entry with the explicit deterministic bound
`n * 4 * epsilon`.  The proof uses the already fixed trigonometric-test bound
and two applications of the normalized source-integral estimate.  It is the
final deterministic handoff from a future mesh/modulus theorem to the
existing 25-entry reference-margin ledger.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordKernel
```

The theorem deliberately assumes integrability of the two source integrands
and a uniform kernel approximation; it constructs neither.  In particular it
does not prove a finite mesh bound, a random common-environment tail, strict
positivity of the canonical reference, or the main theorem.

After this milestone, the committed source inventory is **95,869** `MMNNTrain`
lines, **186** facade lines, and **283** audit lines (**96,338 Lean lines**
total).

## Deterministic Gaussian-chord population-reference milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReference.lean` defines
the deterministic source kernel obtained by averaging the exact
common-environment Gaussian chord kernel under the actual initialization law.
It proves source measurability, the sharp range `[0, 1/2]`, and integrability
against every five-mode source-test product.  A bounded joint Fubini argument
then identifies each entry of
`initializationOuterFeatureMatrixFiberFivePopulationReference` as width times
the two-source integral of that averaged kernel.  The fixed-fiber formula is
also restated over the source product measure, reusing Mathlib's Fubini
theorem rather than a new iterated-integral calculation.

The changed Lean `4.34.0-rc2` targets and their axiom audits passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordKernel
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReference
```

This is an exact deterministic identification, not the missing analytic
tail.  It supplies neither a finite source-mesh/quadrature theorem, a
high-probability common-environment approximation, identification with the
manuscript's limiting `K_*`, nor strict positivity of the reference.  Those
remain necessary before the compiled determinant-transfer ledger can yield
the unconditional main theorem.

After this milestone, the committed source inventory is **96,172**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**96,641
Lean lines** total).

## Gaussian-chord reference/raw covariance identification milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceRaw.lean` proves
that the deterministic Gaussian-chord reference kernel is exactly the raw
same-row initialized outer-feature covariance.  It packages the complete-row
and common-environment independence, the bounded joint Fubini interchange,
and the existing fixed-fiber Gaussian covariance formula into one equality.
The existing fixed-block quadratic covariance lower profile therefore applies
to the deterministic reference immediately, without a parallel proof.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceRaw
```

This is not a common-environment tail or a strict-positivity result.  It does
not prove a source mesh/quadrature estimate, a continuum modulus, the 25-entry
covariance convergence event, positive definiteness of the five-mode
reference, or the unconditional main theorem.

After this milestone, the committed source inventory is **96,296**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**96,765
Lean lines** total).

## Compactified Gaussian-chord mesh-modulus milestone

`InitializationOuterFeatureMatrixFiberGaussianChordMesh.lean` now proves the
deterministic continuum half of the common-environment comparison.  Under the
already natural simultaneous unit-frequency support and one energy cap `tau`
for every hidden-weight row, the exact fixed-environment Gaussian chord kernel
is Lipschitz on `[-1,1]^2` with bound
`outerWeightVariance * r * n * tau` times the endpoint `l1` distance.  The
proof reuses the existing hidden-coordinate chord estimate and finite
Cauchy--Schwarz; the scalar damping step is proved once by the mean-value
theorem.  The existing compactified finite grid therefore gives an explicit
`4 / N` endpoint-mesh error.

The changed Lean `4.34.0-rc2` target and its axiom audit passed with only
standard axioms:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordMesh.lean
```

This is a deterministic modulus, not the missing common-environment tail.  A
new two-sided conditional finite-grid concentration estimate is still needed
to compare the kernel with its deterministic Gaussian-chord reference at mesh
points; only then can the existing `n * 4 * epsilon` transfer and 25-entry
margin ledger apply.  Strict positivity of that reference and the
unconditional main theorem also remain open.

After this milestone, the committed source inventory is **96,609**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**97,078
Lean lines** total).

## Hidden-row quadratic upper-Chernoff milestone

The missing positive-Laplace companion is now compiled economically.  The
scalar centered-Gaussian quadratic transform and its integrability condition
are transported through one initialized hidden row and then through the
independent finite row product.  The new
`InitializationHiddenWeightRowsQuadraticUpperChernoff.lean` applies
Mathlib's upper Chernoff inequality to give the exact fixed-coefficient bound
for the initialized hidden-row squared energy, under the sharp condition
`c * variance < 1`.

Only the four changed Lean `4.34.0-rc2` modules were checked directly, and
their axiom audits found only standard axioms:

```sh
lake env lean MMNNTrain/GaussianQuadraticLaplace.lean
lake env lean MMNNTrain/InitializationHiddenWeightRowQuadraticLaplace.lean
lake env lean MMNNTrain/InitializationHiddenWeightRowsQuadraticLaplace.lean
lake env lean MMNNTrain/InitializationHiddenWeightRowsQuadraticUpperChernoff.lean
```

This is a deterministic-coefficient upper tail, not the missing
common-environment theorem.  The remaining analytic comparison still needs
to condition on the uniform block, control its random empirical
sine-square profile, prove two-sided finite-grid kernel concentration around
the deterministic reference, and combine that event with the compiled
continuum bridge.  Strict positivity of the reference and the unconditional
main theorem remain separate open inputs.

After this milestone, the committed source inventory is **96,905**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**97,374
Lean lines** total).

## Conditional Gaussian-chord two-sided-tail milestone

`InitializationOuterFeatureMatrixFiberGaussianChordConditionalLaw.lean` now
exposes the literal fixed-environment Gaussian chord as the pushforward of its
existing conditional hidden-chord law given the common uniform block.  Its
conditional mean is the exact finite Gaussian product profile.  The companion
`InitializationUniformFixedBlockHiddenChordQuadraticUpperChernoff.lean`
transports the newly formalized positive quadratic Chernoff bound through that
same conditional law.  Together with the pre-existing lower-tail module, this
provides both conditional tails for every fixed source pair and fixed uniform
block.

Only these two new Lean `4.34.0-rc2` modules were checked directly, and their
axiom audits found only standard axioms:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordConditionalLaw.lean
lake env lean MMNNTrain/InitializationUniformFixedBlockHiddenChordQuadraticUpperChernoff.lean
```

The uniform-block profile is still random.  Therefore these conditional
statements do not yet yield a finite-grid tail around the deterministic
reference: the remaining essential theorem is concentration of the empirical
inner sine-square profile, followed by a finite source-grid union and the
already compiled continuum transfer.  Strict positivity of the reference and
the unconditional main theorem remain open.

After this milestone, the committed source inventory is **97,053**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**97,522
Lean lines** total).

## Uniform-block sine-chord profile concentration milestone

`InitializationUniformFixedBlockHiddenChordProfileIndependence.lean` now
groups the two uniform coordinates of each hidden neuron into one block.  It
uses the existing independent-coordinate product law and Mathlib's
`MeasurableEquiv.curry` product-measure theorem, so the resulting family of
squared sine-chord summands is genuinely jointly independent, rather than
merely pairwise independent.  Each summand is measurable and lies in `[0, 4]`.

`InitializationUniformFixedBlockHiddenChordProfileHoeffding.lean` consequently
reuses the project's existing two-sided Hoeffding theorem.  For every fixed
source pair it proves an unconditional two-sided tail for the raw empirical
uniform-block sine-square profile about its literal finite population mean,
with the exact finite-sum bounded-interval variance proxy.  This is the first
compiled high-probability statement for the random uniform-block profile.

Only these two new Lean `4.34.0-rc2` modules were checked directly, and their
axiom audits found only standard axioms:

```sh
lake env lean MMNNTrain/InitializationUniformFixedBlockHiddenChordProfileIndependence.lean
lake env lean MMNNTrain/InitializationUniformFixedBlockHiddenChordProfileHoeffding.lean
```

This is not yet a tail for the Gaussian-chord kernel around its deterministic
reference.  The profile must still be passed through the nonlinear conditional
Gaussian product, and its resulting deterministic center must be compared with
the exact averaged reference.  Then a finite source-grid union can be combined
with the compiled actual-kernel continuum bridge.  Strict positivity of the
reference and the unconditional main theorem remain separate open inputs.

After this milestone, the committed source inventory is **97,350**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**97,819
Lean lines** total).

## Uniform-block Gaussian-chord profile bridge milestone

`InitializationUniformFixedBlockGaussianChordProfile.lean` packages the
nonlinear conditional Gaussian product as an antitone scalar function of the
empirical sine-square profile.  It transfers the compiled two-sided Hoeffding
event to an explicit interval for the literal conditional mean, without a
new derivative or Lipschitz estimate.

For any actual outer row, the module also reuses the compiled raw same-row
covariance reduction to prove that the deterministic Gaussian-chord reference
kernel is exactly the initialization expectation of this profile.  This is an
identity, not yet a concentration statement around that expectation.

Only this newly added Lean `4.34.0-rc2` module was checked directly, and its
axiom audit found only standard axioms:

```sh
lake env lean MMNNTrain/InitializationUniformFixedBlockGaussianChordProfile.lean
```

The remaining one-pair analytic task is to turn the profile interval into a
tail around its exact expectation (the reference), with a quantitative bias
or bounded-interval comparison.  A finite source-grid union, the compiled
continuum transfer, and strict positivity of the reference remain separate
required branches; the unconditional main theorem is still open.

After this milestone, the committed source inventory is **97,530**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**97,999
Lean lines** total).

## Gaussian-chord reference tail milestone

The same profile module now proves the missing fixed-pair centering result.
It first establishes the reusable fact that a measurable `[0, C]` random
variable which lies in `[a, b]` outside a bad event has expectation in
`[a - C delta, b + C delta]` when that event has probability at most `delta`.
For the Gaussian-chord profile, `C = 1 / 2`.

Consequently the literal conditional Gaussian-chord mean has a checked strict
tail around the deterministic averaged Gaussian-chord reference.  Its explicit
radius is the nonlinear profile interval width plus half the already compiled
two-sided Hoeffding charge.  This is a one-pair theorem for the conditional
mean; it does not yet form a source-grid union, control the actual
fixed-environment chord, establish reference positivity, or prove the main
theorem.

Only the edited Lean `4.34.0-rc2` module was checked directly, and its axiom
audit found only standard axioms:

```sh
lake env lean MMNNTrain/InitializationUniformFixedBlockGaussianChordProfile.lean
```

After this milestone, the committed source inventory is **97,760**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**98,229
Lean lines** total).

## Gaussian-chord profile finite-grid tail milestone

`InitializationUniformFixedBlockGaussianChordProfileGridTail.lean` takes the
literal ordered union of the already checked fixed-pair profile tails over a
finite source set.  It reuses the generic finite-source-grid union lemma, so
the event has exactly the double finite sum of the existing Hoeffding charges.
The algebraic corollary is `(sites.card)^2` times that common charge, and the
existing compactified source mesh specializes this to `(N + 1)^2` charges.

This is only a tail for the conditional Gaussian-chord profile around the
deterministic reference at a finite set of source pairs.  It does not control
the actual fixed-environment chord, transfer from the mesh to the continuum,
establish reference positivity, or prove the unconditional main theorem.

Only the new Lean `4.34.0-rc2` module was checked directly, and its axiom
audit found only standard axioms:

```sh
lake env lean MMNNTrain/InitializationUniformFixedBlockGaussianChordProfileGridTail.lean
```

After this milestone, the committed source inventory is **97,864**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**98,333
Lean lines** total).

## Conditional Gaussian-chord high-tail milestone

`InitializationUniformFixedBlockGaussianChordConditionalTail.lean` proves
the economical one-sided conditional fluctuation bound.  At positive rank,
the event that the Gaussian chord exceeds
`exp (-outerWeightVariance * threshold / 2) / 2` pulls back to a lower
hidden-chord-energy event.  The existing exact quadratic Chernoff theorem
therefore gives the displayed finite product upper bound.  Its corollary
identifies the product charge as twice the exponential factor times the
literal conditional Gaussian-chord profile.

This remains a pointwise conditional-kernel result.  It is neither a
two-sided tail nor a `HasCondDistrib` transport to the actual initialized
chord; it does not yet form an actual-chord finite-grid union, transfer to
the continuum, establish deterministic-reference positivity, or prove the
unconditional main theorem.

Only the new Lean `4.34.0-rc2` module was checked directly, and its axiom
audit found only standard axioms:

```sh
lake env lean MMNNTrain/InitializationUniformFixedBlockGaussianChordConditionalTail.lean
```

After this milestone, the committed source inventory is **98,007**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**98,476
Lean lines** total).

## Actual Gaussian-chord high-tail transport milestone

`InitializationOuterFeatureMatrixFiberGaussianChordHighTail.lean` transports
the conditional one-sided high tail through the existing exact
`HasCondDistrib` law.  First, a profile upper bound `q` charges only the raw
event on which the conditional profile exceeds `q`.  The reference-tail
specialization consequently proves, for one source pair, the actual
initialized Gaussian-chord high-tail bound
`HoeffdingFailure + 2 * exp (outerWeightVariance * threshold / 2) *
(reference + profileRadius)`.

This is an unconditional fixed-pair bound for the literal initialized chord,
but it remains one-sided.  It does not yet union the actual event over a
source mesh, use the continuum modulus, establish strict reference
positivity, prove the five-mode covariance margin, or prove the main theorem.

Only the new Lean `4.34.0-rc2` module was checked directly, and its axiom
audit found only standard axioms:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordHighTail.lean
```

After this milestone, the committed source inventory is **98,244**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**98,713
Lean lines** total).

## Actual Gaussian-chord source-grid high-tail milestone

`InitializationOuterFeatureMatrixFiberGaussianChordHighTailGrid.lean` unions
the literal initialized Gaussian-chord high-tail event over every ordered pair
in an arbitrary finite source set.  It retains a named pair-dependent charge:
the fixed-pair profile Hoeffding failure plus
`2 * exp (outerWeightVariance * threshold / 2) * (reference + profileRadius)`.
The existing finite-source-grid union theorem therefore yields the exact
double finite sum, without replacing distinct reference/profile terms by an
unproved uniform envelope.

This is an unconditional finite-grid, one-sided upper-tail statement.  It
does not prove a mesh-to-continuum transfer, the required simultaneous
compact-support/hidden-energy event, reference positivity, a covariance
margin, or the main theorem.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordHighTailGrid.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **98,304**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**98,773
Lean lines** total).

## Compactified actual Gaussian-chord high-tail milestone

`InitializationOuterFeatureMatrixFiberGaussianChordHighTailMesh.lean` combines
the literal compactified source-grid high tail with the compiled deterministic
Gaussian-chord modulus.  On the almost-sure unit-frequency support and outside
the all-hidden-row energy tail, every compactified source pair is bounded by
the grid high-tail level plus its explicit mesh excess.  Consequently the
unconditional continuum high-tail probability is bounded by the pair-dependent
grid charge plus `2 * r * n * exp (-3 * tau / 2)`; no artificial support
failure charge is introduced.

This is still an upper-tail control of the actual kernel.  It neither compares
the continuum source integral to a deterministic reference, proves a positive
covariance margin, establishes a two-sided concentration theorem, nor proves
the main theorem.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordHighTailMesh.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **98,476**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**98,945
Lean lines** total).

## Strict scalar Gaussian-chord reference-positivity milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferencePositivity.lean`
reuses the existing fixed-block quadratic covariance lower profile to prove
that every deterministic Gaussian-chord reference-kernel value is strictly
positive.  The proof is only the positivity of a finite product of reciprocal
square roots, followed by the previously checked covariance comparison; it
introduces no second covariance calculation or new analytic estimate.

This removes scalar vanishing as an obstruction, but does **not** prove that
the five-mode population-reference matrix is positive definite, give it a
quantitative determinant margin, compare a random fiber mean to that
reference, establish two-sided concentration, or prove the main theorem.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferencePositivity.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **98,510**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**98,979
Lean lines** total).

## Conditional Gaussian-chord low-tail milestone

`InitializationUniformFixedBlockGaussianChordConditionalLowTail.lean` adds
the complementary fixed-uniform-block lower tail.  A chord below the existing
energy level forces the hidden-chord energy above that level, so the proof
reuses the positive-Laplace upper Chernoff product.  Its exact admissibility
condition, `c * variance < 1`, remains an explicit hypothesis.

This is not an unconditional lower tail: the Chernoff charge still depends on
the common uniform block, and no measurable good-block event or uniform charge
has yet been supplied.  It therefore does not give centered two-sided kernel
concentration, a source-grid/continuum comparison, a five-mode determinant
margin, or the main theorem.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationUniformFixedBlockGaussianChordConditionalLowTail.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **98,604**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,073
Lean lines** total).

## Uniform and actual Gaussian-chord low-tail milestone

`InitializationUniformFixedBlockGaussianChordConditionalLowTailUniform.lean`
proves the deterministic sine-chord variance envelope `4 / 3`, specializes
the positive-Laplace Chernoff parameter to `1 / 2`, and obtains a common
fixed-block lower-tail charge
`exp (-threshold / 4) * product_{i < r} (sqrt (1 / 3))⁻¹`.
`InitializationOuterFeatureMatrixFiberGaussianChordLowTail.lean` then
transports that uniform charge through the exact conditional law, giving the
literal initialized Gaussian chord an unconditional fixed-source-pair lower
tail without an exceptional common-environment event.

The bound is deliberately coarse and uncentered.  It has not been unioned on
a source grid or transferred to the continuum, and it does not compare the
kernel to its deterministic reference, establish a five-mode margin, or prove
the main theorem.

Only the two new Lean targets were checked directly:

```sh
lake env lean MMNNTrain/InitializationUniformFixedBlockGaussianChordConditionalLowTailUniform.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordLowTail.lean
```

Their declaration audits found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **98,800**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,269
Lean lines** total).

## Gaussian-chord low-tail source-grid milestone

`InitializationOuterFeatureMatrixFiberGaussianChordLowTailGrid.lean` unions
the new literal lower-tail event over every ordered pair in an arbitrary finite
source set.  It uses the shared finite-grid interface and preserves the exact
double sum of the uniform fixed-pair charge
`exp (-threshold / 4) * product_{i < r} (sqrt (1 / 3))⁻¹`.

This only reaches mesh nodes.  The compactified continuum transfer, compatible
upper/lower threshold selection around the reference, five-mode covariance
comparison, and main theorem remain unproved.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordLowTailGrid.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **98,849**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,318
Lean lines** total).

## Gaussian-chord compactified low-tail milestone

`InitializationOuterFeatureMatrixFiberGaussianChordLowTailMesh.lean` carries
the literal initialized lower tail from the endpoint grid to every ordered
pair in the compactified source square.  On simultaneous unit-frequency
support and outside the all-hidden-row energy event, the existing deterministic
modulus subtracts
`outerWeightVariance * r * n * tau * (4 / N)` from the grid energy level.
Consequently the continuum lower-tail event is bounded by the exact double
finite sum of the uniform low-tail charges plus
`2 * r * n * exp (-3 * tau / 2)`.

This is an uncentered lower energy-level bound.  It neither couples to the
profile/reference-dependent upper-tail level nor proves a source-integral,
five-mode covariance, positive-margin, or first-hitting theorem.

Only the new target was checked directly (after compiling its existing
high-tail-mesh dependency):

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordLowTailMesh.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **99,020**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,489
Lean lines** total).

## Fixed-pair Gaussian-chord reference-tail milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTail.lean`
inverts the positive Gaussian-chord energy level explicitly.  For every
positive level `u`, the threshold
`-(2 / outerWeightVariance) * log (2 * u)` has Gaussian-chord level exactly
`u`.  Using the strict scalar reference positivity, this selects the two
levels `reference + deviation` and `reference - deviation` whenever the
nonnegative deviation is strictly below the reference.

The module therefore proves a literal fixed-source-pair tail for
`|actualGaussianChord - reference|`: it is the sum of the existing
profile-reference upper-tail charge at the upper selected level and the
uniform lower-tail charge at the lower selected level.  This is no longer an
assumed level-compatibility interface.

It remains a fixed-pair statement.  A finite source-grid union, a deterministic
source-integral/quadrature error, a five-mode covariance margin, and the
first-hitting theorem remain unproved.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTail.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **99,229**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,698
Lean lines** total).

## Reference-centered Gaussian-chord source-grid milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGrid.lean`
unions the literal fixed-pair absolute-deviation event over arbitrary ordered
finite source pairs.  Under the explicit grid premise
`deviation < reference(x,y)` at every pair, its probability is bounded by the
exact double sum of the already compiled pair-dependent reference-tail
charges.  No minimum is chosen implicitly and no independence is used.

The result is still only a finite-grid estimate.  A finite-grid lower bound
for the reference (or a supplied deviation), a deterministic source-integral
or quadrature error, a five-mode covariance margin, and the first-hitting
theorem remain unproved.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGrid.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **99,284**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,753
Lean lines** total).

## Positive reference-grid-minimum milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGridMinimum.lean`
defines the literal minimum of the deterministic Gaussian-chord reference over
the ordered square of any nonempty finite source set.  The minimum is strictly
positive because it is itself one of the finite scalar reference values.
Consequently, half this displayed minimum is nonnegative and lies strictly
below every grid reference value, discharging the only hypothesis of the
reference-centered source-grid tail.

The result supplies an unconditional finite-grid probability estimate, not a
numerical reference margin.  A deterministic source-integral or quadrature
error, five-mode covariance margin, and first-hitting theorem remain unproved.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGridMinimum.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **99,384**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,853
Lean lines** total).

## Reference-to-five-mode source-integral bridge milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveMean.lean`
specializes the existing weighted-integral stability theorem to the named
deterministic Gaussian-chord reference.  Thus any uniform source-square error
between the actual kernel and that reference gives, with no new analytic
argument, a `4 * n * epsilon` error in every fixed-fiber five-mode mean entry;
the companion theorem packages the same conclusion for all 25 entries.

This is an interface, not the missing uniform approximation.  It proves no
source mesh or continuum bound, no quadrature estimate, no five-mode positive
margin, and no first-hitting theorem.  Those remain required for the main
theorem.

Targeted verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveMean.lean
```

The declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **99,463**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**99,932
Lean lines** total).

## Compactified Gaussian-reference tail milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceModulus.lean`
establishes the missing deterministic modulus for the Gaussian-chord
reference itself.  Averaging the compiled actual-kernel row-energy modulus
over the common Gaussian environment gives, on the compactified source square,
the endpoint error
`outerWeightVariance * r * n * tau * distance + 2 * r * n * exp (-3 * tau / 2)`.
The unit-frequency support remains almost sure, so only the all-row-energy
tail is charged.

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh.lean`
then combines that reference modulus, the actual-kernel modulus, and the
already compiled reference-centered grid tail.  Its literal compactified
absolute-deviation event has probability at most the exact ordered-grid sum
of existing reference-tail charges plus `2 * r * n * exp (-3 * tau / 2)`.

This closes the finite-grid-to-continuum reference-kernel tail, but not the
main theorem.  The existing five-mode bridge can now consume this uniform
event after a threshold-selection wrapper.  A quantitative five-mode positive
margin, an overall probability/parameter budget, and the first-hitting
assembly remain open.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceModulus.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh
```

Both declaration audits found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **99,890**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**100,359
Lean lines** total).

## Reference-tail to five-mode event milestone

The weighted source-integral comparison was sharpened to require an error only
on `[-1, 1]^2`, the literal support of the normalized source measure.  This
removes an unnecessary all-real-source premise without changing the existing
`4 * n * epsilon` five-mode entry bound.

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean.lean`
uses the complement of the compiled compactified Gaussian-reference tail to
obtain that simultaneous bound for all 25 entries.  If the explicit error
`4 * n * (deviation + meshExcess)` is strictly below every supplied
determinant-stability radius, the tail complement is contained in the existing
five-mode reference-entrywise event.  Its complement therefore has exactly
the already proved finite-grid reference-tail charge plus the row-energy
charge.

This is a conditional splice, not a five-mode positivity proof: selecting
parameters inside a determinant-stability neighborhood and proving a positive
determinant for the deterministic five-mode reference are still open.  The
first-hitting theorem is consequently not yet established for concrete MMNN.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordKernel.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveMean.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean
```

The four changed declaration audits found only Lean's standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,044**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**100,513
Lean lines** total).

## Reference-tail to initialized five-Gram margin milestone

`InitializationOuterFeatureMatrixFiberFiveInitializedGramMargin.lean` now
states the existing complete-row concentration ledger in real probability.
This is a representation change only: it converts the existing ENNReal
centered five-by-five margin bound without adding a concentration estimate.

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean.lean`
then composes the compactified reference-tail complement, the simultaneous
25-entry comparison, and the existing determinant-stability transfer.  Given
a supplied determinant-stability neighborhood and a supplied explicit mesh
budget, it yields the initialized five-Gram quadratic margin

```text
reference.det / (2 * (5 * n)^4)
```

apart from the existing centered complete-row fluctuation.  The remaining
failure charge is exactly that fluctuation charge plus the compiled ordered
reference-tail grid sum and all-row energy charge.

This remains a conditional ledger, not a positive-definiteness proof.  It
does not prove `reference.det > 0`, construct stability radii, choose `N`,
`tau`, or the deviation to meet the mesh budget, close the final probability
budget, or establish the manuscript's first-hitting theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberFiveInitializedGramMargin.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean
```

Both changed declaration audits found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,175**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**100,644
Lean lines** total).

## Positive fiber-determinant witness milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD.lean` now
reduces strict positivity of the deterministic five-mode reference to one
concrete event.  If the fiber-mean determinant is strictly positive on any
positive-measure set of initializations, the pointwise PSD fiber mean is
positive definite there.  Every nonzero five-mode direction then has positive
quadratic energy on that same set, so the existing integral criterion yields
a positive-definite unconditional reference and hence a positive determinant.

The named corollary accepts the existing
`initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent delta` with
`0 < delta`.  This replaces the former all-directions support obligation with
the single analytic task of proving that one positive determinant threshold
has positive probability.

No lower bound for that event's probability, numerical determinant margin, or
parameter choice is proved here.  Thus the compactified-tail-to-Gram ledger
remains conditional, and the finite-width first-hitting theorem remains open.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD
```

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,222**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**100,691
Lean lines** total).

## Subunit fiber-determinant tail bridge milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD.lean` now
turns a real-probability upper bound strictly below `1` for the complement of
`initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent delta` into
strict positivity of the unconditional five-mode reference determinant, for
any supplied `delta > 0`.  The proof reuses Mathlib's probability-complement
identity and the preceding positive-measure determinant witness; no new
matrix or covariance argument is duplicated.

This is only a threshold splice.  No actual subunit bound for that determinant
event complement, positive determinant threshold, stability radius, or mesh
and tail parameter selection is proved.  The initialized five-Gram ledger and
the finite-width first-hitting theorem therefore remain conditional/open.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD
```

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,252**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**100,721
Lean lines** total).

## Actual row-Gram witness milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness.lean`
now supplies a non-circular strict-reference bridge.  Each actual normalized
five-by-five complete-row Gram entry is integrable, and the population
reference is its unconditional entrywise expectation.  Therefore a
positive-measure set on which the actual Gram determinant is positive makes
the reference positive definite and gives a positive reference determinant.

The bridge is specialized to the existing measurable
`sourceTrigonometricFiveOutputAnalysisRowGramDetEvent delta`: a positive
probability for its image under `nonAmplitudeEnvironmentTuple`, at any
`delta > 0`, implies the positive deterministic reference determinant.  The
proof uses the existing exact width-scaled actual-Gram identity, pointwise
PSD, and Mathlib's integral positivity criterion; it assumes neither a
reference determinant nor a determinant-stability neighborhood.

This does not prove positive probability (or a subunit complement tail) for
the raw row-Gram event.  It also proves no quantitative reference margin,
parameter budget, stopped-ball dynamics estimate, or first-hitting theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness
```

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,469**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**100,938
Lean lines** total).

## Raw row-Gram tail-to-margin milestone

`InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness.lean`
now makes the raw analytic tail interface directly reusable.  A real
complement tail strictly below `1` for the mapped
`sourceTrigonometricFiveOutputAnalysisRowGramDetEvent delta` gives that event
positive measure by the exact probability-complement identity.  For any
`delta > 0`, the existing actual-Gram witness then gives a positive canonical
reference determinant.

The same positive-probability raw event now feeds the existing finite
determinant-stability reduction, producing its initialized five-Gram margin
ledger with the literal centered-row charge plus the named reference-entrywise
convergence event.  This is only composition of existing exact identities,
PSD, Mathlib probability, and determinant stability; it adds no claimed
concentration estimate.

In particular, no subunit bound for the raw event complement, determinant
lower bound, reference-convergence tail, compatible parameter budget, or
stopped-trajectory/dynamics closure is proved.  The finite-width first-hitting
theorem remains open.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness
```

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,548**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**101,017
Lean lines** total).

## Supported raw row-Gram witness milestone

`InitializationTrigonometricFiveGramRawWitness.lean` now makes the raw
five-row determinant route topologically explicit.  The standardized source
column, its five trigonometric analysis coefficients, every raw row-Gram
entry, and its determinant are continuous in the non-amplitude environment.
Consequently, if one environment lies in the support of the mapped
non-amplitude law and has strictly positive raw determinant, the half-sized
determinant threshold has positive measure.  The existing actual-Gram bridge
then gives a strictly positive canonical population-reference determinant.

This is a support-to-probability reduction, not the missing analytic result:
it constructs neither a supported full-rank environment nor a quantitative
determinant or complement-tail bound.  It proves no reference-convergence
tail, parameter budget, stopped-ball dynamics estimate, or finite-width
first-hitting theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationTrigonometricFiveGramRawWitness.lean
lake build MMNNTrain.InitializationTrigonometricFiveGramRawWitness
```

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,697**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**101,166
Lean lines** total).

## Interior raw row-Gram witness milestone

`InitializationRawSupport.lean` now proves the support facts that the
qualitative raw-witness route actually consumes.  Every compact coordinate in
the interior of its uniform law is supported, every coordinate of a
nondegenerate Gaussian is supported, finite supported products are supported,
and continuous images preserve supported points.  Hence an initialization
tuple whose inner frequencies and phases lie in `(-1, 1)` and whose outer
biases lie in `(-pi, pi)` has a supported non-amplitude environment.

`InitializationTrigonometricFiveGramRawWitness.lean` therefore removes the
remaining abstract support premise: any such interior tuple with positive raw
five-row Gram determinant gives strict positivity of the canonical
five-mode population-reference determinant.  Gaussian weights, biases, and
amplitudes require no artificial interior restriction.

This is a qualitative reduction only.  It does not construct the required
interior tuple, prove its raw determinant positive, quantify a determinant
margin or probability, prove reference convergence, or establish the
first-hitting dynamics.  Those remain distinct prerequisites for the main
theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationRawSupport.lean
lake build MMNNTrain.InitializationRawSupport
lake env lean MMNNTrain/InitializationTrigonometricFiveGramRawWitness.lean
lake build MMNNTrain.InitializationTrigonometricFiveGramRawWitness
```

The changed declaration audits found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **100,858**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**101,327
Lean lines** total).

## Near-identity raw witness encoding milestone

`InitializationNearIdentityWitness.lean` now proves the elementary analytic
estimate actually needed by the proposed witness: for positive `epsilon`,
`sin (epsilon * x) / epsilon` differs from `x` by at most `epsilon^2 / 6` on
the source interval.  Mathlib's sine/cosine Lipschitz estimates transfer this
to every outer Fourier feature.  `NormalizedIntegralBounds.lean` adds the
matching almost-everywhere normalized-integral envelope, and
`InitializationNearIdentityFiveAnalysis.lean` turns the pointwise error into
five source-test coefficient bounds and proves that the ideal bounded
five-mode analysis matrix has positive Gram determinant.

`InitializationNearIdentityFiveActualWitness.lean` realizes this family as a
literal width-`5`, rank-`1` initialization coordinate tuple: one inner
frequency is `epsilon`, its single nonzero hidden weight is `epsilon⁻¹`, and
the five outer rows select the constant, first, and second real Fourier
modes.  Lean proves the decoded outer feature identity, the exact ideal-mode
identification, and the source coefficient formula with its literal
`(sqrt 5)⁻¹` normalization.

This is still not a positive raw determinant.  The remaining finite step is
to use the explicit coefficient error at a sufficiently small positive
`epsilon`, transfer the ideal determinant through the existing finite
entrywise determinant-stability lemma, and then apply the already proved
interior-support bridge.  No quantitative raw tail, reference-convergence
bound, mesh budget, stopped-GD estimate, or finite-width first-hitting result
is claimed.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake build MMNNTrain.InitializationNearIdentityFiveActualWitness
```

The changed declaration audits found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **101,257**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**101,726
Lean lines** total).

## Width-five near-identity raw determinant milestone

`InitializationNearIdentityFiveRawDeterminant.lean` completes the finite
determinant argument that the preceding encoding isolated.  It identifies the
ideal Fourier rows with the diagonal source-analysis matrix, proves the
actual source-coefficient error, and uses the existing finite entrywise
determinant-stability theorem to select one `epsilon` in `(0, 1)` for which
the actual width-`5`, rank-`1` source-analysis matrix is invertible.  Its raw
five-row Gram determinant is therefore strictly positive.

All compact coordinates of that explicit sample are then proved interior to
their initialized uniform laws.  The existing support bridge consequently
yields
`0 < (initializationOuterFeatureMatrixFiberFivePopulationReference 5 1).det`.
This is a genuine qualitative population-reference positivity result, not a
numeric determinant bound or an assumption.

The scope matters: the proof currently treats the literal width `5`, rank
`1` reference only.  Extending the minor construction to arbitrary `n >= 5`
and `r >= 1`, obtaining a quantitative reference margin, and proving the
independent reference-tail, mesh, probability-budget, and stopped-GD
estimates remain open.  The finite-width first-hitting theorem is not yet
proved.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake build MMNNTrain.InitializationNearIdentityFiveRawDeterminant
```

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

After this milestone, the committed source inventory is **101,513**
`MMNNTrain` lines, **186** facade lines, and **283** audit lines (**101,982
Lean lines** total).

## Generic-width near-identity reference-positivity milestone

`InitializationNearIdentityFiveWidthWitness.lean` now pads the verified
five-column Fourier witness to every width `5 + m` and rank `1 + s`.  The
first five output rows retain their exact near-identity features and literal
`(sqrt (5 + m))⁻¹` source normalization; all added output rows have zero
features and zero source-analysis columns.  A finite-sum split proves that
the full raw row Gram is precisely the Gram of the first five columns.

The existing coefficient approximation and finite determinant-stability
lemmas then yield an interior scale in `(0, 1)` with positive raw five-mode
Gram determinant for every such width and rank.  The established
interior-support bridge consequently proves
`0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det`
for all `n ≥ 5` and `r ≥ 1`, expressed as `n = 5 + m`, `r = 1 + s`.

This is qualitative reference positivity only.  It contains no uniform
positive determinant lower bound, no reference-tail or concentration result,
no mesh or probability-budget closure, and no stopped-GD or first-hitting
claim.  Those independent analytic obligations remain open.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake build MMNNTrain.InitializationNearIdentityFiveRawDeterminant
lake build MMNNTrain.InitializationNearIdentityFiveWidthWitness
```

The changed declaration audits found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Generic-width reference-tail parameter-selection milestone

`InitializationNearIdentityFiveReferenceTailParameters.lean` now removes the
qualitative parameter assumptions from the initialized five-mode reference-tail
ledger at every width `n = 5 + m` and rank `r = 1 + s`.  It reuses the
generic-width near-identity witness for strict reference-determinant
positivity and the existing finite determinant-stability theorem for positive
entrywise radii.

The new scalar selection is deliberately economical.  Mathlib's standard
limit `exp (-t) -> 0` selects a nonnegative row-energy cutoff; its
Archimedean reciprocal lemma then selects a positive mesh resolution making
the explicit two-part mesh excess arbitrarily small.  A literal positive
finite-grid reference minimum supplies the common deviation.  Those choices
discharge both the grid-reference and all 25 determinant-stability mesh-budget
premises, so the existing five-Gram margin ledger now has an existentially
selected `N`, deviation, and cutoff rather than externally supplied ones.

This is not a subunit probability result.  The chosen resolution is only
existential and the displayed grid union charge grows with its cardinality.
The formalization does not prove that the resulting reference-tail expression
is below `1`, gives no quantitative lower reference margin, and makes no
stopped-GD or first-hitting claim.  The remaining analytic tail is a
quantitative compatible calibration of the grid, deviation, cutoff, and all
tail charges.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationNearIdentityFiveReferenceTailParameters.lean
lake build MMNNTrain.InitializationNearIdentityFiveReferenceTailParameters
```

## Hidden-row energy calibration in the relative-band ledger

`InitializationHiddenWeightRowEnergyTailCalibration.lean` reuses the existing
logarithmic scalar cutoff for outer rows to calibrate the all-hidden-row
energy union: at
`tau = (2 / 3) log (4 n r / failureBudget)`, its exact charge
`2 r n exp (-3 tau / 2)` is `failureBudget / 2`.

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyCalibration.lean`
then substitutes that cutoff into both the compactified relative-band tail and
the existing five-Gram quadratic-margin ledger.  Those theorems remove the
free energy parameter from their displayed probability bounds, but retain the
explicit mesh, relative-band, and determinant-stability hypotheses.

This is a scalar-probability calibration only.  It neither supplies a
quantitative determinant radius nor selects a compatible mesh, and it has no
adaptive stopped-dynamics or first-hitting content.  The manuscript's main
theorem is therefore still open.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationHiddenWeightRowEnergyTailCalibration.lean
lake build MMNNTrain.InitializationHiddenWeightRowEnergyTailCalibration
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyCalibration.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyCalibration
```

The local axiom audit checked six public declarations across the two modules;
all use only `propext`, `Classical.choice`, and `Quot.sound`.

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Reference-tail high-charge obstruction milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailObstruction.lean`
now proves an exact limitation of the currently compiled reference-centered
tail ledger.  Whenever a nonnegative deviation is strictly below a positive
reference chord, the high-tail summand inherited from the conditional-mean
Markov bound is itself strictly greater than `1 / 2`.

This is a statement about the displayed upper-bound expression, not about a
lower bound for the true deviation probability.  In particular, it rules out
closing the existing positive-resolution grid union by parameter tuning alone:
the grid has at least two source nodes and the ledger applies that non-small
summand to every ordered pair.  The next route must replace this high-tail
step with a variance-sensitive conditional fluctuation estimate and separately
concentrate the common fixed-block profile around its deterministic reference.

No subunit tail, quantitative determinant margin, stopped-dynamics estimate,
or first-hitting theorem is proved by this obstruction result.

Targeted Lean `4.34.0-rc2` verification passed:

```sh
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailObstruction.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailObstruction
```

The changed declaration audit found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Two-sided conditional Gaussian-chord band milestone

`InitializationUniformFixedBlockGaussianChordConditionalTail.lean` now
exposes its upper chord tail for every nonnegative Chernoff parameter, while
`InitializationUniformFixedBlockGaussianChordConditionalBandTail.lean` joins
that result to the existing positive-Laplace lower tail.  Conditional on one
uniform fixed block, the literal Gaussian chord remains in the image of any
chosen hidden-energy interval except with the sum of the exact two Chernoff
products.  A relative-energy specialization chooses the standard
`(1 - delta)` and `(1 + delta)` thresholds and proves the positive-Laplace
admissibility condition when the row variance is positive.

`ConditionalKernelParametricBandTail.lean` supplies the reusable transport
step.  Given a conditional law, a measurable center, and fiberwise interval
endpoints contained in the centered epsilon-interval, it bounds the raw
absolute-deviation event by the bad-environment probability plus the uniform
fiber-band charge.  It uses the existing parameterized conditional-map and
conditional-tail-integration theorems rather than reproving disintegration.

This is still not an unconditional reference-tail bound.  The concrete
Gaussian-chord instantiation must establish the endpoint containment and
measurability, treat the zero-variance case without division, and compare the
realized variance with the conditional profile.  Existing Hoeffding control
of the fixed-block sine-square profile is available for that second layer.

No subunit grid tail, determinant margin, stopped-dynamics estimate, or
first-hitting theorem is claimed here.

Verification was restricted to the three edited Lean targets:

```text
lake build MMNNTrain.InitializationUniformFixedBlockGaussianChordConditionalTail
lake build MMNNTrain.InitializationUniformFixedBlockGaussianChordConditionalBandTail
lake build MMNNTrain.ConditionalKernelParametricBandTail
```

Each changed declaration passed the local axiom audit using only Lean's
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Initialized relative-band transport milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTail.lean`
now instantiates the two-sided conditional band for the literal initialized
Gaussian chord.  It names the measurable fixed-block row variance, exact
conditional mean, relative-energy chord endpoints, required centered radius,
and exact Chernoff charge.  On an arbitrary measurable environment where the
variance is positive and the radius and charge have given uniform bounds, the
raw initialized chord deviates from its conditional mean with probability at
most the environment-complement mass plus that charge.

`ConditionalKernelParametricBandTail.lean` also now has a finite-kernel,
real-valued transport theorem, so the existing real Chernoff inequalities are
used directly rather than duplicated through `ENNReal` conversions.

This leaves the essential analytic work explicit: construct the positive-
variance environment from the sine-square profile, prove a useful common
radius and charge there, handle the `V = 0` branch, and compare the
conditional mean to the deterministic reference.  No source-grid budget,
five-mode margin, stopped-GD estimate, or first-hitting theorem follows yet.

Verification was restricted to the edited targets:

```text
lake build MMNNTrain.ConditionalKernelParametricBandTail
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTail
```

The changed declaration audits found only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Zero-variance Gaussian-chord fiber milestone

`InitializationOuterFeatureMatrixFiberGaussianChordZeroVariance.lean` closes
the degenerate branch left by the relative-band transport.  If the literal
fixed-block sine-square row variance is zero, every deterministic sine-chord
coefficient is zero (including the `n = 0` case), so the full hidden-coordinate
chord vector vanishes for every hidden-weight matrix.  Reusing the exact
conditional-law pushforward, the conditional Gaussian-chord kernel is then
exactly `Measure.dirac (1 / 2)`, and the named conditional mean is `1 / 2`.
This avoids every division by the variance.

This resolves only the degenerate conditional fiber.  The remaining analytic
tail still needs a measurable positive-variance profile event with useful
radius and Chernoff-charge bounds, followed by comparison of the conditional
mean with the deterministic reference and the finite source-grid union.  It
does not establish a reference-centered raw tail, a covariance margin, a
stopped-GD estimate, or the main first-hitting theorem.

Verification was restricted to the changed module:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordZeroVariance.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordZeroVariance
```

The local axiom audit checked its three declarations and found only Lean's
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Zero-aware relative-band Gaussian-chord transport milestone

`ConditionalKernelParametricBandTail.lean` now also provides a direct
fiber-centered-tail transport interface.  The new
`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandZeroVariance.lean`
uses it to join the existing positive-variance relative Chernoff band with
the exact zero-variance Dirac fiber.  At every positive-variance fiber, the
named relative band bounds the centered tail directly; at `V = 0`, that tail
is exactly zero for every nonnegative radius.

Consequently, for any measurable positive-variance good set `A` with a
uniform radius and Chernoff charge, the initialized raw chord tail charges
only the pushforward mass of `(A union {V = 0})ᶜ`, plus the charge.  This is a
strictly sharper proof boundary than charging all of `Aᶜ`: degenerate fibers
are no longer counted as failures.

The theorem does not yet construct `A`, bound the surviving positive-variance
complement, compare conditional means with the deterministic reference, or
form a source-grid union.  It therefore supplies an exact case split for the
analytic tail but does not prove a reference-centered covariance estimate,
a five-mode margin, stopped-GD control, or the unconditional first-hitting
theorem.

Verification was restricted to edited Lean targets:

```text
lake build MMNNTrain.ConditionalKernelParametricBandTail
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordZeroVariance
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandZeroVariance
```

Local axiom audits checked four generic declarations, four zero-fiber
declarations, and two synthesis declarations; all use only Lean's standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Variance-free relative-band charge milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge.lean`
now proves the algebraic cancellation in the positive-variance branch.  With
the relative Chernoff parameters, the two-sided charge is exactly
`exp (-delta * r / 2) * product (sqrt (1 / (1 + delta)))^-1 +
 exp (delta * r / 2) * product (sqrt (1 / (1 - delta)))^-1`.
It therefore depends only on rank and relative error, not on the common-block
row variance.  The resulting transport theorem joins this fixed charge with
the previous zero-aware split: any measurable positive-variance set on which
only the relative-band radius is at most `epsilon` has centered raw-tail
probability bounded by the complement of that set together with `V = 0`, plus
the universal charge.

This is a simplification, not a global tail theorem.  The next analytic
obligation is to define a measurable profile event that bounds the radius and
to control its complement using empirical sine-square concentration.  The
conditional-mean-to-population comparison, finite source-grid union,
five-mode covariance margin, stopped dynamics, and main theorem remain open.

Verification was restricted to the changed target:

```text
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge
```

The local axiom audit checked its four declarations and found only Lean's
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Canonical relative-band radius event milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEvent.lean`
now eliminates the remaining arbitrary-good-set interface.  It proves
measurability of the relative-band radius and of the canonical event
`{V > 0 and radius <= epsilon}`.  Since the variance is everywhere
nonnegative, the exact zero-aware complement simplifies to the literal
positive-variance radius exception `{V > 0 and epsilon < radius}`.
The compiled raw-tail theorem has precisely that exception probability plus
the variance-free rank/error Chernoff charge.

The theorem deliberately does not bound this exception event.  Its next
input is a quantitative deterministic comparison from the radius to the
empirical sine-square profile, after which the existing Hoeffding profile tail
can control it.  The following reference-tail module supplies the already
available conditional-mean/population bridge; a finite source-grid union,
covariance margin, stopped dynamics, and the main theorem remain open.

Verification was restricted to the changed target:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEvent.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEvent
```

The local axiom audit checked all five declarations and found only Lean's
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Profile-exposed reference-centered relative-band tail milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusProfile.lean`
identifies the decoded fixed-block variance exactly with `trainableVariance`
times the existing empirical sine-square profile, then transports the radius
exception from the common-block pushforward back to raw initialization.
`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTail.lean`
combines that centered tail with the established profile-to-reference
Hoeffding tail by the triangle inequality.  Thus the literal raw event at
radius `epsilon + profileReferenceTailRadius(eta)` is bounded by three terms:
the raw radius exception, the variance-free relative Chernoff charge, and the
existing Hoeffding charge.

This is a reference-centered fixed-pair tail decomposition, not a usable
subunit tail estimate yet: the named radius exception is still unbounded.
The required next lemma is a finite-rank deterministic estimate for the
relative endpoints versus the product conditional mean.  Only after that
radius term is controlled can the existing finite-grid and covariance path be
reused.

Verification was restricted to the two changed targets:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusProfile.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusProfile
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTail
```

Local axiom audits checked three profile-transport declarations and one
reference-tail declaration; all use only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Finite-rank relative-band radius envelope milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelope.lean`
closes the named radius exception without adding a new concentration input.
It rewrites the conditional mean as the scalar finite product
`(sqrt (1 + V / (3 r)))^-r / 2`, then reuses Mathlib's two logarithmic bounds
to place that mean between the relative endpoints.  The already proved
deterministic row-variance envelope `V <= 4 / 3` gives the concrete rank
condition `2 / (9 r + 2) <= delta`; for `0 <= delta < 1` it proves
`radius <= 2 delta / 9` on every common block.  Consequently the raw radius
event at that tolerance is literally empty.

The final theorem of this module is a fixed-pair, reference-centered tail with
only two terms: the variance-free relative Chernoff charge and the existing
Hoeffding profile charge.  It is conditional on the explicit rank/error
calibration above; it is not a finite-grid estimate, a covariance margin, a
stopped-dynamics theorem, or the manuscript's main theorem.

Verification is restricted to the changed target:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelope.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelope
```

The local axiom audit is likewise restricted to this new module.  Its public
declarations use only Lean's standard axioms (`propext`, `Classical.choice`,
and `Quot.sound`).

## Rank-calibrated relative-band source-grid milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeGrid.lean`
unions the new radius-free fixed-pair reference tail over arbitrary ordered
source grids.  It retains the exact common charge
`relativeBandUniversalCharge + profileHoeffdingCharge`, then collapses the
double sum to `sites.card^2` times that charge.  The compactified specialization
has exactly `(N + 1)^2` copies when `N > 0`.

This is probability bookkeeping only.  It does not select numerical rank,
relative error, profile tolerance, or mesh values; prove the two-term charge
subunit; transfer the new tail to the continuum; establish a five-mode margin;
or control adaptive stopped dynamics.  Those remain required before the main
theorem can be claimed.

Verification is restricted to the changed target:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeGrid.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeGrid
```

The local axiom audit checks its five declarations only.

## Rank-calibrated relative-band compactified mesh milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh.lean`
connects the new fixed-pair ledger to the already compiled compactified mesh
and five-mode entrywise interfaces.  Its only new hypothesis is explicit and
finite: every compactified-grid pair must satisfy
`2 * delta / 9 + profileReferenceTailRadius <= deviation`.  Under that
supplied profile-radius budget, the old uniform absolute-deviation grid event
is contained in the relative-band grid event.  The existing actual/reference
moduli then give the same compactified continuum event with failure charge

```text
(N + 1)^2 * (relativeBandUniversalCharge + profileHoeffdingCharge)
  + 2 * r * n * exp (-3 * tau / 2).
```

The final theorem transfers that bound to every five-mode
population-reference entrywise neighborhood satisfying the existing explicit
mesh and determinant-radius budget.  It reuses the compiled source-integral
and mesh proof; it adds no independence claim and no new concentration
estimate.

This remains conditional.  It does not prove the displayed uniform
profile-radius budget, choose numerical rank/error/profile/mesh parameters,
show the two-term charge is subunit, give a quantitative determinant margin,
or establish the adaptive stopped-dynamics estimates.  Consequently it is
not the manuscript's main theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh
```

The local axiom audit checked its four declarations and found only Lean's
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Uniform profile envelope through five-Gram margin milestone

`InitializationUniformFixedBlockGaussianChordProfileRadiusEnvelope.lean`
proves the source-uniform analytic estimate
`profileReferenceTailRadius <= eta / (18 * n) + HoeffdingCharge` at positive
width and rank.  It uses Mathlib's one-dimensional mean-value theorem for the
smooth Gaussian product and the nonexpansiveness of `toNNReal`.

The mesh module now instantiates its deviation with `2 * delta / 9` plus this
envelope.  The exact relative-band charge therefore reaches the compactified
source event, five-mode entrywise event, and existing five-Gram
quadratic-margin ledger with no residual profile-radius hypothesis.

Concrete scalar calibration, a subunit probability budget, a quantitative
determinant margin, and adaptive stopped dynamics are still open, so the main
theorem is not claimed.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake build MMNNTrain.InitializationUniformFixedBlockGaussianChordProfileRadiusEnvelope
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh
```

Local axiom audits checked four public declarations in the radius-envelope
module and eight in the mesh/five-Gram module; all use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Relative-band rank-charge decay milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge.lean`
now proves that, for every fixed `0 < delta < 1`, the variance-free
two-sided relative-band Chernoff charge tends to zero as hidden rank tends to
infinity.  The proof rewrites the charge as the sum of two geometric
sequences.  Their bases are respectively
`exp (-delta / 2) * sqrt (1 + delta)` and
`exp (delta / 2) * sqrt (1 - delta)`; the strict tangent inequality for `exp` makes both
strictly smaller than one.

This discharges the rank-only portion of scalar calibration.  It does not
select a rank compatible with the source-mesh cardinality, the profile
Hoeffding term and its `eta / n` radius cost, or a quantitative determinant
margin.  It therefore does not prove a subunit probability budget or the
manuscript's main theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge
```

The local axiom audit at that milestone covered the module's five public declarations and found
only `propext`, `Classical.choice`, and `Quot.sound`.

## Joint relative-band finite-grid calibration milestone

The scalar parameters for the relative-band tail are now selected jointly.
For arbitrary positive profile-radius and Hoeffding budgets, the profile
module chooses a width `n >= 5` and `eta = 9 * rho * n`.  This makes
`eta / (18 * n) + exp (-eta^2 / (8 * n))` smaller than the radius budget
and makes the exact Hoeffding charge smaller than its assigned budget.
Independently, the relative-band charge module chooses a positive rank meeting
`2 / (9 * r + 2) <= delta` while making its Chernoff summand arbitrarily
small.

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTailCalibration.lean`
combines those choices and carries them through the existing finite-grid union
theorem: for every fixed finite source grid and every positive failure budget,
there are `n`, `r`, and `eta` for which the literal relative-band grid event
has probability below that budget, while the actual profile radius is
uniformly below the chosen radius budget.

This is not yet a compactified-continuum or five-Gram probability result.
The mesh resolution must still be selected compatibly with the determinant
stability radii and the row-energy cutoff; its cardinality and the
`2 * r * n * exp (-3 * tau / 2)` term remain coupled to that selection.
The quantitative determinant and adaptive stopped-dynamics obligations also
remain open, so the main theorem is not claimed.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge
lake env lean MMNNTrain/InitializationUniformFixedBlockGaussianChordProfileRadiusEnvelope.lean
lake build MMNNTrain.InitializationUniformFixedBlockGaussianChordProfileRadiusEnvelope
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTailCalibration.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTailCalibration
```

The current local axiom audit checks six declarations in the rank-charge
module, six in the profile-envelope module, and two in the new calibration
module.  All fourteen use only `propext`, `Classical.choice`, and `Quot.sound`.

## Rank-uniform compactified Gaussian reference-floor milestone

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFloor.lean` proves
that the exact deterministic Gaussian chord reference kernel is at least
`exp (-2 / 9) / 2` on the whole compactified source square, uniformly in every
positive width and hidden rank.  The proof reuses the existing fixed-block
covariance lower profile, the literal variances `1 / (3 n)` and `1 / (3 r)`,
and Mathlib's exponential comparison; no new probabilistic assertion is made.

The existing qualitative five-Gram reference-tail mesh selector now uses this
floor rather than a finite-grid minimum.  Its reference threshold is therefore
independent of the selected mesh and rank.  This removes one circular
dependence from the old reference-tail branch, but it does not provide a lower
bound for the determinant-stability radii, an upper bound for the selected mesh
or energy cutoff, a subunit tail charge, or an adaptive stopped-dynamics proof.
It consequently does not establish the manuscript's main theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceFloor.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFloor
lake env lean MMNNTrain/InitializationNearIdentityFiveReferenceTailParameters.lean
lake build MMNNTrain.InitializationNearIdentityFiveReferenceTailParameters
```

## Calibrated relative-band mesh-choice milestone

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyMeshChoice.lean`
inverts the hidden-row logarithmic calibration: the failure budget
`4 n r exp (-3 tau / 2)` reproduces the cutoff `tau`.  Reusing the existing
mesh-excess selector, it therefore chooses a positive mesh resolution and a
positive calibrated failure budget with arbitrarily small mesh excess.

For any fixed relative-band profile deviation that already lies strictly
inside every determinant-stability radius after the `4 n` scaling, the module
selects those mesh parameters and instantiates the five-Gram quadratic-margin
bound.  Thus the tail statement no longer has either an external `tau` or an
external mesh-budget hypothesis.

The determinant-stability matrix and its positive slack are still conditional
inputs, and the displayed probability bound is not proved subunit.  This does
not prove adaptive stopped dynamics or the finite-width first-hitting theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyMeshChoice.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyMeshChoice
```

The local axiom audit checked the module's four public declarations and found
only `propext`, `Classical.choice`, and `Quot.sound`.

## Kernel-adapted triple-Gram checkpoint (2026-09-22)

The normalized cosine-kernel row construction now has a proved contraction
for every orthonormal finite test family.  Hence the five trigonometric tests
satisfy the exact reference-cosine finite-test domination required by the
conditional small-ball theorem, without any global residual observability
assumption.

The corresponding amplitude-linear analysis map is identified with its
literal coefficient matrix, and its row Gram is proved entrywise equal to the
finite empirical `K_c M_v K_s M_v K_c` form.  Both edited targets pass under
Lean 4.34.0-rc2.  The limiting uniform determinant floor and finite-width
probability transfer for this triple Gram remain open.

## Kernel-adapted post-kick bridge checkpoint

The normalized kernel-adapted cosine row matrix now realizes the empirical
cosine-covariance action exactly.  Separately, the fixed-pair strict score and
full-entry events now imply the literal post-first-kick compactified hidden
chord-energy event, with the complement bounded by the sum of their two
failure charges.  The two endpoint targets pass under Lean 4.34.0-rc2.

This checkpoint does not establish the unconditional score tail.  The actual
remaining analytic object is the manuscript's three-factor Gram
`K_c M_v K_s M_v K_c`, followed by its uniform finite-width probability bound
and a quantitative endpoint modulus for the compactified score.

## Literal compactified determinant and score-tail closure

The compactified-chord route now has a complete explicit probability chain
from its finite reference determinant to the literal initialized kick-score
tail.  The frozen five-row determinant event is measurable; its raw
four-event preimage has an explicit union-bound ledger; and the corresponding
pushforward charge feeds the conditional five-dimensional Gaussian
small-ball theorem, common-energy band, and normal-volume atlas.  The final
score bound no longer assumes an unnamed environment-failure probability.

The finite reference margin is also uniform on a rectangular tail of
independently large width and rank, rather than only on the diagonal.  This
removes the previously identified `n = r` scheduling restriction.

The remaining analytic input is narrower but genuine: a positive
reference-covariance margin on the moving compactified residual family (plus
its explicit perturbation radius).  Global coercivity is neither true nor
used.  Once this restricted margin and the scalar charge choices are supplied,
the compiled score tail can be inserted into the existing stopped-trajectory
and first-hitting ledgers.  Thus this milestone is substantial progress but
does not yet prove the unconditional headline theorem.

## 2026-09-21 changed-file repair audit

After the direct-Taylor high-shell, compact-anchor, raw-union, strict-reference
ridge, and logarithmic-horizon repairs, the serialized changed-file audit
covered 226 changed Lean modules. 209 compiled and 17 remained failing
(92.5% changed-file compilation). The remaining failures are concentrated in
the Gaussian-chord/FiveMean comparison, finite-source spectral diagonalization,
environment-dependent actual atlas, strict-complement Cauchy invariance, and
the mixed-cosine witness chain. No full-project build was used for this audit.

## Continuous cutoff-band conditional-law core

`InitializationAdaptiveCutoffBandConditionalLaw.lean` now exposes the
environment and the lower continuous cutoff amplitude, then transports the
existing strict-complement conditional Gaussian law through the reference
field difference.  The literal first-kick residual name was also moved to the
lightweight residual-split module, so this source ledger no longer imports the
rational-filter entry theorem merely to name that residual.

This is a conditional-law and measurability milestone, not the missing
analytic tail.  The remaining premise is a measurable good event on the
exposed pair with a fiberwise Hilbert--Schmidt/covariance bound for the band
field; only then can the conditional quadratic tail be integrated.  No
unconditional initialization or stopped-trajectory theorem follows yet.

Targeted Lean `4.34.0-rc2` source checking passed:

```text
lake env lean MMNNTrain/InitializationFirstKickResidualL2Split.lean
lake env lean MMNNTrain/InitializationPostKickActualResidualStrictSourceSplit.lean
lake env lean MMNNTrain/InitializationAdaptiveCutoffBandConditionalLaw.lean
```

## Cutoff-band good-event tail interface

`ConditionalKernelTailIntegrationOnEvent.lean` was migrated to Lean 4.34rc2
and again proves the reusable good-event conditional-kernel transport.  The
new `InitializationAdaptiveCutoffBandConditionalTail.lean` specializes it to
the continuous cutoff-band reference field.  Given a measurable exposed event
`A` and a fiberwise kernel bound `κ(x){‖F‖ ≥ R} ≤ c` on `A`, it proves
`P{‖F‖ ≥ R} ≤ (P.map X)(Aᶜ) + c`.

Thus the analytic tail has a short, verified interface: construct `A`, prove
its exposed-pair failure probability, and prove the fiberwise Hilbert--Schmidt
or covariance tail.  Those quantitative premises are still open; this does
not establish an unconditional tail or the main theorem.

Targeted Lean `4.34.0-rc2` source checking passed:

```text
lake env lean MMNNTrain/ConditionalKernelTailIntegrationOnEvent.lean
lake env lean MMNNTrain/InitializationAdaptiveCutoffBandConditionalTail.lean
```

## Continuous cutoff-band source reduction

`InitializationActualCompressionCutoffBandSourceBound.lean` combines the
continuous-cutoff nesting identity with the finite-rank Hilbert--Schmidt
reduction.  If the finite compression approximates the actual source map with
Hilbert--Schmidt error at most `rho`, then the cutoff band between a lower
cutoff and the strict-high cutoff is bounded by `(rho + tau)` times the
lower-cutoff amplitude norm.  This is the deterministic source term needed by
the three-way adaptive-error ledger; it introduces no spectral-gap event.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/FiniteRankL2Energy.lean
lake env lean MMNNTrain/InitializationStrictComplementHilbertSchmidtReduction.lean
lake env lean MMNNTrain/InitializationActualCompressionCutoffNesting.lean
lake env lean MMNNTrain/InitializationActualCompressionCutoffBandSourceBound.lean
```

The remaining middle-field conditional tail still needs its fibrewise
Hilbert--Schmidt good event and probability charge; this reduction does not
assert either analytic input.

## Strict-reference complementary feature-error reduction

`InitializationPostKickStrictReferenceComplementErrorBound.lean` proves the
literal canonical-ledger error field is bounded by the strict-complement
Euclidean amplitude norm times the existing direct Hilbert--Schmidt
actual-minus-frozen-high map bound.  A scalar corollary supplies the exact
`errorBound` component required by the canonical half-ridge event.  This is a
deterministic reduction, not a conditional or unconditional tail: bounding the
remaining product on a common event is still open.  Only static source hygiene
has been performed under the active skip-verification instruction.

## Full-entry ordinary strict-reference ridge-ledger terms

`InitializationPostKickStrictReferenceLedgerFullEntryBounds.lean` proves the
three deterministic full-entry bounds used by the canonical half-ridge
ledger: the initial output-bias field is at most `B`; the bias correction is
at most `|eta| (B + n A + coefficientSum)`; and the amplitude correction is
at most `|eta| n (B + n A + coefficientSum)`.  Their exact `32`, `8`, and `8`
squared contributions are then assembled into one scalar inequality.

This does not prove the target ridge energy, frozen-complement energy,
strict-high field, or adaptive feature-map-error bounds, and hence does not
produce the ledger event or main theorem.  Static source hygiene only has run
for this addition, as requested; Lean/Lake/LSP verification and axiom audit
remain deferred.

The module additionally packages those four remaining component bounds with
full entry into an upper bound for the literal named canonical half-ridge
ledger.  Once a common good event supplies them, the existing reconstruction-
budget theorem consumes the result without further residual reassembly.
The named component-event intersection enters the ledger event after the
displayed `zeta^2 / 2` scalar budget is established; no component
measurability or probability statement is claimed.

Avoidance of the pre-existing frozen-complement half-ridge Chernoff event now
supplies its component-event inequality with energy `mu * threshold`.  Thus
the existing candidate-reference tail can be charged directly in the ledger;
the target, strict-high, and adaptive-error tails remain open.

## Shared stopped-ball scheduled-tail handoff

`InitializationStoppedBallScheduledTail.lean` now centralizes the standard
deterministic implication

```text
full entry + candidate-ball containment + ballwise product-tangent lower field
  => ScheduledTrajectoryTailConditions.
```

The proof derives both Taylor descent and every positive-time `pl_succ` step;
the two previously duplicated high-shell scheduled-tail modules reuse it.
This refactor does not establish its two genuine premises.  In particular,
the strict-reference ridge route still needs a uniform tangent-energy field
on its stopped ball, while the old direct high-shell construction remains
insufficient at the intended scale.  This milestone has source-only hygiene
checking, not Lean verification, because verification is currently deferred.

## Current analytic and stopped-dynamics boundary

The new frozen five-test determinant handoff packages existing reference-tail
and finite matrix-stability lemmas: on a common entrywise budget, both scaled
literal frozen sine and cosine covariance test matrices have determinant at
least half the positive Gaussian-chord reference determinant.  It is not the
manuscript all-cosine operator fifth-margin, and it has only static hygiene
under the current skip-verification instruction.

For entry, the existing rational-ridge reconstruction interface can already
replace the obsolete high-shell projected-residual condition.  The remaining
probabilistic entry certificate is a high-probability
`HasRidgeReconstructionBudget` event on the strict reference shell.  For the
full theorem, the central missing deterministic theorem remains a transport
from that ridge/filter estimate plus tangent-kernel stability on the stopped
ball to the certificate field `pl_succ`.  No such stopped-ball transport is
currently implemented; it cannot be supplied by the selected-score or
direct-Taylor scalar modules.

## Correct next analytic targets

Separate frozen sine/cosine test-covariance determinant floors do not control
their mixed analysis operator, so they cannot by themselves provide the
required fifth singular-value margin.  The valid direct small-ball target is
instead the determinant of a literal selected cosine--sine five-row
cross-minor; its deterministic determinant/trace conversion already exists.

`InitializationPostKickStrictReferenceCanonicalRidgeBudget.lean` fixes the
strict-reference half-ridge coefficient and its residual remainder, then
defines a scalar budget event whose membership yields
`HasRidgeReconstructionBudget`.  This gives the pending parametrix probability
argument a canonical event rather than an existential witness.  Only static
hygiene has been run.

The fixed remainder has additionally been identified with the usual
half-ridge rational low-filter of the literal residual.  Hence the
reconstruction budget follows from a canonical coefficient bound plus residual
upper and lower bounds; a separate random remainder estimate is unnecessary.
The standard low-filter inequality also turns the manuscript-style half-ridge
quadratic estimate into that scaled coefficient bound.  The target-ridge
estimate controls only the fixed target component.  The still-open total
quadratic tail must reassemble it with the independent initialized-field
energy and the two first-update correction terms, alongside the residual
bounds.  Their displayed scalar budget now directly yields
`HasRidgeReconstructionBudget`.

`InitializationPostKickActualResidualStrictSourceSplit.lean` supplies the
exact first part of this reassembly: the literal initialized field at the
updated features is split into actual strict-high and strict-complement source
fields inside the existing target/bias and two-correction residual identity.
The complementary field in this identity is not the frozen-high Gaussian
candidate used by the current conditional energy tail.  Establishing the
needed field-level comparison is therefore still open; a covariance bound
alone cannot fill that gap.  A standard operator-norm bound now turns that
future feature-map comparison into the corresponding complementary-field
error.  The module is source-only under the active skip-verification
instruction.

For the candidate reference, the same source now identifies the ledger error
exactly with `(X_actual - X_reference)` evaluated on the strict complementary
source vector.  This permits a future conditional tail to target the required
random field directly, instead of unnecessarily requiring an operator-norm
comparison of the full maps.  It establishes no such tail.

The new feature-map Hilbert--Schmidt comparison closes the deterministic
half of this point: source high/complement bounds, the score difference, and
the row envelope imply a width-free coordinate Hilbert--Schmidt bound for
`X_actual - X_reference`.  The `n⁻¹ᐟ²` feature normalization cancels when its
squared coordinate errors are summed.  This is not a probabilistic closure:
the map still depends on the complementary Gaussian vector to which it is
applied, so an appropriate conditional/chaos tail remains necessary.

`InitializationAdaptiveFeatureMapThreeWaySplit.lean` now records the exact
manuscript remedy for that dependence.  After the already-formalized
high/small/null source split is connected to post-kick feature maps, insert an
intermediate small-sector map `X_s` and write
`(X_actual - X_ref) xi = (X_s - X_ref) (xi_h + xi_s) +
(X_s - X_ref) xi_0 + (X_actual - X_s) xi`.
The first and third terms require deterministic comparison estimates; only
the middle term can use the existing conditional Gaussian machinery.  The
identity and its triangle-inequality ledger are source-only under the active
skip-verification instruction.

The implementation now also identifies the actual map exactly: freezing the
full standardized amplitude reconstructs the original initialization sample,
and hence its frozen candidate equals the literal post-kick feature map.  The
named high-plus-small candidate and the already available hard spectral
projectors therefore instantiate the three-term identity with the exact
high/small/null source fields of the manuscript.  This has not supplied the
needed small-sector transport, null-sector Gaussian tail, or actual-versus-
high-plus-small comparison; it is deterministic source algebra only.

The null field nevertheless now has the correct economical *fibre* tail
interface: a supplied Hilbert--Schmidt bound for `(X_s-X_ref) P_0` feeds the
existing dimension-free Gaussian second-moment/Markov theorem, with charge
`rho^2 / (3 radius^2)`.  This avoids a fresh finite-dimensional integration
proof.  It is not yet an unconditional statement, because transporting the
fibre estimate through conditioning on environment/high/small requires the
still-missing joint measurability of the hard spectral projectors.

`InitializationPostKickFeatureMapSplitComparison.lean` has generalized the
existing width-free first-kick map comparison from the strict-cutoff split to
an arbitrary exact source split.  Taking the full sample to be the frozen
high-plus-small sample and its complement to be the small source block is the
literal deterministic `X_s-X_reference` comparison in the manuscript.  This
reuses the established hidden-score bound rather than developing a second
Taylor argument.  Bounds on the small source, row envelope, and the resulting
field are still absent.

The high-plus-small specialization is now also stated explicitly.  With the
four standard source/row envelopes it bounds the Hilbert--Schmidt norm of
`X_s-X_reference` by the small-radius score-comparison expression, without a
width factor.  This closes the map-level deterministic part of the first
three-sector term.  A new reusable finite Cauchy--Schwarz lemma supplies the
Hilbert--Schmidt-to-field step, so the named high-plus-small active field has
the full displayed deterministic product bound.  Its source/row envelopes
remain probabilistic inputs.

The same generic comparison now handles the third field
`(X_actual-X_s) xi`: it is bounded by the full standardized amplitude norm
times the score-comparison expression with the negligible-sector radius.
This formalizes the manuscript's only legitimate use of the `sqrt(n)` source
norm.  The small/null source estimates and their probability envelopes remain
open.

The same exact decomposition has a generic positive-self-adjoint resolvent
ledger: the four main fields carry coefficient `8`, and each update correction
coefficient `4`.  It is a deterministic reduction of the total canonical
quadratic estimate to component energies, not any of the required component
tail bounds.

The frozen-complement component itself now reuses the existing global
candidate Chernoff tail, through an equality of its strict-reference energy
event with the literal conditional-Gaussian candidate event.  This applies at
the canonical half-ridge as well.  The field-comparison error and all other
ledger components still require their own bounds.

The target/bias component now reduces to twice the target ridge energy plus
four times the squared initial output-bias field norm, using a reusable
half-ridge difference bound.  Consequently its missing work is precisely the
target-ridge tail and the ordinary scalar bias tail, not another residual
decomposition.

At the total level, the literal canonical quadratic is bounded by one visible
ledger: target ridge (`16`), frozen complement energy (`8`), initial bias
square (`32`), strict-high and map-error squares (`16` each), and the two
update-correction squares (`8` each).  Proving these component bounds on a
common high-probability entry event remains, as does all stopped dynamics.
Membership in the named ledger event now directly yields the canonical ridge
reconstruction budget after the existing residual upper/floor inputs, so this
remaining probability task has no further deterministic assembly gap.

The canonical module also accepts the intersection of that event with the
strict shell as the entry certificate's good event, so an eventual budget tail
need not hold throughout the full shell.  The later stopped-tail condition is
still an explicit required input.

## Direct high-shell route audit

The logarithmic-rank source five-Gram and target-reference determinant tails
are already quantitative, and the lower residual shell is assembled from the
source tail plus a fifth-power Gaussian small ball.  The remaining direct
route obstruction is structural: the present high-shell event uses
`sqrt(n) * amplitudeCap` for both projection and amplitude radii.  This
cannot be reconciled with a small residual-floor small-ball charge and a
small coordinatewise amplitude-union failure by further scalar calibration.

The existing dimension-free source-output Markov cap is an additional residual
upper bound only; it does not replace those radii.  The next implementation
target is a source-output/finite-rank first-kick transport bound that avoids
the coordinatewise `sqrt(n)` loss.  No Lean, Lake, LSP, axiom audit, commit,
or push has been run in this continuation.

## Per-block anchor amplification

`FiniteIndependentPairEventAmplification.lean` now retains a product of
varying conditional failure charges, `∏ i, q_i`, for a finite family of
environment-dependent fibre events.  The anchor-block adaptive-minor tail
uses this stronger result, allowing different selected rows, determinant
floors, and compact fibre charges across pairwise-disjoint blocks.

The common-environment complement remains explicit and is not claimed small;
proving its high-probability nondegeneracy is still the analytic tail gap.
Only static hygiene was run for these edits, per the active skip-verification
instruction.

`AdaptiveCompactEventTail.lean` additionally turns any measurable pointwise
positive minor event into a compact uniform-margin certificate, with only an
arbitrary positive regularization slack added to its complement charge.  The
remaining task is therefore quantitative measurability/nondegeneracy of the
common environment, not another compactness construction.  This file also
has static hygiene only.

## Frozen Taylor Gaussian-chord reference bridge

`InitializationFrozenHiddenTaylorFiberGaussianChordActualComparison.lean`
and `InitializationFrozenHiddenTaylorFiberGaussianChordReferenceTail.lean`
now connect the literal frozen Taylor features to the existing compactified
Gaussian-chord reference tail.  On the factorial-Cauchy event and outside the
existing literal reference tail, the frozen sine and cosine five-test fibre
means are close to the normalized population reference.  Intersecting with
the existing simultaneous Hoeffding event gives the corresponding literal
empirical covariance entry bounds.

The module also rescales these bounds into the existing
`finiteFiveMatrixEntrywiseClose` neighborhood of the unnormalized reference,
so the standard finite determinant-stability result can be applied directly.
It selects mesh resolution, deviation, energy cutoff, finite covariance
tolerance, and Taylor degree inside arbitrary positive reference radii.  The
factorial/reference failure bound is exported in both real and ENNReal form,
allowing direct use of the prior finite-covariance union theorem.

This is not a concrete first-hitting certificate: it does not prove the
manuscript's compact chart determinant/singular margin, make the complete
failure ledger small at the required logarithmic rates, establish the
target/parametrix estimates, or supply stopped-region trajectory conditions.
No Lean/Lake/LSP verification or axiom audit was run for these additions under
the active skip-verification instruction; only static source hygiene was
performed.

## Exact width-normalized centered target-test tail

`TargetCenteredBasisRepresentative.lean` now records that the common two-target
representative envelope is at least one, hence strictly positive.
`InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailVariance.lean`
then computes the literal finite Hoeffding variance sum for one bounded
target-test entry as `envelope^4 / n`; this is an exact normalization identity,
not an asymptotic estimate.  Finally,
`InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailExplicit.lean`
substitutes it into the already proved conditional-law integration theorem.
The simultaneous four-entry centered tail therefore has the explicit charge
`8 * exp (-epsilon^2 / (2 * (envelope^4 / n)))`, so its exponent is linear in
width and introduces neither a truncation nor an environment-complement term.

This closes the centered-tail *normalization* gap, but not its complete
calibration: a future joint selector must choose width compatibly with the
mesh/rank parameters and make this charge, the Cauchy failures, and the
residual-shell ledger jointly subunit.  It also does not realize the residual
event or transport it through the stopped gradient-descent path.  The main
theorem remains unproved.  Roadmap-weighted progress remains approximately
72 percent.

Targeted Lean `4.34.0-rc2` source checks and individual module builds passed
for exactly these changed Lean files.  The local axiom audit checked ten
declarations across the three files and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The current `MMNNTrain` source count is
119,690 lines; the end-to-end estimate remains 164,974--193,974 lines.

## Centered target-test width calibration

`InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailWidthCalibration.lean`
turns the explicit width-linear exponent into an actual selector.  For every
positive centered-tail budget, it chooses a nonzero width at which the
four-entry charge is strictly smaller than that budget, and immediately lifts
the result to the initialized centered-tail event.  The proof reuses
Mathlib's exponential limit at infinity and the already verified exact
variance identity; it does not introduce an artificial logarithmic bound.

This is deliberately an isolated calibration.  It does not yet synchronize
that width with the profile/mesh selector, rank charge, Cauchy failures, or a
positive residual-shell lower bound.  Those compatibility and stopped-path
obligations remain the real gap to the main theorem.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its two declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 119,767 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Common profile/rank/centered-tail calibration

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandJointTailCalibration.lean`
chooses one common width, rank, relative-band scale, and profile tolerance.
At that same width, the relative-band profile mesh deviation, the unmeshed
rank charge, and the explicit four-entry centered target-test charge are all
strictly below independently supplied positive budgets.  The proof intersects
the two exponential eventualities before selecting width, so it does not make
the invalid inference that separately selected widths are compatible.

The unresolved coupling is now precise: the subsequently selected compactified
mesh has a grid-squared rank multiplier, while the mesh resolution itself
depends on the selected width/rank/profile data.  This module does not control
that multiplier, make the full Cauchy/residual ledger subunit, realize the
residual shell, or prove stopped-path transport.  The main theorem is still
unproved; roadmap-weighted progress is approximately 73 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 119,911 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Joint two-target pre-grid mesh calibration

`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeBandJointMeshCalibration.lean`
feeds the common profile/rank/centered-tail selector into the existing
hidden-energy mesh selector.  It returns one width, rank, compactified mesh,
relative-band scale, profile tolerance, and positive failure budget satisfying
the literal two-target mesh budget, the unmeshed rank budget, and the centered
Hoeffding budget at once.  The proof chooses the profile budget after dividing
the mesh allowance by twice the squared target envelope, so the required
strict mesh slack is obtained without a new estimate.

The compactified grid multiplier is intentionally still present: this result
only bounds the rank charge before multiplication by `(N + 1)^2`.  Establishing
that the mesh-selected `N` and rank choice make the multiplied charge small is
the unresolved finite-tail compatibility lemma.  Cauchy/residual probability
closure and stopped dynamics are separate outstanding gaps.  Roadmap-weighted
progress remains approximately 73 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 119,982 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Polynomially weighted relative-band rank decay

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandPolynomialDecay.lean`
exports the relative-band universal Chernoff charge as an exact sum of two
geometric sequences.  It then reuses Mathlib's theorem that a polynomial times
a geometric sequence of absolute value below one tends to zero.  Thus every
fixed polynomial rank factor is dominated by the rank Chernoff decay.

This is the analytic half of the remaining grid compatibility route.  It does
not bound the mesh-selected resolution by a polynomial in rank (nor calibrate
the accompanying width/profile tail), so it does not yet bound the actual
grid-squared charge.  The main theorem remains unproved and the
roadmap-weighted estimate remains approximately 73 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its two declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 120,071 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Explicit compactified mesh resolution

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMeshExplicitResolution.lean`
replaces the opaque existential mesh resolution by a concrete ceiling choice.
It proves positivity, an explicit upper bound for that resolution, and the
full mesh-excess inequality whenever the exponential energy term has already
spent at most half the supplied budget.  The remaining inverse-resolution
term is bounded algebraically using the ceiling inequality.

Together with polynomial rank-charge decay, this supplies the two elementary
ingredients for a diagonal grid/rank calibration.  What remains is the
nontrivial synchronized choice of width, rank, and energy cutoff that makes
the explicit resolution polynomial while controlling both exponential terms.
No full probability or stopped-dynamics theorem follows yet; the
roadmap-weighted estimate remains approximately 73 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its five declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 120,174 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Reusable polynomial--exponential width decay

`PolynomialExponentialNatDecay.lean` packages the standard asymptotic fact
needed by the diagonal calibration: for every positive rate, a fixed power of
the natural width times `exp (-rate * width)` tends to zero.  Its proof is a
direct scaling of Mathlib's existing `x^k exp(-x)` limit, not a new analytic
estimate.

The lemma will be used for the diagonal energy, profile, and centered-tail
charges once their common width/rank choice is assembled.  It does not itself
select parameters or establish a probability bound; roadmap-weighted progress
remains approximately 73 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 120,211 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Diagonal width-rank-cutoff mesh calibration

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMesh.lean` now
sets width, hidden rank, and energy cutoff equal to one common parameter.  On
this diagonal, it proves that the mesh coefficient is exactly quadratic, the
energy charge tends to zero, and every positive mesh budget has a positive
ceiling-selected resolution with the stated quadratic bound and strict mesh
excess bound.

This is a constructive diagonal route rather than an incompatible collection
of existential selectors.  The remaining work is to combine its polynomial
grid bound with both the rank-geometric and profile/centered exponential
charges in one quantified tail theorem.  No such full tail, residual shell,
or stopped-trajectory conclusion is claimed; roadmap-weighted progress
remains approximately 74 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its three declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 120,285 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Diagonal grid-squared rank-charge decay

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRankDecay.lean`
now closes the previously exposed rank-grid compatibility subproblem.  Along
the single diagonal choice of width, hidden rank, and energy cutoff, its
explicit ceiling-selected compactified mesh has quadratic cardinality and the
square of that cardinality times the literal universal relative-band Chernoff
charge tends to zero.  The proof combines the quadratic mesh calculation with
the existing fourth-power geometric-decay theorem; it does not introduce a
new asymptotic axiom or an opaque selector.

This does not establish the full initialization good event.  In particular,
the grid-multiplied profile and centered charges, Cauchy/residual tail,
residual-shell realization, and stopped-dynamics transfer still need one
compatible calibration.  The final theorem remains unproved; the
roadmap-weighted estimate is approximately 74 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 120,370 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Common diagonal initialization failure ledger

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRankDecay.lean`
now exports a reusable transfer from fourth-power decay to the literal square
of the diagonal compactified mesh.  The companion profile and centered modules
apply that transfer to the profile Hoeffding and simultaneous two-target
Hoeffding charges.  The resulting
`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRelativeBandTailDecay.lean`
then adds the existing all-hidden-row energy charge and selects one common
large diagonal parameter making the complete displayed ledger smaller than any
positive failure budget.

This removes the previously open grid-multiplier incompatibility for these
three finite-tail terms.  It remains a conditional initialization calibration:
the determinant-margin choices, Cauchy/residual events, residual-shell
realization, and moving-residual stopped-dynamics coercivity are still absent.
The final theorem is unproved; roadmap-weighted progress is approximately 75
percent.

Targeted Lean `4.34.0-rc2` source checks and the terminal individual module
build passed.  The local audits covered nine declarations across the four
changed modules and found only `propext`, `Classical.choice`, and
`Quot.sound`.  The current `MMNNTrain` source count is 120,674 lines; the
end-to-end estimate remains 164,974--193,974 lines.

## Diagonal mesh-to-Cauchy failure calibration

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalActualTailCalibration.lean`
converts the grid-weighted diagonal limit into the exact hidden-energy failure
expression used by the Cauchy determinant probability theorem.  Its reusable
pointwise transfer accounts for the ungridded centered charge without losing
the common width/rank selection.

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailCalibration.lean`
then makes the profile scale, relative-band tolerance, mesh resolution, and
row-energy budget compatible at that same diagonal.  It exports both the
literal profile-plus-mesh deterministic inequality and an arbitrarily small
literal relative-band hidden-energy failure charge.  This closes the
initialization-tail interface to the existing Cauchy determinant theorem.

The Cauchy certificate/margin, positive residual-shell realization, and
moving-residual stopped-dynamics coercivity remain open, so the final theorem
is still unproved.  Roadmap-weighted progress is approximately 76 percent.

Targeted Lean `4.34.0-rc2` source checks and the terminal individual module
build passed.  Local audits checked three declarations across the two changed
modules and found only `propext`, `Classical.choice`, and `Quot.sound`.  The
current `MMNNTrain` source count is 121,109 lines; the end-to-end estimate
remains 164,974--193,974 lines.

## Actual diagonal population-reference tail

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalPopulationReferenceTail.lean`
uses the common mesh/tail calibration to prove a literal probability bound for
the bounded two-target population-reference bad event.  The statement exports
the same deterministic relative-band mesh inequality, so it can feed the
existing determinant-tail and Cauchy interfaces without reconstructing a
separate probabilistic ledger.

This closes the abstract-charge-to-event transition.  A compatible positive
determinant margin, Cauchy certificate, residual shell, and moving-residual
stopped-dynamics argument remain necessary; the final theorem is unproved.
Roadmap-weighted progress is approximately 77 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 121,183 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Calibrated-budget Cauchy handoff

`InitializationCauchyRelativeBandHiddenEnergyFailureBudget.lean` converts any
strict bound on the literal calibrated hidden-energy relative-band failure
into the corresponding Cauchy direct-Taylor determinant-event lower bound.
It is a conditional connector: the complex-disk Cauchy certificate and its
margin remain explicit inputs, rather than being inadvertently treated as
proved by the tail calibration.

This makes the selected diagonal probability budget usable by the Cauchy
interface but does not close the analytic or stopped-dynamics gaps.  The final
theorem remains unproved; roadmap-weighted progress remains approximately 77
percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 121,247 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Direct diagonal Cauchy handoff

`InitializationCauchyDiagonalRelativeBandHandoff.lean` translates a selected
diagonal `(t,t)` tail package to the Cauchy theorem's `(2+m,1+s)` indices,
internally using `m = t - 2` and `s = t - 1`.  A supplied complex-disk
certificate now receives the calibrated tail budget directly and yields the
corresponding direct-Taylor determinant-event probability lower bound.

This removes a finite wiring issue, not an analytic assumption: the Cauchy
certificate, residual shell, and stopped-dynamics globalization remain open.
The final theorem is unproved; roadmap-weighted progress remains approximately
77 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 121,328 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Logarithmic-degree diagonal Cauchy certificate

`InitializationCauchyDiagonalRelativeBandLogDegree.lean` replaces the
fixed-parameter Cauchy certificate premise with the project's existing named
logarithmic degree.  Thus a positive requested direct-Taylor tolerance now
produces the calibrated diagonal determinant-event lower bound outright.

The outstanding issue is no longer certificate existence: it is choosing a
positive determinant margin compatible with the selected tolerances, then
realizing the residual shell and global stopped dynamics.  The final theorem
is unproved; roadmap-weighted progress is approximately 78 percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 121,398 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Fixed-width diagonal positive-margin branch

`InitializationCauchyDiagonalPositiveReferenceCalibration.lean` directly
exports the existing positive direct-Taylor determinant threshold and raw-PL
coefficient at any fixed diagonal width `t ≥ 5` under positive centered target
energy.  This removes another index-level interface obstacle.

It also identifies the real remaining issue: these fixed-width tolerances are
not yet uniformly compatible with the width later selected by the tail
probability calibration.  No such global margin is claimed; the final theorem
remains unproved and roadmap-weighted progress remains approximately 78
percent.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 121,442 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Cauchy degree and actual source-covariance interfaces

`RowEnergyCauchyLogDegreeResidual.lean` removes the separate factored
Cauchy-residual hypothesis from the existing row-energy initialization
handoffs at their named logarithmic degree.  The associated covariance and PL
wrappers remain conditional on the same unresolved high-sector lower form.

`InitializationActualTargetGramCovariance.lean` identifies the literal
bounded two-target initialization Gram entry with the actual initialized
source-output covariance bilinear form.  This creates the finite bridge needed
for the economical raw determinant-tail route, but it neither supplies that
tail nor converts a raw lower bound into high-sector coercivity.

Only these four modules were checked with Lean `v4.34.0-rc2`: direct source
checks, module builds, and a five-declaration axiom audit all passed.  The
audit reported only `propext`, `Classical.choice`, and `Quot.sound`.

## Cauchy covariance-to-determinant transfer

`InitializationActualTargetGramErrorTransfer.lean` turns the exact Cauchy
source-map error into four raw direct-Taylor target-Gram entry errors relative
to the literal actual Gram.  The loss is precisely
`(2 * delta + delta^2) * ||basis_i|| * ||basis_j||`.

`InitializationActualTargetGramDeterminantTransfer.lean` feeds those entries
to the existing real `2 x 2` determinant stability theorem.  It gives a raw
determinant lower bound from an actual-Gram reference approximation and the
same source error, but deliberately contains no probability conclusion and no
high-sector lower-form claim.

Targeted Lean `v4.34.0-rc2` source checks, module builds, and a four-
declaration axiom audit passed for both modules; only `propext`,
`Classical.choice`, and `Quot.sound` occurred.  The then-current `MMNNTrain`
source count was 117,940 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Cauchy--actual-reference determinant ledger

`InitializationCauchyActualReferenceDeterminantEvent.lean` combines the
row-energy Cauchy source event with the complement of the bounded actual
target-Gram reference bad event and proves membership in the literal raw
direct-Taylor determinant event.

`InitializationCauchyActualReferenceDeterminantProbability.lean` gives the
matching real-measure ledger: any lower bound for the Cauchy event and upper
bound for the actual-reference bad event yield their difference as a lower
bound for the raw determinant event.  It is an honest two-charge interface;
positive reference determinant, scalar calibration, high-sector coercivity,
and stopped-path control remain unproved.

Both new modules passed targeted Lean `v4.34.0-rc2` source checks and builds.
Their three audited declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.  The current `MMNNTrain` source count is 118,096 lines; the
end-to-end estimate remains 164,974--193,974 lines.

## Positive-reference Cauchy determinant ledger

`InitializationCauchyPositiveReferenceDeterminantProbability.lean` uses the
already formalized two-row near-identity witness to discharge strict positivity
of the population reference whenever the centered target energy is positive.
It selects half that determinant in the Cauchy--actual-reference probability
ledger, at widths `2 + m` and ranks `1 + s`.

The result remains qualitative: it does not bound the determinant away from
zero numerically, prove that the combined approximation error preserves the
half-determinant threshold, or address high-sector coercivity and the stopped
path.  Verification was deferred until after the implementation batch, as
requested.

`InitializationCauchyPositiveReferenceDeterminantExplicitProbability.lean`
also composes the pre-existing Cauchy and actual-reference finite tails, so
the combined raw determinant event has one literal two-charge lower bound.
It does not make its displayed lower bound positive or its determinant
threshold useful.

Targeted Lean `4.34.0-rc2` source checks and module builds passed for exactly
these two new modules.  A narrow audit checked four declarations and found
only `propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 118,252 lines; the end-to-end estimate remains 164,974--193,974
lines.

## Raw Cauchy determinant-to-PL bridge

`InitializationCauchyActualReferenceRawPL.lean` converts the Cauchy/reference
raw determinant event to the initial population-gradient PL inequality using
the finite uncut direct-Taylor compression and its existing deterministic trace
bound.  This avoids any high-sector coercivity premise.

It retains the genuine remaining requirements: positivity of the transferred
threshold and coefficient, a relative target-residual estimate, and a
stopped-path extension of that estimate.

`InitializationCauchyPositiveReferenceRawPL.lean` also removes the separate
reference-determinant input at widths `2 + m` and ranks `1 + s` under positive
centered target energy.

Targeted Lean `4.34.0-rc2` source checks and module builds passed for exactly
these two new modules.  A narrow audit checked two declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 118,411 lines; the end-to-end estimate remains 164,974--193,974
lines.

## Named raw-PL scalar budgets

`InitializationCauchyActualReferenceRawPLCalibration.lean` records the exact
determinant-transfer loss and normalized raw PL coefficient.  Strict loss
below the baseline proves threshold positivity; one displayed scaled budget
proves coefficient positivity.  Parameter selection compatible with useful
tail charges remains an analytic task.

Targeted Lean `4.34.0-rc2` source checking and the module build passed for
this new module.  A narrow audit checked five declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 118,493 lines; the end-to-end estimate remains 164,974--193,974
lines.

## Qualitative small raw-PL tolerance

`InitializationCauchyActualReferenceRawPLSmallTolerance.lean` proves the
scalar compatibility selector: a positive raw-determinant baseline admits a
strictly positive Cauchy tolerance such that the exact determinant loss stays
below the baseline and the exact raw-PL coefficient budget is strict.  The
proof uses continuity at zero and keeps reference tolerance equal to zero.

It therefore does not supply a useful tail parameter, a relative-residual
event, or any stopped-trajectory control.  Its targeted Lean `4.34.0-rc2`
source check and module build passed; the local audit checked its sole
declaration and reported only `propext`, `Classical.choice`, and `Quot.sound`.
The current `MMNNTrain` source count is 118,589 lines; the end-to-end estimate
remains 164,974--193,974 lines.

## Positive-reference raw-PL calibration

`InitializationCauchyPositiveReferenceRawPLCalibration.lean` combines the
small-tolerance selector with the two-row near-identity reference witness.
For every positive centered target energy at width `2 + m` and rank `1 + s`,
it selects a positive Cauchy tolerance with strictly positive half-reference
determinant threshold and normalized raw-PL coefficient.

The reference tolerance is still zero, so the result does not establish a
useful concentration probability, residual event, or stopped-path estimate.
Its targeted Lean `4.34.0-rc2` source check and module build passed; the local
audit checked its sole declaration and found only `propext`, `Classical.choice`,
and `Quot.sound`. The current `MMNNTrain` source count is 118,637 lines; the
end-to-end estimate remains 164,974--193,974 lines.

## Raw Cauchy residual-shell probability ledger

`MeasureRealIntersectionLowerBound.lean` proves the real-probability
two-good-event union bound. `InitializationCauchyRawJointProbability.lean`
uses it to combine any projected-high residual shell and raw direct-Taylor
determinant lower bounds without an independence assumption. Its explicit
companion inserts the existing Cauchy row-energy and actual-reference tail,
giving the shell lower bound minus precisely those two charges.

This joins the initial residual and raw-determinant branches but does not make
the displayed lower bound positive. In particular, the explicit tail permits
positive reference tolerance while the current raw-PL scalar selector fixes
that tolerance to zero. Compatible numerical calibration and stopped-path
transport remain open. Source checks and individual Lean `4.34.0-rc2` module
builds passed for all three files; their three declarations audit to only
`propext`, `Classical.choice`, and `Quot.sound`. The current source count is
118,790 lines; the end-to-end estimate remains 164,974--193,974 lines.

## Initial PL on the raw joint event

`InitializationRawJointPL.lean` consumes the residual-shell/determinant
intersection directly. The shell gives initial target-relative residual
control and the raw event gives the logarithmic-degree determinant certificate;
the pre-existing full-entry source-error bound then gives the initial
population-gradient PL inequality.

The theorem retains its explicit coefficient and shell-budget assumptions and
is strictly initial-time: it neither calibrates those assumptions against the
explicit tail nor transports the relative-residual bound along stopped GD. Its
targeted Lean `4.34.0-rc2` source check and module build passed; its sole
declaration audited to `propext`, `Classical.choice`, and `Quot.sound`. The
current source count is 118,859 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Positive two-tolerance raw-PL calibration

`InitializationCauchyRawPLPositiveReferenceTolerance.lean` shows strict
scalar budgets persist from zero to a positive reference tolerance.
`InitializationCauchyRawPLTwoTolerance.lean` combines this with the positive
Cauchy-tolerance selector, and the positive-reference specialization then
uses the two-row witness. For positive centered target energy at width `2 + m`
and rank `1 + s`, Lean selects positive Cauchy and reference tolerances with
strictly positive raw determinant threshold and normalized raw-PL coefficient.

Thus the scalar route is compatible with a nonzero reference tail tolerance.
The tail-tolerance companion splits it into equal positive `epsilon` and
`rho`, preserving both strict margins at `epsilon + rho`. Proving its
finite-tail inequalities at this scale, making the total charge useful, and
stopped-path transport all remain open.
Targeted Lean `4.34.0-rc2` source checks and individual module builds passed
for all four files; their four declarations audit to only `propext`,
`Classical.choice`, and `Quot.sound`. The current source count is 119,054
lines; the end-to-end estimate remains 164,974--193,974 lines.

## Positive raw-PL relative-error selector

`RawPLPositiveRelativeError.lean` proves that every positive normalized raw
coefficient admits a positive relative-residual tolerance below one with a
strictly positive final PL factor. The proof selects a small positive error by
continuity at zero.

It does not establish the selected residual event at initialization or along
the stopped trajectory. Its targeted Lean `4.34.0-rc2` source check and module
build passed; its sole declaration audits to `propext`, `Classical.choice`,
and `Quot.sound`. The current source count is 119,109 lines; the end-to-end
estimate remains 164,974--193,974 lines.

## Complete positive raw initial-PL scalar calibration

`InitializationCauchyPositiveReferenceRawPLFullCalibration.lean` composes the
positive Cauchy tolerance, positive tail split, and positive relative-error
selectors. For positive centered target energy it selects all four positive
parameters, with relative error below one and a strictly positive final raw
initial-PL factor.

This closes scalar selection only. The selected tail/residual events still
need analytic probability estimates and their stopped-path transport remains
unproved. Its targeted Lean `4.34.0-rc2` source check and module build passed;
its sole declaration audits to `propext`, `Classical.choice`, and `Quot.sound`.
The current source count is 119,145 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Common constant-mode entry-event probability ledger

`InitializationConstantModeEntryEvent.lean` names the common accepted event:
full entry together with the complement of the raw constant-covariance bad
event.  Its membership theorem immediately supplies the exact initialized
post-entry capture-or-PL alternative.  The companion
`InitializationConstantModeEntryProbability.lean` combines the calibrated
full-entry lower bound and the raw covariance/source-output tail using
real-measure subadditivity.  No independent-event assertion is used: the
result charges precisely full-entry Gaussian failure, the scalar
compactified-grid/Hoeffding term, and the complement of the sharp off-target
source-output event.

This establishes an exact probability ledger but no numerical tail for that
source-output event, no subunit total charge, no scalar/step calibration, and
no positive-time stopped-GD control.  Targeted Lean `4.34.0-rc2` source checks
and module builds passed for both modules.  Narrow axiom audits checked three
declarations and found only `propext`, `Classical.choice`, and `Quot.sound`.

## Calibrated constant-mode first-hitting interface

`InitializationConstantModeEntryTailCertificate.lean` packages a selected
constant-mode entry ledger as the existing initialized first-hitting
certificate.  Its native `ENNReal` failure is exactly the full-entry,
scalar grid/Hoeffding, and off-target source-output charge.
`InitializationConstantModeEntryHitting.lean` applies the generic
certificate-to-paper-horizon theorem to the actual initialized run.

The interface requires the probability ledger, first-kick margin and
normalization, and later stopped-trajectory tail for one common selected
`lambda`.  The present selector only proves that some positive `lambda`
exists; proving it is compatible with the first-kick calibration remains
open.  The source-output tail rate, subunit budget, and positive-time
stopped-GD estimates also remain open.  Targeted Lean `4.34.0-rc2` source
checks and module builds passed for both modules; narrow axiom audits checked
four declarations and found only `propext`, `Classical.choice`, and
`Quot.sound`.

## Constant-mode raw-residual event ledger

`InitializationConstantModeRawResidualEvents.lean` formally separates the
rank-one constant-mode handoff into its two literal failures: insufficient
scalar covariance in `oneL2`, or relative residual error from `a * oneL2`.
Outside both events, the prior positive-relative theorem yields the desired
positive homogeneous raw covariance form.

`InitializationConstantModeRawResidualTail.lean` transfers the selected
positive scalar tail through this union.  Its probability upper bound is the
existing compactified-grid plus one centered-Hoeffding charge, followed by
the measure of the named relative-residual bad event.  It establishes no
probability estimate for that final event, no subunit budget, and no moving
or stopped-path covariance claim; those are still necessary for the
unconditional first-hitting theorem.

Targeted Lean `4.34.0-rc2` source checks and module builds passed for both
new files.  The narrow axiom audit covered their four declarations and found
only `propext`, `Classical.choice`, and `Quot.sound`.

`InitializationConstantModeRawResidualProbability.lean` also exports the
same ledger as a lower bound for the complement of the raw covariance bad
event.  Its lower probability is exactly one minus the scalar-tail charge and
the named relative-residual charge; the result deliberately may be vacuous
until those charges are quantitatively controlled.  The targeted source
check, module build, and one-declaration axiom audit passed under Lean
`4.34.0-rc2`, with only `propext`, `Classical.choice`, and `Quot.sound`.

`InitializationConstantModeProjectedResidual.lean` replaces the externally
fixed scalar in the deterministic residual handoff with the actual residual's
constant-mode Hilbert projection.  Its containment shows that raw covariance
failure entails either scalar covariance failure or a large orthogonal
residual component relative to that canonical projection.  No estimate for
the projected-residual event, target-projection identification, subunit
budget, or stopped-path conclusion is claimed.  The targeted source check,
module build, and three-declaration audit passed under Lean `4.34.0-rc2`
using only `propext`, `Classical.choice`, and `Quot.sound`.

`TargetConstantModeProjection.lean` now proves the necessary constant-target
identification: zero centered energy makes the target space exactly the span
of `oneL2`, and its orthogonal projection is the literal Hilbert
constant-mode projection.  The companion
`InitializationConstantModeTargetProjection.lean` transfers the existing
target-projection residual estimate to the canonical constant-mode estimate
when `epsilon <= (lambda / 4) * (1 - epsilon)`.  Consequently a future
constant-target target-projection probability bound can enter the rank-one
covariance ledger directly.  Neither that bound, a subunit budget, moving
covariance, nor stopped-GD stability is supplied here.  Targeted source
checks, the dependent build, and audits of all five declarations passed under
Lean `4.34.0-rc2` with only standard axioms.

`InitializationConstantModeTargetProjectionEvent.lean` fixes the compatible
target-projection tolerance as `lambda / (4 + lambda)` and proves raw
covariance failure lies in the union of the scalar covariance failure and the
complement of that standard target-projection event.  The tail companion
combines the union with the selected positive scalar covariance tail.  Hence
the constant branch now charges its raw covariance failure by the existing
one-coordinate scalar charge plus precisely the established target-projection
failure event.  It does not estimate that event, prove a subunit budget, or
address moving covariance or stopped dynamics.  Targeted source checks,
module builds, and four-declaration axiom audits passed under Lean `4.34.0-rc2`
using only standard axioms.

`InitializationConstantModeSourceOutputTail.lean` replaces the remaining
target-projection failure charge by the exact off-target component of the
standardized source-output field, using the existing equality rather than a
lossy whole-field implication.  Its good-event companion exports the matching
raw-covariance complement lower bound.  This identifies, but does not bound,
the sole remaining source-field failure probability; no subunit charge,
moving covariance estimate, or stopped-dynamics result is added.  Targeted
source checks, module builds, and two one-declaration axiom audits passed under
Lean `4.34.0-rc2` using only standard axioms.

`InitializationConstantModeFirstKickCaptureOrPL.lean` now turns the
complement of the raw constant covariance bad event into the literal
first-kick capture-or-PL alternative on full entry, after the explicit
feature-motion and residual-motion scalar budgets are paid.  Its companion
reindexes this alternative to time zero of the exact initialized post-entry
run.  It does not make the intersected good event likely, calibrate the
remaining scalar margin, or establish any later stopped trajectory estimate.
Targeted source checks, module builds, and five-declaration axiom audits passed
under Lean `4.34.0-rc2` using only standard axioms.

## Scalar constant-mode covariance lower tail

`InitializationConstantModeDirectTail.lean` gives a shorter literal route
for the constant output direction. It identifies the zeroth five-test
coordinate with the initialized constant covariance already supplied by
`InitializationConstantModeCovariance.lean`. Avoiding the compactified
Gaussian-chord low-tail event lower-bounds its fiber mean by
`n * (highTailLevel - meshExcess)`, and a single centered zeroth-coordinate
deviation transfers that lower bound to the actual covariance.

The resulting real lower-tail estimate has the existing compactified-chord
charge plus one centered Hoeffding exponential; it does not pay the former
five-by-five, fifty-charge union. It remains a conditional interface in the
substantive sense: no parameter selection proves a positive level or a
subunit failure charge, and no moving-covariance or stopped-GD conclusion is
claimed.

Only this module was source-checked and target-built with Lean `4.34.0-rc2`:

```text
lake env lean MMNNTrain/InitializationConstantModeDirectTail.lean
lake build MMNNTrain.InitializationConstantModeDirectTail
```

Its local axiom audit checked four declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`; no full-project build was run.

## Constant-mode raw-residual covariance handoff

`InitializationConstantModeRawResidual.lean` turns the width-scaled scalar
constant covariance lower bound into the homogeneous raw-residual form used
by the existing first-kick transport. For a residual relatively close to
`a • oneL2`, it proves
`kappa * ||residual||^2 <= <C residual, residual>` from the scalar lower
level `lambda` and the explicit sufficient scalar condition
`kappa * (1 + epsilon)^2 <= lambda - 2 * epsilon`.

This is only the rank-one deterministic geometry. The required relative
initialized output-field estimate, positivity calibration, joint probability
ledger, and every later stopped-path estimate remain open.

Only this module was source-checked and target-built with Lean `4.34.0-rc2`:

```text
lake env lean MMNNTrain/InitializationConstantModeRawResidual.lean
lake build MMNNTrain.InitializationConstantModeRawResidual
```

Its local axiom audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`; no full-project build was run.

`InitializationConstantModeRawResidualCalibration.lean` chooses the
coefficient rather than asking callers to provide it: when
`lambda - 2 * epsilon >= 0`, it is exactly
`(lambda - 2 * epsilon) / (1 + epsilon)^2`. The source check, target build,
and narrow audit of its sole declaration passed under Lean `4.34.0-rc2`, again
using only `propext`, `Classical.choice`, and `Quot.sound`.

`InitializationConstantModeDirectTailPositiveLevel.lean` now selects a
nonnegative row-energy cutoff and positive mesh at which the direct
Gaussian-chord level minus its mesh excess is strictly positive. Taking half
of that level gives a positive centered-entry allowance and positive
covariance coefficient with their exact width-scaled relation. The module
was source-checked and target-built under Lean `4.34.0-rc2`; its audit checked
two declarations and found only `propext`, `Classical.choice`, and
`Quot.sound`. This is not a subunit-probability calibration.

`InitializationConstantModePositiveTail.lean` composes that selector with
the direct scalar lower-tail result. It returns a strictly positive coefficient
`lambda` and an exact bound for the event
`n * <C_z oneL2, oneL2> < n * lambda`, with the compactified-grid charge plus
one centered Hoeffding exponential. Source check, target build, and the audit
of its sole declaration passed under Lean `4.34.0-rc2`; no subunit estimate or
raw-residual/trajectory claim follows.

`InitializationConstantModeRawResidualPositive.lean` fixes the remaining
rank-one scalar split: a positive floor `lambda` and relative residual error
at most `lambda / 4` give the positive coefficient
`(lambda / 2) / (1 + lambda / 4)^2`. Its source check, target build, and
three-declaration audit passed under Lean `4.34.0-rc2`; the relative residual
event and its probability are still assumptions, not proved facts.

## Two-target relative-band deterministic-reference tail

`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceTail.lean`
specializes the already verified rank-calibrated relative-band compactified
Gaussian-chord tail to the actual bounded constant/centered-target test pair.
It reuses the existing source-integral transfer and global four-entry row
Hoeffding tail, so its new mean charge is

```text
(N + 1)^2 * relativeBandReferenceTailRankCharge
  + 2 * r * n * exp (-3 * tau / 2).
```

`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceDeterminantTail.lean`
then reuses the standard two-by-two determinant-stability lemma to export the
same charge for the determinant lower event.  This removes the proved
high-charge obstruction of the prior absolute-tail route: at fixed relative
tolerance, the Chernoff summand is rank-decaying.  It does not supply the
still-required target-specific positive reference determinant, its numerical
floor, a compatible mesh/energy/rank calibration, a direct-Taylor comparison,
or stopped-GD estimates.

Targeted Lean `4.34.0-rc2` source checks and module builds passed for the
edited PSD bridge and all three new modules.  The narrow audit of the five
public end-to-end declarations reported only `propext`, `Classical.choice`,
and `Quot.sound`; no full-project build was run.

`InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePositive.lean`
also exposes the exact positivity bridge needed by that determinant tail.  A
positive-measure set of fixed common environments whose two-by-two fiber-mean
Gram has positive determinant forces the deterministic target reference to be
positive definite, hence gives its positive determinant.  It reuses the
already proved integrability, Fubini quadratic-form identity, and PSD of each
fixed-environment mean.  The remaining analytic witness is target-specific:
for a nonconstant target, construct a supported common environment where the
Gaussian-chord fiber-mean determinant is positive.  This requires an actual
strict-positivity or separation argument for that kernel; merely naming two
features does not establish the needed determinant.

`InitializationOuterFeatureMatrixFiberTargetBasisTestPositiveRelativeReferenceDeterminantTail.lean`
now consumes that positive-mean witness directly: it selects half the proved
positive reference determinant as the lower floor in the relative-band
determinant event.  Thus no second margin hypothesis is needed after the
witness.  Its targeted Lean `4.34.0-rc2` source check, module build, and
narrow axiom audit passed with only `propext`, `Classical.choice`, and
`Quot.sound`.

## Continuity of the two-target fixed-fiber mean

`InitializationOuterFeatureMatrixFiberTargetBasisTestMeanContinuity.lean`
proves joint continuity of the hidden coordinate and Gaussian-chord kernel,
then uses Mathlib's compact parametric-integral theorem twice to make every
bounded two-target fiber-mean entry continuous in the common environment.
It exports the induced continuity of the full two-by-two mean matrix and of
its determinant.  Thus, once a concrete environment with positive determinant
is constructed, its positivity persists on an open neighbourhood.

This is only the topological half of the witness lift: the explicit
target-specific positive configuration remains open.  It makes no such claim
and does not affect the independent direct-Taylor or stopped-dynamics gaps.

The new module's targeted Lean `4.34.0-rc2` source check and module build
passed.  Its narrow audit of the three public declarations found only
`propext`, `Classical.choice`, and `Quot.sound`; no full-project build ran.

`InitializationOuterFeatureMatrixFiberTargetBasisTestMeanWitness.lean` now
completes the support half economically.  It composes that determinant
continuity with the continuous common-environment projection and the existing
finite-product support theorem.  Hence one raw initialization with interior
frequency, phase, and outer-bias coordinates and positive fixed-mean
determinant gives a positive-measure determinant event, then strict positivity
of the deterministic population reference.  Gaussian coordinates need no
extra conditions because their support is already all of `ℝ`.

The remaining analytic claim is precisely construction of that one interior
raw initialization for each nonconstant target; the module does not produce
it or a numerical determinant floor.  Its targeted source check, module build,
and audit of six declarations passed under Lean `4.34.0-rc2`, with only
`propext`, `Classical.choice`, and `Quot.sound`.  No full-project build ran.

## Raw two-row target-reference route

The fixed-fiber-mean route above would require a target-specific strict
positive-definiteness argument for the Gaussian-chord kernel. The new raw
route avoids that analytic detour. It is valid on the nonconstant branch
`0 < centeredTargetL2Energy`; the constant-target branch still needs its own
output-bias treatment.

`TargetCenteredEnergyCoefficient.lean` now proves the converse coefficient
selection: positive centered energy yields a nonzero positive-frequency
cosine or sine coefficient. `TargetCenteredFourierCorrelation.lean` converts
that coefficient into a nonzero centered-target Fourier correlation and gives
the explicit near-identity correlation error bound. It also proves that the
centered representative has zero normalized mean. Consequently, an explicitly
small-enough near-identity scale preserves the selected nonzero correlation.
The same module now supplies that scale constructively by a scalar radius
argument, rather than leaving an existential smallness condition.

`InitializationNearIdentityTwoRowWidthWitness.lean` defines the corresponding
raw sample at every width `2 + m` and rank `1 + s`: row zero is exactly the
constant feature, row one is the selected near-identity sine or cosine mode,
and all extra rows and hidden coordinates vanish. Its compact frequency,
phase, and outer-bias coordinates are interior, so the exact product law
supports every scale in `(0, 1)`.

The reference bridge is now entirely literal.
`InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceActualWitness.lean`
identifies the deterministic two-target reference with the initialization-law
mean of the actual bounded raw Gram and proves that a positive-measure raw
determinant event makes the reference positive definite. The companion raw
witness module proves continuity, openness, and the support lift, exporting
`det_targetBasisTestPopulationReference_pos_of_interior_rawTargetGram`.
Finally, the existing rank-decaying relative determinant tail now accepts an
arbitrary positive deterministic reference determinant, rather than only the
older fixed-mean witness interface.

`InitializationNearIdentityTwoRowTargetBasisTestWitness.lean` now closes the
finite algebra. It identifies each literal initialized row coefficient with
its decoded source integral, factors the raw Gram as a two-column minor times
its transpose, and uses the constant/centered triangular minor to show a
positive determinant from either nonzero selected near-identity correlation.
It then invokes the existing compact-support and raw-reference bridge. Its
final energy theorem selects the frequency and a positive `epsilon < 1`, so
positive centered target energy yields strict deterministic reference
positivity at every width `2 + m` and rank `1 + s`.

What remains in this subpath is a separate numerical determinant margin if a
quantitative tail calibration is needed. The direct-Taylor comparison,
compatible tail calibration, and stopped-GD closure remain open; the
constant-target branch still requires an output-bias argument.

Targeted Lean `4.34.0-rc2` source checks and a multi-target build passed for
the six edited/new modules only. The narrow audit of their six end-to-end
declarations reported only `propext`, `Classical.choice`, and `Quot.sound`.
No full-project build ran.

The present two-file closure was also source-checked and target-built only:
`TargetCenteredFourierCorrelation.lean` and
`InitializationNearIdentityTwoRowTargetBasisTestWitness.lean`. Its audit of
the centered-mean identity, raw coefficient identity, Gram factorization, raw
determinant positivity, and both reference-positivity interfaces likewise
reported only `propext`, `Classical.choice`, and `Quot.sound`. No full-project
build ran.

## Direct-Taylor global random-center tail milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorTargetNormCap.lean` replaces
the supplied two-coordinate target cap by the explicit scalar
`max 1 (sqrt centeredTargetL2Energy)`.  The new
`InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEvent.lean`
defines a measurable common-environment event containing only unit inner
frequency support and the complement of the existing remaining-trainable
tail.  It deliberately excludes all outer phases and outer weights, so its
complement is exactly charged by the existing output-bias, hidden-bias, and
hidden-weight Gaussian union bound.

`InitializationOuterFeatureMatrixFiberDirectTaylorConditionalLaw.lean` then
makes the literal raw two-by-two direct-Taylor row sum minus its measurable
truncated fiber mean jointly measurable, identifies its product-row
conditional kernel, and proves the exact conditional law.  Combining this
with the event-restricted four-entry fiber tail gives
`InitializationOuterFeatureMatrixFiberDirectTaylorGlobalEnvironmentTail.lean`:
an initialized four-entry tail equal to the common-environment complement
charge plus the existing explicit `8 *` outer-weight/Hoeffding charge.

The center remains the random truncated fiber mean matrix.  Consequently this
is not a deterministic positive-reference or determinant lower-tail theorem,
and it does not prove the analytic certificate or the manuscript's main
first-hitting theorem.  The next actual analytic gap is a useful comparison
of that random mean with a deterministic positive two-by-two reference;
adaptive stopped-GD closure remains separate.

Only edited Lean modules were verified with Lean `4.34.0-rc2`; no full-project
build was run.  Source checks and module targets passed for the environment
event, event-tail bridge, conditional-law interface, and global tail.  The
local axiom audit covered 42 declarations across the six new modules and
reported only `propext`, `Classical.choice`, and `Quot.sound`.

## Direct-Taylor fixed-reference determinant ledger

`InitializationDirectTaylorCompressionTargetGramRandomMeanTail.lean` rewrites
the complete-row random-center tail for the literal initialized direct-Taylor
target Gram.  The new
`InitializationOuterFeatureMatrixFiberDirectTaylorRandomMeanReferenceBridge.lean`
then performs exactly one finite triangle splice: a raw-Gram entrywise failure
at radius `epsilon + eta` is contained in the union of the verified
random-center failure at `epsilon` and an explicit truncated-mean reference
failure at `eta`.

`InitializationOuterFeatureMatrixFiberDirectTaylorDeterminantReferenceBridge.lean`
uses that literal tail to charge the existing deterministic two-by-two
determinant lower event, and inserts the charge into the already compiled
high-residual-shell ledger.  This is finite bookkeeping only.  In particular,
it does not construct a deterministic reference, prove its positive
determinant, or estimate the stated truncated-mean reference event.  Those are
the remaining analytic initialization gap; adaptive stopped-GD closure and
the manuscript's first-hitting theorem remain independent open work.

Only the edited Lean targets were checked with Lean `4.34.0-rc2`; no
full-project build was run.  Source checks and module targets passed for all
three modules.  The local axiom audit covered 11 declarations and reported
only `propext`, `Classical.choice`, and `Quot.sound`.

## Canonical truncated direct-Taylor population reference

`InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedPopulationReference.lean`
now gives the deterministic two-by-two reference whose `(i,j)` entry is the
initialization-law integral of the literal outer-weight-truncated fiber mean.
It proves that this random mean is measurable and, under the explicitly
displayed joint-product integrability premise for one complete-row sum, that
the reference entry equals the expectation of the actual initialized row sum.
This is a real Fubini interface for the existing determinant ledger, rather
than another conditional tail wrapper.

The premise is not yet discharged from Gaussian estimates; the module proves
no positive semidefiniteness, strict determinant positivity, or quantitative
tail around the reference.  A separate audit also rules out asserting such a
positive determinant at an arbitrary fixed Taylor order: a nonzero
high-frequency target can be orthogonal to all finitely many Taylor moments.
The eventual argument must select the order from a target-specific
polynomial-separation witness.

The existing Gaussian-chord implementation cannot be cheaply specialized to
`centeredTargetL2Basis`: it is hard-wired to the five continuous bounded
trigonometric tests, while the target basis is an `Lp` family.  The next
reusable analytic API is a finite-family bounded measurable representative,
its conditional fiber mean/Gaussian-chord identity, and its population Fubini
identity.  Only then can the two-target transfer be a short specialization.

`TargetCenteredBasisRepresentative.lean` now discharges exactly the
representative prerequisite: it gives each of the two `Lp` basis coordinates a
named Borel representative, proves almost-everywhere agreement, and supplies
the uniform pointwise envelope
`1 + coefficientSum + |cosine 0|`.  It does not supply the still-missing
generic fiber-mean, Gaussian-chord, or population-Fubini theorem.

`InitializationOuterFeatureMatrixFiberRowSourceCoefficientBounded.lean`
now supplies the next reusable component: any two Borel tests with explicit
pointwise bounds satisfy the three-variable Fubini integrability premise, and
the two target representatives therefore have their exact one-row
Gaussian-chord covariance identity.  This is not yet a direct-Taylor row-mean
or deterministic population-reference identity; connecting the Taylor
correlations, assembling the finite row mean, and swapping the outer
population integral remain separate work.

`InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope.lean`
now also has the exact deterministic comparison from a direct-Taylor
correlation to the actual `L²` correlation of the same source function.  A
normalized-`L²` Taylor remainder `C` gives correlation error at most
`C * ‖g‖`; for an initialized outer sine feature, the existing factorial
derivative envelope supplies that `C`.  This is a row-local Hilbert-space
transfer only.  It neither identifies an actual correlation with the
pointwise sine-test integral, nor supplies its outer expectation,
concentration, positivity, or any stopped-GD statement.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualBridge.lean` composes
that Hilbert-space comparison with the selected target representatives.  It
identifies the actual correlation of each fiber row with its bounded
source-test coefficient and therefore bounds the literal direct-Taylor
correlation's error from that coefficient by the existing factorial envelope.
The row/source Gaussian-chord identity can now apply to the actual comparison
coordinate.  Finite-row averaging, its conditional mean, the outer
population exchange, a target-selected positivity witness, and any
concentration estimate are still not formalized.

Only the two edited Lean modules were checked with Lean `4.34.0-rc2`: their
source checks and module builds passed, and the local audit covered all eight
declarations using only `propext`, `Classical.choice`, and `Quot.sound`.  No
full-project build was run.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualGramComparison.lean`
now carries the two row-coordinate Taylor errors through one normalized Gram
summand.  It names the factorial error budget, proves the actual bounded
source-test coefficient is controlled by the target representative envelope,
and gives an explicit product comparison retaining both coordinate errors.
This removes no tail or mean obligation: the new actual-test Gram has not
been summed over rows, truncated, averaged, or identified with a deterministic
population reference.

The same module now also bounds that named Taylor error on the pre-existing
common-environment and retained-outer-row hypotheses by the factorial
`entryOuterFeatureDerivativeEnvelope` cap.  This is conditional deterministic
control only: it supplies neither the common-environment probability nor a
mean comparison by itself.

That new module alone was source-checked and built with Lean `4.34.0-rc2`;
its seven declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
No full-project build was run.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualRowComparison.lean`
now names and sums those explicit one-row errors, bounding the complete
direct-Taylor fiber Gram entry from its bounded-test counterpart.  This is
finite triangle-inequality bookkeeping; it does not show the summed error is
integrable, small, truncated, or compatible with any population mean.

That new row-comparison module alone was source-checked and built with Lean
`4.34.0-rc2`; its four declarations use only `propext`, `Classical.choice`,
and `Quot.sound`.  No full-project build was run.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualConditionalError.lean`
now instantiates the cumulative comparison on the stated bounded environment
and retained-row conditions.  Each summand error, then the complete row-sum
error, has a named deterministic cap.  It does not prove that the conditions
are likely, nor does it exchange the cap through a truncated or population
mean.

That conditional-error module alone was source-checked and built with Lean
`4.34.0-rc2`; its four declarations use only `propext`, `Classical.choice`,
and `Quot.sound`.  No full-project build was run.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualTruncatedBridge.lean`
now transfers the same cap to the outer-weight-truncated direct-Taylor row
sum whenever no row is discarded.  It is a pathwise bridge outside the
existing failure union, not an estimate of that union or a truncated-mean
comparison.

That bridge module alone was source-checked and built with Lean `4.34.0-rc2`;
its sole declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.
No full-project build was run.

`InitializationDirectTaylorTargetBasisTestActualBridge.lean` now takes the
economical literal route one step further: on the same common environment and
no-discarded-row event, it compares each raw initialized direct-Taylor Gram
entry directly to the literal bounded actual target-test Gram entry.  Thus it
does not introduce a separate random truncated-mean reference event.

`InitializationDirectTaylorTargetBasisTestReferenceTransfer.lean` composes
this pathwise comparison with the already verified unconditional bounded
target-test population-reference tail.  Its canonical cap is the finite sum
of all four summed Taylor-entry budgets, and it proves that every individual
entry cap is below that quantity.  Raw direct-Taylor reference failure and the
corresponding determinant failure are therefore contained in exactly three
events: a common-environment failure, an outer-row truncation failure, or the
bounded actual-test reference failure.  Its final theorem adds the existing
three charges and the standard `2 x 2` determinant loss, so this route no
longer assumes either the formerly open truncated-mean reference-tail
interface or a caller-supplied uniform-cap premise.

This is not a quantitative closure of the manuscript theorem.  No supplied
rate yet proves that `C` plus the bounded-reference tolerance leaves a
positive determinant floor, or that the displayed charge is suitably small.
The nonconstant reference floor is available from positive centered energy;
the separate constant-target branch and the adaptive stopped-GD calibration
remain open.

Only these two edited Lean modules were source-checked and target-built with
Lean `4.34.0-rc2`; their local axiom audit covered seven declarations using
only `propext`, `Classical.choice`, and `Quot.sound`.  No full-project build
was run.

`InitializationOuterFeatureMatrixFiberTargetBasisTestMean.lean` now gives the
exact product-row mean of the bounded target-test Gram as one Gaussian-chord
double integral, with the width normalization cancelled algebraically.  This
is the natural deterministic reference for the bounded actual-test Gram, but
it has not been compared to the unbounded or truncated direct-Taylor means;
no determinant positivity, target-order witness, or tail follows from it.

That mean module alone was source-checked and built with Lean `4.34.0-rc2`;
its two declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
No full-project build was run.

That bounded-test module was source- and target-checked with Lean `4.34.0-rc2`.
Its audit covered three declarations using only `propext`, `Classical.choice`,
and `Quot.sound`; no full-project build was run.

`InitializationOuterFeatureMatrixFiberTargetBasisTestTruncation.lean` now
applies the *same* outer-weight row indicator to the bounded actual-test Gram
summand and its finite row sum.  Under the pre-existing bounded-environment
hypotheses, the matched truncated Taylor and actual-test rows differ by the
finite sum of their named deterministic Taylor-error caps.  Because both
sides are zero on discarded rows, this is a global pathwise comparison, not
one restricted to the no-row-failure event.  Its bounded-test row sum is now
also Borel and integrable, and the same cap has been transferred through the
two exact product-row means.  The bounded actual-test truncation bias is now
charged to the existing outer-weight failure probability, and the two bounds
combine to compare the direct-Taylor truncated mean with the *untruncated*
bounded Gaussian-chord test mean by “conditional Taylor cap + explicit
outer-weight charge.”  This still does not make that error small, make the
common environment likely, prove target-dependent positivity, or give the
required tail/reference concentration.

Only the extended truncation module was source-checked and built with Lean
`4.34.0-rc2`; its local audit covered sixteen declarations using only `propext`,
`Classical.choice`, and `Quot.sound`.  No full-project build was run.

`InitializationOuterFeatureMatrixFiberTargetBasisTestMeanPSD.lean` now makes
the bounded actual-test structure explicit: every complete-row matrix is a
finite Euclidean Gram matrix, and its fixed-environment product-row mean is
positive semidefinite after the finite sum/integral interchange.  The
initialized wrapper is immediate.  Mathlib's positive-semidefinite determinant
criterion then reduces qualitative strictness to nonvanishing of this exact
two-by-two determinant.  This is not a target-positivity proof: a constant
target already makes the centered coordinate vanish, and a nonconstant target
still needs a target-dependent nonzero-determinant witness and quantitative
margin.

Only this new module was source-checked and target-built with Lean `4.34.0-rc2`;
its local audit covered four declarations using only `propext`,
`Classical.choice`, and `Quot.sound`.  No full-project build was run.

`InitializationOuterFeatureMatrixFiberTargetBasisTestHoeffding.lean` now
proves the missing *fixed-fiber* concentration fact for the bounded actual
target-test Gram.  Each normalized row summand lies in one deterministic
symmetric interval, so the existing independent bounded Hoeffding theorem
gives two-sided entry tails and their four-entry union around the exact fiber
mean (identified elsewhere with the Gaussian-chord integral at nonzero width).
This uses neither a Taylor degree, outer-weight truncation, nor a
common-environment event.

`InitializationOuterFeatureMatrixFiberTargetBasisTestConditionalLaw.lean`
then proves joint measurability of this actual row statistic and its exact
fiber mean, packages their centered two-by-two matrix, and identifies its
literal complete-row product conditional law.  The global wrapper
`InitializationOuterFeatureMatrixFiberTargetBasisTestGlobalTail.lean` uses
that kernel to integrate the fixed-fiber four-entry Hoeffding bound over every
common environment.  The resulting initialized tail has the same explicit
`8 * exp (...)` charge and no environment-complement term.

Its center is still the random exact fiber-mean matrix.  These modules do not
compare direct Taylor to the actual Gram, prove a deterministic nondegenerate
reference or strict margin, or control the stopped gradient trajectory.

Only the two new conditional-law and global-tail modules were source-checked
and target-built with Lean `4.34.0-rc2`; their audits covered seventeen
declarations and reported only `propext`, `Classical.choice`, and
`Quot.sound`.  No full-project build was run.

`InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference.lean`
now names the deterministic two-by-two Gaussian-chord population matrix for
the manuscript's actual constant/centered-target representatives.  It proves
bounded source-square integrability, transfers a compactified kernel error to
the exact fiber mean with the squared representative envelope, and identifies
the matrix entrywise with the initialization-law mean of that random fiber
mean.  `InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceTail.lean`
then combines that transfer with the existing global complete-row Hoeffding
tail.  The result is an unconditional four-entry tail around this deterministic
matrix, with exactly the existing compactified Gaussian-chord charge plus the
bounded-row Hoeffding charge.

`InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail.lean`
uses the existing standard real `2 x 2` entrywise determinant-stability lemma
to turn this tail into a determinant lower-tail bound.  Its sole extra premise
is an explicit lower bound for the deterministic reference determinant; the
finite loss is the exact first- and second-order four-entry loss.  Thus the
remaining target-specific analytic gap is sharp: produce a nonzero,
quantitative determinant margin for the actual target reference and calibrate
the displayed tail radius below that margin.  This does not establish such a
margin, transfer the result to the direct-Taylor Gram, or control stopped
gradient descent.

Only these three new modules were source-checked and target-built with Lean
`4.34.0-rc2`; an axiom audit of their three end-to-end declarations reported
only `propext`, `Classical.choice`, and `Quot.sound`.  No full-project build
was run.

`InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePSD.lean`
now closes the reference's structural sign gap without assuming a margin.  It
proves integrability of every random exact fiber-mean entry under the complete
initialization law, transfers the finite two-by-two Gram identity through that
average, and concludes that the deterministic reference is positive
semidefinite.  Consequently its nonzero determinant is equivalent to positive
definiteness and automatically has positive sign.  The missing target-specific
claim is therefore exactly nonvanishing (and a quantitative lower bound), not
an additional Hermitian or sign argument.

Only this new PSD module was source-checked and target-built with Lean
`4.34.0-rc2`; its narrow audit reported only `propext`, `Classical.choice`,
and `Quot.sound`.  No full-project build was run.

## Direct-Taylor environment/row envelope bridge

`InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEnvelope.lean`
now proves the missing deterministic analytic bridge for the direct-Taylor
fiber route.  If the common environment bounds every inner frequency by one
and every hidden weight by `H`, then each row retained by the existing
outer-weight cap `W` has its named direct-Taylor correlation envelope bounded
by the finite `entryOuterFeatureDerivativeEnvelope n r W H (M + 1)` formula.

This is a conditional envelope theorem, not a common-environment probability
bound.  The next required composition is to turn its two correlation caps
into a uniform Gram-summand cap, feed that into the already verified
four-entry tail, and then prove both a high-probability environment event and
a deterministic-reference comparison for the truncated fiber mean.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEnvelope.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEnvelope
```

The local axiom audit checked its declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.

## Direct-Taylor conditional four-entry environment tail

`InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentTail.lean`
now composes the environment/row envelope bridge with the existing
outer-weight-truncated four-entry Hoeffding theorem.  A uniform cap `T` on
the two centered target-basis norms yields the explicit retained-row summand
cap

```text
(|(sqrt n)^(-1)| *
  ((1 + entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial) * T))^2.
```

Under the stated common-environment frequency and hidden-weight caps, all
four direct-Taylor Gram entries therefore obey the finite fiber tail with its
existing `8 *` outer-weight/Hoeffding charge, centered at the exact truncated
fiber mean matrix.  The proof only composes existing certified envelopes and
the four-entry union theorem; it adds no duplicate concentration argument.

This remains conditional and fiberwise.  The actual analytic tail gap is now
focused on a measurable high-probability common-environment cap and a
comparison of the resulting random truncated fiber mean with a deterministic
positive reference.  Those gaps, and the independent adaptive stopped-GD
branch, still prevent an unconditional main theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentTail
```

The local axiom audit checked all three public declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.

## Direct-Taylor complete-row factorization milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorCoefficient.lean` is now
implemented as the literal product-fiber representation for the uncut
two-coordinate direct-Taylor target Gram.  Each correlation factors through
the common non-outer environment and one complete phase/outer-weight row; the
file also states its row measurability, joint measurability, product-law
independence, and the finite sum-of-row-products identity for each raw Gram
entry.

This is deliberately not a concentration claim: these Taylor correlations are
unbounded.  A truncation or an explicit positive quadratic-Gaussian MGF is
still needed before the four-entry union lemma can supply a tail.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorCoefficient.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorCoefficient
```

The local axiom audit checked all seven declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.

## Direct-Taylor fixed-fiber Hoeffding milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorHoeffding.lean` now turns
the literal row factorization into a fixed-common-environment concentration
theorem.  It defines the exact direct-Taylor Gram row summand, product-fiber
mean, and centered deviation; identifies the reassembled target-Gram entry
with that sum; and proves its complete-row measurability and independence.

For any supplied interval `[a,b]` containing every complete-row summand, the
file proves both centered Hoeffding tails with the exact finite variance proxy
`sum_k boundedIntervalSubgaussianVariance a b`.  The interval premise is
essential: direct-Taylor correlations are unbounded, so no unconditional
entrywise rate or deterministic reference is asserted here.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorHoeffding.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorHoeffding
```

The local axiom audit checked all ten declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.

## Direct-Taylor row-local truncation milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorTruncation.lean` now
defines a measurable complete-row truncation, preserves its product-row
independence, establishes bounded two-sided Hoeffding interfaces, and proves
that the literal direct-Taylor Gram entry equals the truncated sum whenever no
row lies outside the specified row-good set.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorTruncation.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTruncation
```

The local axiom audit checked all fourteen declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The module supplies no Taylor
envelope and no row-failure probability; those are the remaining analytic
inputs needed to turn the truncation reduction into a numerical tail bound.

## Direct-Taylor deterministic correlation-envelope milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope.lean`
now turns the existing factorial direct-Taylor remainder bound into a
pointwise bound on each literal complete-row correlation.  The general
correlation lemma is reused for the outer sine feature, using its standard
unit normalized-`L²` norm, then specializes to the literal fiber row.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope
```

The local axiom audit checked all four declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.  This remains only an analytic envelope:
the still-missing measurable row-good probability estimate is not represented
as an unconditional tail claim.

## Direct-Taylor outer-weight row-cap tail milestone

`InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail.lean` reuses
the existing Gaussian outer-weight-coordinate union bound under the exact
complete-row product fiber.  It gives the concrete width-times-row-cap
probability charge for rejecting an excessive outer-weight row.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail
```

The local axiom audit checked all nine declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The result does not yet bind the common
hidden environment needed to turn the direct-Taylor correlation envelope into
a row-cap summand bound.

## Direct-Taylor raw entry tail after outer-weight truncation milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightTruncatedTail.lean`
combines the row-cap Gaussian failure charge and the bounded Hoeffding term on
both sides of a raw direct-Taylor entry around its truncated fiber mean.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightTruncatedTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightTruncatedTail
```

The local axiom audit checked both declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.  Its interval premise is intentionally
explicit: proving that interval from a common-environment derivative envelope
remains the actual analytic gap.

## Direct-Taylor Gram-summand envelope milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorSummandEnvelope.lean`
multiplies the two proven correlation envelopes and derives the symmetric
summand interval consumed by the outer-weight-truncated tail.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorSummandEnvelope.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorSummandEnvelope
```

The local axiom audit checked all four declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.  It does not claim a common-environment
cap for that envelope.

## Canonical direct-Taylor envelope entry tail milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTail.lean`
instantiates the raw truncated-entry tail with `[-D,D]` directly from a
retained-row summand-envelope cap.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTail
```

The local axiom audit checked both declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The cap remains a conditional analytic
input, not an asserted global bound.

## Absolute direct-Taylor envelope entry tail milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightAbsTail.lean`
combines the two one-sided canonical-envelope tails into the absolute scalar
form required by the existing four-entry union machinery.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightAbsTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightAbsTail
```

The local axiom audit checked both declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.

## Simultaneous direct-Taylor fiber-Gram tail milestone

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightFourEntryTail.lean`
reuses the existing four-entry union bound to control the complete two-by-two
raw fiber Gram around its exact truncated mean, conditionally on the common
summand-envelope cap.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightFourEntryTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightFourEntryTail
```

The local axiom audit checked all three declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.

## Four-entry raw direct-Taylor determinant-tail reduction

`FiniteTwoGramEntrywiseUnion.lean` supplies the exact four-event union bound
for real `2 x 2` Gram matrices.  The new
`InitializationDirectTaylorRawDeterminantEntrywiseTail.lean` applies the
existing entrywise determinant-stability expansion to the literal measurable
raw direct-Taylor target Gram.  For any deterministic reference `A` with
`d <= det(A)`, uniform scalar entry tails at radius `epsilon` imply the mapped
environment bound

```text
P(det(rawGram) < d - loss(A, epsilon)) <= 4 * c,
```

where `loss(A, epsilon)` is the explicit first- and second-order determinant
loss and `c` bounds each of the four entry deviations.  A final composition
theorem inserts this `4 * c` charge into the compiled projected-high residual
shell ledger, so no future manual event conversion is needed.  The generic
measure-real theorem carries the necessary finite-measure scope; the literal
initialization specialization obtains it from the probability pushforward.

This is a finite reduction, not the missing concentration proof: no
deterministic reference Gram and no entrywise tail rate are provided here.
Those two analytic facts are now the only inputs needed to produce the raw
determinant tail on the nonconstant two-coordinate branch.  The constant
target branch and adaptive stopped dynamics remain separate obligations.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/FiniteTwoGramEntrywiseUnion.lean
lake build MMNNTrain.FiniteTwoGramEntrywiseUnion
lake env lean MMNNTrain/InitializationDirectTaylorRawDeterminantEntrywiseTail.lean
lake build MMNNTrain.InitializationDirectTaylorRawDeterminantEntrywiseTail
```

Local axiom audits checked all eight helper declarations and all five bridge
declarations; both used only `propext`, `Classical.choice`, and `Quot.sound`.

## Quantitative raw-event population-reference determinant bound

`InitializationOuterFeatureMatrixFiberFivePopulationReferenceRawDeterminantLower.lean`
turns a measurable raw five-mode row-Gram determinant event into the first
explicit lower magnitude for the unconditional population-reference
determinant.  If the event `delta <= det(rawGram)` has mapped real probability
at least `p`, then Lean proves

```text
(n * p * delta / 625)^5 <= det(populationReference).
```

The proof reuses the compiled raw-Gram PSD and trace bound: on the event its
quadratic form is at least `delta / 625`; width rescales this by `n`; and the
reference is the initialization expectation of the actual complete-row Gram.
The existing reverse five-dimensional spectral theorem then gives the stated
determinant floor.  The two expectation helpers were made public in
`InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness.lean`
instead of reproving their finite integral calculation.

This is an event-to-reference reduction, not a lower-tail theorem.  It still
assumes the probability `p`, proves neither a usable rate for it nor a subunit
failure ledger, and does not address target entry or adaptive stopped GD.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferenceRawDeterminantLower
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberFivePopulationReferenceRawDeterminantLower.lean
```

## Explicit-margin full-entry residual shell

`InitializationTrigonometricFiveCovarianceRelativeBandExplicitMargin.lean`
threads the explicit determinant-derived five-Gram margin through the existing
source-determinant and covariance small-ball bridges.  Its generic theorem
uses a reference lower bound `d` and the explicit profile slack to produce the
literal full-entry residual-shell lower probability, with no qualitative
determinant-stability (`hstable`) input.

For each width `5 + m` and rank `1 + s`, a second theorem uses the already
proved qualitative reference positivity to select `d = det(reference) / 2`,
the positive margin slack `epsilon = gamma / 10`, and a positive covariance
scale.  Thus determinant positivity, margin nonnegativity, and the
small-ball-scale inequality are no longer caller hypotheses on this route.
The essential remaining hypothesis is the displayed explicit profile slack;
there is still no quantitative determinant rate, subunit probability ledger,
target-entry estimate, or uniform stopped-GD theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationTrigonometricFiveCovarianceRelativeBandExplicitMargin.lean
lake build MMNNTrain.InitializationTrigonometricFiveCovarianceRelativeBandExplicitMargin
```

The local axiom audit checked both declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.

## Constant-mode output-covariance tail bridge

`InitializationConstantModeCovariance.lean` identifies the zeroth normalized
trigonometric test with `RealTrigPolynomial.oneL2`.  It then proves that the
zeroth diagonal entry of the width-rescaled initialized five-Gram is exactly
`n * <C_z oneL2, oneL2>`, where `C_z` is the literal normalized
output-feature covariance at initialization.  This uses the source-covariance
identification and carries no Gaussian-amplitude `1 / 3` factor.

Taking the zeroth coordinate vector transfers the existing near-identity
five-Gram reference-tail ledger to the one-dimensional constant covariance
bad event.  The result is an explicit tail for
`n * <C_z oneL2, oneL2>` below the five-Gram margin minus `5 * epsilon`.
The inherited ledger is still not proved subunit, so this is not yet a
nonvacuous initialization probability bound or a constant-target GD result.
Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationConstantModeCovariance.lean
lake build MMNNTrain.InitializationConstantModeCovariance
```

The local axiom audit checked five public declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`; no whole-project verification
was run.

## Explicit determinant-derived relative-band margin

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin.lean`
reuses the existing five-dimensional entrywise perturbation theorem instead of
the generic determinant-continuity radius.  If the population-reference
determinant is at least `d`, its quadratic margin is
`d / (5 n)^4`; entrywise error below one tenth of that quantity transfers a
margin of `d / (2 (5 n)^4)` to the conditional five-mode mean matrix.

The existing relative-band tail and all-hidden-row mesh/budget selector now
consume this fixed radius directly.  This removes the former arbitrary
reference-stability-neighborhood hypothesis from this ledger.  What remains
conditional is the numerical determinant lower bound `d` and the strict
profile-deviation slack below this explicit radius; proving their compatible
rate, a subunit total charge, target entry, and stopped-GD stability remains
outside this milestone.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin
```

The local axiom audit checked all six declarations in the module and found
only `propext`, `Classical.choice`, and `Quot.sound`.

## Width-normalized five-test determinant calibration

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix.lean`
isolates the exact scale of the five-mode population reference: it is `n`
times a width-normalized Gaussian-chord five-test integral matrix.  Its
determinant therefore equals `n^5` times the determinant of that matrix.

`InitializationTrigonometricFiveRelativeBandMarginCalibration.lean` uses that
identity to make the remaining analytic input explicit.  Conditional on a
lower bound `d` for the normalized five-test determinant, choosing
`epsilon = n * d / 12500` supplies the transferred quadratic margin
`n * d / 2500` and the source row-Gram determinant floor `(d / 2500)^5`.
These constants exactly account for the existing `(5 * n)^4` normalization.

This is a scale calibration, not a numerical rate: no explicit uniform lower
rate for `d`, quantitative stability/profile slack, subunit probability budget,
target entry control, or stopped GD dynamics is established here.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
lake env lean MMNNTrain/InitializationTrigonometricFiveRelativeBandMarginCalibration.lean
lake build MMNNTrain.InitializationTrigonometricFiveRelativeBandMarginCalibration
```

The local axiom audit checked seven public declarations across these modules;
all use only `propext`, `Classical.choice`, and `Quot.sound`.

## Positive relative-band scale selection

The existing near-identity witness proves strict positivity of the population
reference at every width `5 + m` and rank `1 + s`.  The new
`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrixPositive.lean`
transfers it through the exact scale identity, giving strict positivity of the
normalized Gaussian-chord five-test determinant itself.

`InitializationTrigonometricFiveRelativeBandPositiveCalibration.lean` selects
half that determinant as `d`, the prior epsilon calibration, and
`sigma = sqrt (((d / 2500)^5) / 1875) / 2`.  Lean proves the relative-band
margin is nonnegative and this sigma satisfies the covariance small-ball
scale inequality.  The construction is qualitative: it exposes a positive
parameter but does not provide a usable numerical determinant rate.

Quantitative determinant stability/profile slack, a subunit probability
ledger, entry estimates, and adaptive stopped dynamics remain independent open
requirements for the manuscript theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrixPositive.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrixPositive
lake env lean MMNNTrain/InitializationTrigonometricFiveRelativeBandPositiveCalibration.lean
lake build MMNNTrain.InitializationTrigonometricFiveRelativeBandPositiveCalibration
```

The local axiom audit checked one declaration in each module; both use only
`propext`, `Classical.choice`, and `Quot.sound`.

## Positive relative-band residual-probability assembly

`InitializationTrigonometricFiveCovarianceRelativeBandPositiveProbability.lean`
feeds the selected positive determinant half-margin and covariance scale into
the full-entry residual-shell ledger.  For every width `5 + m` and rank
`1 + s`, it returns positive `d`, epsilon, sigma, mesh resolution, and hidden
energy budget, with the exact lower probability expression for any residual
floor.  Callers no longer supply nonnegative margin or the sigma-square bound.

The result still assumes the existing reference determinant-stability
neighborhood and strict profile/mesh slack, and it does not prove the displayed
probability is positive.  It remains a conditional assembly result rather than
the manuscript's first-hitting theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationTrigonometricFiveCovarianceRelativeBandPositiveProbability.lean
lake build MMNNTrain.InitializationTrigonometricFiveCovarianceRelativeBandPositiveProbability
```

The local axiom audit checked its public declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.

## Five-Gram to trigonometric determinant-tail bridge

`FiniteFiveGramQuadraticMarginDeterminant.lean` proves the reverse finite
spectral implication needed by the covariance route: a nonnegative quadratic
margin `gamma` for a positive-semidefinite real five-by-five Gram gives the
determinant lower bound `gamma ^ 5`.  It reuses the compiled eigenvalue lower
bound and Mathlib's determinant-as-eigenvalue-product theorem.

`InitializationTrigonometricFiveGramMarginTailBridge.lean` applies this to
the initialized normalized five-Gram.  Outside its `gamma, epsilon` margin
bad event, the trigonometric source row-Gram determinant is at least
`(gamma - 5 epsilon)^5 / n^5`.  Consequently, the calibrated relative-band
five-Gram tail is now also a tail for the exact determinant event consumed by
the residual-covariance small-ball shell.

The bridge retains the nonnegative transferred-margin, determinant-stability,
and profile-slack hypotheses.  It does not show the resulting tail is subunit,
nor does it prove the entry or stopped-dynamics fields of the main theorem.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake build MMNNTrain.FiniteFiveGramQuadraticMarginDeterminant
lake env lean MMNNTrain/InitializationTrigonometricFiveGramMarginTailBridge.lean
lake build MMNNTrain.InitializationTrigonometricFiveGramMarginTailBridge
```

The local axiom audit checked four public declarations across the two modules;
all use only `propext`, `Classical.choice`, and `Quot.sound`.

## Rank-relative Cauchy/reference determinant ledger

`InitializationCauchyPositiveReferenceRelativeBandProbability.lean` supplies
an alternative finite-tail input to the positive-reference Cauchy determinant
ledger.  It uses the rank-relative Gaussian-chord reference tail, rather than
the earlier absolute profile/deviation tail, together with the existing Cauchy
row-energy event.  The resulting lower bound subtracts exactly the Cauchy
row-energy charge and the named rank-relative four-entry reference charge.
No independence assertion is used.

The theorem leaves its relative-band side conditions explicit: the rank mesh
condition for `delta`, nonnegative tail parameters, and the envelope-scaled
profile/absolute-tail budget.  In particular it does not choose compatible
width, rank, or tail parameters, prove the displayed charge is subunit, or
realize the target-relative residual event.  It is an initial determinant
ledger only, not a stopped-dynamics or first-hitting result.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its definition and theorem and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 119,224 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Rank-relative raw joint-event ledger

`InitializationCauchyRelativeBandRawJointProbability.lean` intersects the
rank-relative Cauchy/reference determinant ledger with any lower bound for the
projected-high residual shell.  Its conclusion is a literal lower bound for
the joint initialization event, with the shell lower probability minus the
Cauchy row-energy failure and the rank-relative four-entry reference failure.
It uses the standard two-good-event union bound, not an independence claim.

The residual-shell lower probability is still an explicit input.  The theorem
does not prove its total charge positive, choose parameters satisfying the
relative-band hypotheses, or transport the shell condition through stopped
gradient descent.  The existing deterministic raw-joint-to-PL theorem can use
membership in this event, but that does not supply the missing analytic or
dynamical realization.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local axiom audit checked its sole declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 119,301 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Calibrated hidden-energy rank-relative determinant ledger

`InitializationCauchyPositiveReferenceRelativeBandHiddenEnergyProbability.lean`
specializes the rank-relative determinant ledger to the existing logarithmic
all-hidden-row energy threshold.  The adjustable energy-tail threshold is
replaced by a positive `failureBudget` (bounded by `4 n r`), and the displayed
reference charge becomes the grid-squared rank charge plus `failureBudget / 2`.
The proof reuses the compiled exact calibrated-tail identity rather than
reproving an exponential estimate.

The profile/mesh budget, rank-relative condition, centered-tail parameter, and
all Cauchy source conditions remain hypotheses.  Crucially, this does not make
the combined charge subunit or establish the residual shell or its stopped
transport; it is a smaller finite-tail interface, not a quantitative main
theorem.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its definition and theorem and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The current `MMNNTrain`
source count is 119,386 lines; the end-to-end estimate remains
164,974--193,974 lines.

## Fixed-mesh rank-relative charge calibration

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCompactifiedChargeCalibration.lean`
proves that at every fixed compactified mesh resolution the grid-squared
rank-relative charge can be made smaller than any positive target.  It
reuses the existing two-term calibration with the budget divided by
`gridSquared + 1`, so the finite-grid multiplicity is accounted for exactly.

This controls only that rank-relative stochastic summand.  It does not select
the centered-tail parameter, discharge the profile/absolute-tail mesh budget,
or control the row-energy and Cauchy charges simultaneously.  Consequently it
does not yet prove that any full initialization ledger is positive.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The current `MMNNTrain` source count is
119,437 lines; the end-to-end estimate remains 164,974--193,974 lines.

## Two-target calibrated mesh-budget selector

`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeBandHiddenEnergyMeshChoice.lean`
turns a strict profile-only slack inequality into the full two-target
relative-band mesh budget.  It uses the existing hidden-energy cutoff/mesh
selector to choose a positive resolution and failure budget; the zero-envelope
case is handled separately, while positive envelope scale spends exactly the
available strict slack.

This removes the absolute-tail mesh-excess choice, but not its required strict
profile slack.  It does not select `delta` and `eta` to establish that slack,
bound the centered Hoeffding term, or make the combined Cauchy/residual ledger
subunit.  No stopped-trajectory conclusion follows.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The current `MMNNTrain` source count is
119,527 lines; the end-to-end estimate remains 164,974--193,974 lines.

## Joint profile-mesh and rank-charge calibration

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshCalibration.lean`
selects width, rank, a relative-band scale, and a profile tolerance so that
both the explicit profile mesh deviation and the rank-relative charge are
below arbitrary positive budgets.  It chooses a small `delta`, reuses the
profile calibration for width/tolerance, and independently reuses the rank
Chernoff calibration; no tail estimate is reproved.

Together with the new two-target mesh selector this can discharge strict
profile slack and the mesh-excess choice.  It still leaves the centered
target-test Hoeffding charge, Cauchy source failures, compatible scalar PL
parameters, useful total probability, and stopped-path transport unresolved.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  The local audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The current `MMNNTrain` source count is
119,581 lines; the end-to-end estimate remains 164,974--193,974 lines.

## Relative-band full-entry residual-probability milestone

`InitializationTrigonometricFiveCovarianceRelativeBandProbability.lean`
substitutes the transferred real determinant-event tail into the existing
`ENNReal` covariance/full-entry lower-residual ledger.  It handles the
necessary `toReal` addition explicitly, so the resulting lower probability
contains the full-entry Gaussian charge, the relative-band five-Gram charge,
and the five-dimensional Gaussian small-ball charge as one literal real
expression.

The existential specialization selects the compactified mesh and calibrated
hidden-row budget, then supplies this lower-residual probability statement
with determinant floor `(gamma - 5 epsilon)^5 / n^5`.  It still requires
nonnegative transferred margin, a compatible positive `sigma`, and the
determinant-stability/profile slack.  It supplies no subunit ledger, target
entry estimate, or stopped-trajectory estimate, so the main theorem remains
unproved.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationTrigonometricFiveCovarianceRelativeBandProbability.lean
lake build MMNNTrain.InitializationTrigonometricFiveCovarianceRelativeBandProbability
```

The local axiom audit checked the module's four public declarations and found
only `propext`, `Classical.choice`, and `Quot.sound`.

## Manuscript-faithful triple-kernel checkpoint (2026-09-22)

The reference-cosine small-ball route now uses normalized kernel-adapted
trigonometric tests.  Their row contraction follows from orthonormality, and
their exact residual-analysis row Gram is the finite empirical
`K_c M_v K_s M_v K_c` form.  Thus no global residual observability premise is
used.

For the limiting triple kernel, the five transformed tests are linearly
independent, the weighted matrix is positive definite for every compactified
section, its determinant varies continuously, and compactness supplies one
strictly positive determinant floor over the full endpoint square.  A
positive finite adapted determinant also yields a positive fifth singular
value and feeds the existing common-energy/normal-volume kick-score theorem.

Separately, the literal nonlinear score has an explicit endpoint Lipschitz
modulus on the full-entry event.  The compactified chart therefore reduces to
the existing `(N+1)^2` endpoint grid, with a proved finite-union probability
ledger.

All named endpoint targets were checked under Lean 4.34.0-rc2.  The remaining
analytic task is the finite-width random approximation of the triple-kernel
Gram below the limiting uniform floor, followed by calibration and the final
stopped-gradient-descent assembly.  The unconditional main theorem remains
unproved.

## Independent-width logarithmic-rank adapted margin (2026-09-22)

The finite triple-kernel route now matches the manuscript dimensions instead
of imposing the diagonal specialization `n = r`.  The repaired cofinal
Gaussian-chord reference theorem compiles for arbitrary width and rank
schedules.  `InitializationUniformSineFeatureGeneralFiniteTripleKernelFiveMatrix.lean`
defines the exact independent-width `K_{n,r} M_v K_{n,r} M_v K_{n,r}` matrix,
proves a common `L¹` error bound, and transfers the limiting compactified-chart
determinant floor uniformly along every pair of cofinal schedules.
`InitializationUniformSineFeatureLogRankGeneralTripleMargin.lean` specializes
this result to the manuscript schedule
`r = logarithmicHiddenRank R n = ceil ((log n)^R)` for `R > 0`.

The stochastic transfer is independent-width as well.
`InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthReferenceComparison.lean`
identifies the general operator triple with the finite matrix and compares the
literal empirical adapted Gram to it on the joint cosine/sine event.
`InitializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent.lean`
totals the frequency, source-section, cosine-image, and weighted-sine failure
charges.  Finally,
`InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthActualSectionMargin.lean`
transfers the uniform reference floor to the literal environment-dependent
compactified section, through the determinant half-margin and the explicit
fifth-singular-value lower bound.

The exact-score handoff also now has both geometric sides needed at entry.
`InitializationCompactifiedExactScoreUniformPostKickLower.lean` turns failure
of the uniform endpoint small-score event into a lower post-kick chord norm
and carries its probability ledger.  Its companion upper module derives a
uniform post-kick compactified-chord norm bound directly from the full-entry
coordinate caps.  No new analytic interface is introduced in either result.

All modules named in this checkpoint passed targeted Lean `4.34.0-rc2`
builds, and their sources contain no `sorry` or `admit`.  The current source
tree has 234,649 Lean lines.  The best completion estimate is approximately
94 percent by implemented proof volume, but the unconditional theorem is not
yet proved.  The decisive remaining manuscript work is the finite-order
post-kick derivative/renewal shell, the concrete population parametrix and
empirical covariance transfer on that shell, the adaptive residual/ridge
reconstruction estimate, and the final probability/rate instantiation of the
already-compiled stopped-gradient-descent conclusion.

## Verified post-kick shell geometry and population kernel (2026-09-22)

The first deterministic part of the manuscript shell package is now explicit.
`InitializationPostKickShellScalarBounds.lean` proves the four dominance
inequalities used to turn a kick in `[Lambda / s, Lambda * s]` and an initialized
envelope `s` into lower and upper entry geometry, old--new separation, and the
normalized derivative envelope.

`InitializationPostKickFiniteDerivativeShell.lean` bounds every positive
source-rescaled derivative of the literal post-kick hidden curve and packages
orders two through eight in one event.  The current presentation is on the
existing `[0,1]` Taylor chart and therefore displays the affine factor `2^m`;
the physical `[-1,1]` presentation is only a chain-rule bridge, not a missing
probabilistic estimate.  `InitializationPostKickPointScoreSeparation.lean`
adds exact Euclidean point-score identities, full-entry lower and upper point
bounds, and the uniform old--new separation consequence at the manuscript
shell scale.  Its remaining input is the uniform point-score lower event.

The population side now begins with the literal operator rather than an
abstract interface.  `InitializationPostKickPopulationGaussianCovarianceParametrix.lean`
proves that full-period phase and Gaussian-row averaging gives exactly
`exp (-||Theta(x)-Theta(y)||^2 / (6 r)) / 2`, specializes the formula to the
learned hidden curve, and defines its integral action and pointwise parametrix
defect.  Positivity, symmetry, the sharp one-half bound, and unconditional
action/defect estimates are proved.  The logarithmically small defect still
requires the manuscript localization argument from shell chord and derivative
geometry.

All four modules passed targeted Lean `4.34.0-rc2` source checks and individual
module builds.  The source tree now has 235,434 Lean lines.  The conservative
completion estimate remains approximately 94 percent: the deterministic shell
front has advanced substantially, but population localization, empirical
stopped-shell covariance, adaptive reconstruction, renewal, and the final
unconditional theorem are not yet complete.

## Verified point-score grid and population-parametrix geometry (2026-09-22)

The uniform point-score input to the post-kick separation theorem is now a
literal finite-grid probability certificate rather than an interface.
`InitializationPointScoreFiniteGridLowerCertificate.lean` combines the
concrete one-point determinant/small-box tail over a finite grid, proves the
full-entry point-score Lipschitz estimate, and upgrades grid lower bounds to a
uniform source lower bound with the explicit mesh loss.  Its complete targeted
build passes.  Rebuilding that target also exposed and repaired stale Lean
4.34 API uses in the concrete quadratic-energy and point-kernel tail chain;
certificate-producing declarations are now correctly definitions because the
certificate records live in `Type`, and all repaired dependencies rebuild on
the target path.

The deterministic population-parametrix front is substantially more concrete.
The physical source-coordinate derivative shell, Gaussian off-diagonal
localization, and shell localization all compile.  The literal population
Gaussian covariance is now a bounded operator on normalized source `L²`, with
norm at most `1/2`; its bilinear form is symmetric and nonnegative, the latter
proved through the exact Gaussian-row covariance representation rather than
from pointwise kernel nonnegativity.  The tangent Gaussian has its exact
full-line mass and reciprocal normalization.  Finally, coordinate Taylor
estimates are aggregated into the literal Euclidean chord, yielding a
second-order chord-square error and the resulting pointwise nonlinear-versus-
tangent Gaussian bound.

Every new module in this checkpoint passed a targeted Lean `4.34.0-rc2` file
check and individual module build, and the edited scope has no `sorry` or
`admit`.  The source tree now has 237,412 Lean lines.  The conservative overall
estimate remains about 94 percent because the hard theorem boundary is still
quantitative: integrate the local Taylor error and Gaussian tails to obtain a
small population-parametrix defect, transfer that operator estimate to the
empirical stopped shell, prove adaptive reconstruction and renewal, and insert
the resulting event into the final probability/rate theorem.

## Concrete target-ridge and pre-adaptive concentration checkpoint (2026-09-22)

The integrated population-parametrix defect is now packaged in the operator
form needed downstream.  The literal constant and centered-target candidates
define a rank-two continuous linear parametrix on normalized source `L²`, and
its action on the target subspace is identified exactly with the concrete
hard-cutoff construction.  Deterministic transfer theorems now combine its
population defect with either a candidate-action error or a full operator-norm
empirical/population error.  A separate bridge converts the resulting target
ridge at the literal first-kick center into the uniform stopped-ball product
tangent energy field used by the existing descent certificate.

The stochastic transfer has advanced without applying fixed-test
concentration to a sample-adaptive candidate.  For every deterministic hidden
curve and deterministic source pair, the empirical outer-row kernel is proved
to have the exact Gaussian population center and the explicit two-sided tail
`2 exp (-epsilon^2 n / 2)`.  This is union-bounded over an arbitrary finite
curve family and the explicit `(N+1)^2` endpoint grid.  Independently, a
deterministic row-replacement theorem bounds the action error between the
literal same-sample covariance and any leave-one-out covariance by
`2 delta * ‖f‖`, even when `f` depends on the full sample.

All modules in this checkpoint pass individual Lean `4.34.0-rc2` source
checks and the combined changed-target build; their 34 public declarations use
only the standard axioms and contain no `sorry` or `admit`.  The source tree
has 244,094 Lean lines.  The remaining
probabilistic gap is now exact: construct the manuscript's deterministic
analytic curve net with its entropy bound, interpolate the finite curve/source
grid estimate to a uniform operator estimate on the shell, and then substitute
the adaptive first-kick curve.  A leave-one-out route would additionally need
a ghost-sample or block-decoupling argument.  Renewal calibration and final
probability/rate assembly remain after this uniform covariance transfer.  The
unconditional main theorem is not yet claimed.

## Verified deterministic analytic-net and core-event closure (2026-09-22)

The adaptive empirical-covariance obstruction is now closed by the
manuscript's deterministic Taylor-jet net.  The implementation constructs the
finite coefficient grid before initialization, proves Taylor and grid
interpolation estimates, union-bounds fixed-curve Hoeffding over the finite
curve/source grid, and upgrades it to a literal operator-norm bound for the
sample-adaptive post-kick curve.  No fixed-test concentration theorem is
applied after selecting a curve from the same outer-row sample.

The operator estimate feeds the concrete hard-cutoff population parametrix,
normalized output-covariance ridge, and stopped-ball product-tangent energy
field.  A safe parametrix variant uses the automatic positive norm constant
`1 + B`, eliminating the former positivity premise at the cost of the honest
stronger smallness budget.  The measurable core good event packages the net,
lower residual shell, exact source-output projection, and both chord bounds.
Its direct stopped-region certificate extracts these memberships internally;
the time-zero PL alternative follows from the same stopped-ball estimate at
the ball center.

The probability ledger is concrete.  The score failure is the kernel-adapted
common-energy finite-net charge, the shell failure is the trigonometric-five
singular-margin charge, and source alignment pays the displayed Markov term.
The independent-width actual-section determinant event now has its explicit
source-section, cosine-image, and weighted-sine complement ledger.  For the
manuscript Taylor degree, coefficient grid, and rank
`ceil((log n)^R)`, the analytic-net entropy charge is eventually at most
`exp(-n/4)`.  Shared full-entry Gaussian quantiles at the same rank cost at
most an arbitrary inverse-log budget; together these two charges eventually
cost at most twice that budget.

The exact headline wiring is compiled as well: it shifts post-entry time to
the manuscript iterate, retains the entry-energy and geometric-decay claims
on one event, and applies the selected logarithmic horizon uniformly in the
hidden rank.

Targeted Lean 4.34.0-rc2 checks pass for all modules named in this milestone,
and their sources contain no `sorry` or `admit`.  The unconditional main
theorem is not yet proved.  Remaining genuine work is (i) the measurable
intersection of the actual determinant margin, frequency support, and output
bias cap needed by the concrete score event, followed by its inverse-log
charge; (ii) residual-shell/source-radius calibration; (iii) the explicit
parametrix smallness, transport, and selected PL-strength inequalities; and
(iv) varying-rank first-kick curvature, width/tangent, and post-entry
curvature estimates.  The existing fixed-rank eventual rate theorem cannot be
used directly at `r = ceil((log n)^R)`.  The scalar audit also proves that the
current sufficient first-kick curvature condition is impossible when the
expansion is greater than `1/4`; since the manuscript expansion grows, the
endgame must replace that coarse descent-based entry-energy estimate by a
direct bound for the exact first update rather than attempt to calibrate the
impossible condition.

### Readable effective-dimension pointwise chain (2026-09-27)

The reusable equal-cell source projection and row-covariance derivative
contraction are now composed with the literal post-first-kick hidden curve.
`InitializationPostKickReadableEffectiveDimension.lean` proves the manuscript's
constant-5 half-ridge effective-dimension estimate from the selected mesh
width/rank bounds, the row-covariance event, and the sharp uniform
compactified-chord cap `3 * sqrt r * Λ * ell`. Its proof reuses the diagonal
chord-to-hidden-derivative identity, converts hidden derivative energy to
normalized output-feature derivative energy, and applies the finite-source
cell-average projection bound. The target file passed direct Lean 4.34.0-rc2
verification and is registered in `MMNNTrain.lean`.

This is a conditional pointwise estimate, not the shell event itself: proving
the sharp chord cap with the paper's probability charge, fitting the event to
the strict-reference environment/high-amplitude quantifiers, and closing the
selected probability ledger remain open, as do moving-feature stopped-ball
curvature and the unconditional main theorem. Verification used one Lean job
restricted to two CPUs; no whole-project build was run.
