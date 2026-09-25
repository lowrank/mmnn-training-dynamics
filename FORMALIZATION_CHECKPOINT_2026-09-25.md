# Formalization checkpoint — 2026-09-25

`InitializationLowerCutoffFineRadiusCap.lean` sharpens the exposed lower-cutoff
finite-rank Gaussian amplitude radius from the earlier `n^(1/40)` cap to
`n^(1/100)` on the canonical logarithmic-rank and direct-Taylor schedules.
The proof uses the existing subpower bounds for rank, degree, and the Gaussian
logarithmic quantile. Combining this sharper radius with the already proved
adaptive cutoff-band Hilbert–Schmidt estimate gives the deterministic product
bound `20 * n^(-1/400)`. This is the scale required to make the small-sector
field summand shrink despite its amplitude factor.

The edited module passed `lake env lean` and its named `:olean` build under
Lean 4.34.0-rc2. All three new declarations report only `propext`,
`Classical.choice`, and `Quot.sound`; there are no `sorry` or `admit` terms.
The small-sector event-to-field transfer and its probability budget remain
open, as do the negligible-map summand and the final stopped-dynamics assembly.

`InitializationAdaptiveCutoffBandSmallFieldBound.lean` now proves that
event-to-field transfer. The exact cutoff-band vector is the strict-high
complement of the exposed lower-cutoff amplitude, so its Euclidean norm is at
most the lower radius. The existing source approximation, high-source,
residual, and outer-row bounds then give a pointwise small-field estimate.
A second theorem instantiates it on the actual Cauchy environment and exposed
four-bound event. Finally, a measured-event reduction charges a strict
small-field exceedance only to failure of those two already named events.
The new target passes direct Lean checking and its named `:olean` build on
4.34.0-rc2, with only standard axioms and no `sorry`. Its two failure terms
still need their explicit calibrated ledger and canonical rate absorption;
no full first-kick or end-to-end theorem is claimed.

`InitializationAdaptiveCutoffBandSmallFieldRawTail.lean` now pays both
failure terms. The exposed four-bound event costs one finite-rank amplitude
allocation plus the literal strict-high source, bias, and outer-row tails;
the radius-seven Cauchy event costs two disk allocations. At the existing
shared Gaussian thresholds, the strict small-field exceedance has total
charge `2*q + (9/2)*delta`, with no conditional Markov term.

`InitializationAdaptiveCutoffBandCanonicalSmallFieldProbability.lean`
combines that ledger with the verified lower-radius/map-radius product bound.
On the actual logarithmic-rank, direct-Taylor, and positive-renewal-cutoff
schedule, the literal small-field event above `20*n^(-1/400)` has probability
at most `logarithmicTailTolerance n D` eventually. This conclusion is
unconditional for the small-sector summand. Both new named `:olean` targets
pass Lean 4.34.0-rc2 with no `sorry` and only standard axioms. The null and
small summands are now separately controlled; the negligible-map summand,
their joint first-kick ledger, and stopped dynamics remain open.

`InitializationLowerCutoffComplementHalfRenewalTail.lean` identifies the
literal lower-cutoff complement with the already controlled strict complement
at half the renewal cutoff. Its source L² norm exceeds `n^(-1/10)` with a
finite `2*delta + (4/3)*n^(-1/20)` budget; on the logarithmic schedule this is
at most the requested inverse-log tail eventually. Both declarations pass
direct Lean checking and their named `:olean` build on Lean 4.34.0-rc2, with
only standard axioms and no `sorry`. This is a source-factor bound, not yet a
tail for the negligible-map field: the existing Hilbert–Schmidt application
bound still multiplies by the correlated complement amplitude, whose naive
`sqrt n` cap would overwhelm the available decay. A sharper correlated-field
estimate or structural cancellation is required before the three-way ledger
can be closed.

`InitializationZeroCutoffNullMapErrorBound.lean` supplies that structural
route for the actual/high-plus-small term. At the measurable zero cutoff,
the finite-compression null component has true source norm at most the
ambient Hilbert–Schmidt approximation error times the full amplitude norm.
Using `high = P_tau*xi`, `small = (P_0-P_tau)*xi`, and `null = (I-P_0)*xi`,
the file proves an exact split and bounds the actual/high-plus-small field
on the strict complement with source factor `rho*||xi||`. With the existing
`rho = n^(-20)` approximation and a `sqrt n` amplitude cap, this avoids the
earlier positive-cutoff loss. Both declarations pass direct Lean checking and
their named `:olean` build under Lean 4.34.0-rc2, with only standard axioms
and no `sorry`. The zero-cutoff split still needs its conditional Gaussian
middle-field tail and common calibrated event/probability ledger before the
first-kick or end-to-end theorem is obtained.

`InitializationZeroCutoffNullFieldProbability.lean` and
`InitializationZeroCutoffSmallFieldProbability.lean` specialize the existing
calibrated Gaussian and deterministic cutoff-band ledgers to lower cutoff
zero. On the same logarithmic-rank schedule, the literal Gaussian-null field
above `n^(-1/100)` and the literal small field above
`20*n^(-1/400)` each have an inverse-log failure bound. The null theorem
retains the explicit strict-reference condition already required by its
conditional-kernel proof; the small theorem is unconditional. Both new files
pass direct Lean checking and named `:olean` builds on Lean 4.34.0-rc2, with
only standard axioms and no `sorry`. The actual-map summand still needs its
event probability and scalar-rate calibration, followed by the joint
three-way first-kick ledger.

`InitializationZeroCutoffActualMapFullSourceBound.lean` eliminates a separate
positive-spectrum source-tail hypothesis. The zero-cutoff positive component
is the full amplitude minus the compression-null component, so its source
norm is at most the full source norm plus `rho*||xi||`. The actual/high-plus-small
field then has a scalar event radius depending only on an amplitude cap `A`,
full-source cap `F`, residual cap `D`, row cap `L`, and ambient compression
remainder `rho`: `A*L*sqrt(r)*|expansion|*2*(A*rho)*(D+2*(F+A*rho)+A*rho)`.
All three declarations pass direct Lean checking and the named `:olean` build
on 4.34.0-rc2 with standard axioms and no `sorry`. The remaining task is to
charge those four good-event failures and prove this scalar radius is below
the first-kick target at the canonical schedule; no probability tail for the
actual-map field is claimed yet.

`InitializationZeroCutoffActualMapPowerRadius.lean` closes the scalar part of
that map bound: if the ambient compression remainder is at most `n^(-20)`,
the full amplitude at most `n`, and both the row/kick product and the combined
source/residual factor at most `n^4`, then the literal correlated actual-map
field is at most `n^(-9)` for `n >= 2`. This deliberately coarse estimate
matches the existing cubic full-Hilbert-source tail and avoids another sharp
Gaussian calculation. Both declarations pass direct Lean checking and the
named `:olean` build with only standard axioms and no `sorry`. The coarse
good-event caps and their joint failure probability remain to be proved at
the canonical schedule.

`InitializationZeroCutoffActualMapGoodEventBound.lean` connects the ninth-power
map estimate to literal initialization events. Full entry gives the residual
and outer-row bounds; the radius-seven Cauchy event gives the ambient
compression remainder; excluding the existing cubic full-Hilbert-source tail
gives the source cap; and the amplitude shell gives `||xi|| <= n`. The raw
probability theorem covers any map-field exceedance above `n^(-9)` by the
union of exactly those four failures. The only remaining hypotheses are two
deterministic fourth-power inequalities for the row/kick product and the
combined source/residual stack. Both new declarations pass direct Lean
checking and their named `:olean` build on 4.34.0-rc2 with standard axioms
and no `sorry`; the canonical rate has not yet been claimed.

`InitializationZeroCutoffActualMapCanonicalCaps.lean` now discharges both
deterministic fourth-power hypotheses of that raw map-tail ledger eventually
on the logarithmic-rank, logarithmic-kick, calibrated-disk schedule. It reuses
the existing fortieth-power row/rank/kick caps and the one-eighth full-entry
trainable threshold; no new Gaussian estimate is needed. The named `:olean`
target builds under Lean 4.34.0-rc2 with only standard axioms and no `sorry`.
The next step is to instantiate the raw ledger at the selected mesh and
Taylor degree and absorb its four existing failure probabilities into the
shared inverse-log budget; this is not yet the three-way first-kick theorem.

`InitializationZeroCutoffActualMapCanonicalRawLedger.lean` performs that
canonical instantiation. At the selected logarithmic rank, calibrated
radius-seven mesh, and direct-Taylor degree, the literal map-error event above
`n^(-9)` is bounded by exactly four literal failures: full entry with the disk
outer-weight threshold, the disk event, the cubic full-source tail, and the
standardized amplitude shell. The scalar caps and Cauchy tolerance are now
discharged, not hypotheses. Direct source checking and the named `:olean`
target pass on Lean 4.34.0-rc2 with standard axioms and no `sorry`. The
remaining map-tail work is to calibrate the full-entry charge at the disk
outer threshold and absorb all four charges into the inverse-log budget.

The actual-map probability gap is now closed in
`InitializationZeroCutoffActualMapCanonicalTail.lean`. The disk outer cutoff
dominates the full-entry shared outer quantile, so full entry costs at most
`q`; the calibrated radius-seven disk event costs `q/2`; the cubic full-source
tail costs `q + n^(-2)`; and the standardized amplitude norm above the width
costs `exp(-n/4)`. The scalar absorption lemma bounds their sum by
`logarithmicTailTolerance n (D+4)` eventually. The literal correlated
actual-map field above `n^(-9)` therefore has that inverse-log tail at the
canonical rank, mesh, degree, and kick schedule. The final target and the
three-way first-kick assembly are not claimed by this result. The relevant
new files all pass direct Lean checking and the final named `:olean` build on
Lean 4.34.0-rc2, with no `sorry` and only standard axioms.

`InitializationZeroCutoffStrictComplementThreeWayUnion.lean` now transfers
the exact strict-complement identity at lower cutoff zero to the three
literal small/null/actual-map tail events. The canonical assembly in
`InitializationZeroCutoffStrictComplementCanonicalTail.lean` proves that,
**conditional on the explicitly supplied strict-reference condition and its
reference-feature-map equality**, the complete strict-complement field above
`22*n^(-1/400)` has real-measure failure at most
`3*logarithmicTailTolerance n D` eventually. The separate radius lemma absorbs
the faster null and ninth-power actual-map radii into the small-field scale.
Both new modules pass direct Lean checking and the final named `:olean` build
on Lean 4.34.0-rc2 with no `sorry` and only standard axioms. No existence of
the strict-reference condition, unconditional first-kick statement, or
stopped-dynamics assembly is claimed here.

`InitializationZeroCutoffFrozenHighCandidateFieldTail.lean` removes the
strict-reference condition from the *statement* of the canonical field-error
tail. It instantiates the existing Hilbert good-event constructor internally
and rewrites the strict-complement field error as the literal actual-minus-
frozen-high-candidate synthesis. Thus, eventually, the probability of a
discrepancy above `22*n^(-1/400)` is at most
`3*logarithmicTailTolerance n D`, without a shell or covariance hypothesis in
the theorem statement. The named `:olean` target passes on Lean 4.34.0-rc2
with no `sorry` and only standard axioms. This does **not** supply the
ridge/covariance handoff: the available shell comparison still requires its
four-times covariance scalar budget to be at most `mu`, plus the good-shell
and energy probability charges.

`InitializationPostKickStrictReferenceHilbertShellRedundancy.lean` proves that
the source-output tail is contained in the full Hilbert-source tail, so the
augmented strict-reference shell is exactly full entry minus only the
strict-complement and Hilbert-source tails. The companion
`InitializationPostKickStrictReferenceCanonicalHilbertShellTail.lean` then
instantiates the logarithmic rank, quarter-quantile Taylor degree,
renewal-scale positive cutoff, disk outer threshold, cubic Hilbert radius,
and tenth-power complement radius. Its literal shell has real probability at
least `1 - logarithmicTailTolerance n D` eventually. Both changed named
`:olean` targets pass Lean 4.34.0-rc2 with no `sorry` and only standard
axioms. This closes the good-shell probability charge for that schedule;
the available covariance bound at these radii is still too coarse to infer
`covarianceError ≤ mu/2` at a useful ridge scale.

`InitializationPositiveStrictFrozenHighCovarianceFineComparison.lean` uses
the existing high-probability positive-cutoff fine event to sharpen the
actual-versus-frozen-high covariance comparison: the high-source factor is
its finite-rank Gaussian radius, not the cubic full-source radius. The
companion `InitializationPositiveStrictFrozenHighReferenceCondition.lean`
installs the literal candidate on that same event with joint measurability
and the uniform inverse-ridge effective-dimension bound discharged. Both
named `:olean` targets pass Lean 4.34.0-rc2 with no `sorry` and only standard
axioms. The fine event already has a `10*logarithmicTailTolerance n D`
failure bound, but an eventual scalar inequality comparing this sharper
covariance error with a useful `mu/2` is not yet part of these modules.

`InitializationPositiveStrictFrozenHighCovarianceFineRate.lean` now proves
that scalar inequality on the exact schedule. The covariance error is
eventually at most `n^(-1/100)/2`, and hence at most half the manuscript ridge
`mu = manuscriptRidgeScale n (D+5) (manuscriptLambdaExponent (D+4) 1 1)`.
`InitializationPositiveStrictFrozenHighReferenceManuscriptRidge.lean` joins
this rate to the fine-event candidate constructor: eventually there is a
positive manuscript ridge and a literal strict-reference condition on the
positive-cutoff fine event with `covarianceError ≤ mu/2`, inverse-ridge
effective dimension, and the actual frozen-high feature map. Both named
`:olean` targets pass Lean 4.34.0-rc2 with no `sorry` and only standard
axioms. The existing fine-event failure bound is `10*logarithmicTailTolerance
n D`. This resolves the covariance comparison and shell probability at
the manuscript ridge, not the target reconstruction/parametrix budget or
the stopped-dynamics theorem.

`InitializationPositiveStrictFineReferenceGoodEventRidge.lean` makes the
previous two facts a single downstream handoff. Eventually, it supplies an
explicit strict-reference condition on the literal positive-cutoff fine
event, with the frozen-high candidate map, `covarianceError ≤ mu/2` at the
manuscript ridge, and real shell probability at least
`1 - 10*logarithmicTailTolerance n D`. The named `:olean` target passes Lean
4.34.0-rc2 with no `sorry` and only standard axioms. This is a genuine
high-probability reference handoff; it does not assert a residual
reconstruction or a positive-time PL bound.

The stopped-dynamics audit identified the next independent analytic scale
obligation: `InitializationPostKickRefinedSafeCorePL.lean` still requires a
scheduled lower bound for its ballwise product-tangent PL strength, together
with defect/operator and residual-transport budgets. The deterministic
stopped-trajectory and paper-horizon wiring already exists, so no new
trajectory recursion is needed before those inequalities are calibrated.

`InitializationPaperStoppedKernelScale.lean` now formalizes the manuscript's
normalized stopped-ball displacement `d_rho = 2 sqrt(n/r) rho` and perturbation
polynomial `delta_rho = 8 d_rho + 4 (L_1+1) d_rho (2 L_1+(L_1+1)d_rho)`.
At the exact paper radius with PL scale `n*mu`, Lean proves
`d_rho^2 = 128 E log(2E/epsilon)/(r mu)`: the ambient width cancels.
It also proves a linear perturbation bound on `d_rho <= 1` and reduces
`delta_rho <= mu/8` to an explicit squared scalar budget. This is the
correct deterministic scale for the kernel route, not a proof that the
canonical schedule yet satisfies the budget. The named `:olean` target passes
on Lean 4.34rc2 with only standard axioms and no `sorry`.

`InitializationPostKickNormalizedKernelTransport.lean` proves the exact
three-block decomposition of the literal pointwise normalized tangent Gram:
the constant bias block cancels in differences. For the two moving operator
blocks, it proves the exact `TT*` product-difference estimate and the
manuscript's `8d + 4u(2L+u)` bound from stated block-synthesis norm and
motion bounds. This is a proved deterministic operator calculation, not yet
an identification of the abstract block syntheses with the literal `L²`
tangent operator or a proof of their ballwise motion bounds. Its named
`:olean` target passes with standard axioms and no `sorry`.

`InitializationPostKickResidualFineFloor.lean` removes the proposed separate
random post-kick residual-floor event from the entry ridge handoff. If the
literal post-kick loss is already at most `epsilon`, capture is immediate;
otherwise `||e_1||^2 = 2 loss > 2 epsilon` supplies the floor in the
canonical ridge reconstruction budget. The resulting capture-or-PL theorem
still assumes an absolute half-ridge quadratic bound at the required
`epsilon` scale and a residual upper cap. Its named `:olean` target passes
with standard axioms and no `sorry`.

`InitializationPostKickConcreteAmplitudeBlockTransport.lean` begins the
operator-to-network identification: the literal normalized outer-feature
Euclidean synthesis has operator norm at most one at every nonzero width.
Its motion is bounded directly from the actual hidden-coordinate displacement
and a literal outer-row `L¹` envelope, using a finite Hilbert--Schmidt sum;
no covariance-closeness premise is assumed. The latter envelope is too weak
for the manuscript's sharp `d_rho` rate. The next concrete analytic bridge is
to replace it by the aggregated projected-row covariance/Hilbert--Schmidt
estimate from the manuscript. The named `:olean` target passes on Lean
4.34rc2 with no `sorry` and only standard axioms.

`InitializationSharpTargetOperatorPL.lean` replaces the old coordinatewise
stopped-ball covariance transport charge in the *deterministic PL handoff*.
It proves that a target-subspace ridge at the first-kick center, relative
alignment of each residual in the ball, and an operator-norm output-covariance
motion bound imply the literal product-tangent PL field, losing exactly that
operator error. A second theorem specializes the input to the concrete
normalized output-amplitude synthesis: if its motion is at most `d`, the PL
loss is `2d`. This uses the proved dominance of the output block by the full
tangent energy; no hidden-block transport is required for this lower bound.
The sharp ballwise `d` estimate and the residual-alignment event remain
separate analytic obligations. The edited module passes direct Lean checking
and its named `:olean` build under 4.34rc2, with standard axioms and no
`sorry`.

The sharp projected-row amplitude bridge is now implemented in
`InitializationPostKickProjectedRowAmplitudeTransport.lean`. It turns a
simultaneous quadratic bound on the initialized outer matrix into aggregate
`L²` feature motion and then into motion of the **literal** normalized
amplitude-synthesis operator. Its hidden-coordinate displacement estimate is
`(n+1)` times the squared trainable distance; the separate, weaker hidden-ball
scratch module was discarded. The initial row-truncation event would have
charged an asymptotically incompatible logarithm in the manuscript-scale
calibration, so that event is **not** used for the new scheduled theorem.

`InitializationOuterWeightUniformProjectedEnergySelfBound.lean` closes this
scale gap without another net: applying the existing fine-net inequality to
all coordinate directions self-bounds the matrix Frobenius energy, yielding a
uniform projected-energy cap of `4 * netThreshold` with only the finite-net
failure charge. `InitializationProjectedRowNetScaleBudget.lean` bounds this
threshold by `n/(2r)` when the net/failure entropy is at most `n/40`, and
`InitializationProjectedRowNetScheduledScaleBudget.lean` proves that size
condition eventually for `r = logarithmicHiddenRank R n`, `R > 0`, with
failure allocation `1/n`.

`InitializationPostKickSelfBoundAmplitudeTransport.lean` combines these
results into the manuscript-scale motion `2 sqrt(n/r) rho` for the actual
amplitude operator on **every** trainable ball, allowing sample-dependent
centers. It also transfers the bound into the target-subspace PL handoff
under the explicitly separate target-ridge and relative-residual hypotheses.
`InitializationPostKickProjectedRowScheduledAmplitudeTail.lean` gives the
corresponding eventual probability bound `1/n` on the logarithmic-rank
schedule. All six new named `:olean` targets in this chain pass locally on
Lean 4.34rc2; direct axiom checks for the new endpoint theorems show only
`propext`, `Classical.choice`, and `Quot.sound`, and the source contains no
`sorry` or custom axiom. This closes the amplitude-motion component, **not**
the still-open target-ridge, residual-alignment, or final stopped-dynamics
assembly. The project-level 94% proof-volume estimate is unchanged.

`InitializationOuterWeightSelfBoundEventMeasurable.lean` identifies the new
uniform projected-row bad event with the already measurable strict-energy
event at zero row charge. It transfers the same one-net failure budget to
the exposed non-amplitude environment, where the exact-score spectral
small-ball analysis can consume it. The edited named `:olean` target passes;
both endpoint axiom audits show only standard axioms.

`InitializationPostKickSafeRidgeSharpStoppedBallPL.lean` inserts the actual
analytic-curve-net target ridge into the new sharp amplitude-motion handoff.
It yields a concrete post-first-kick stopped-ball PL field with the manuscript
`4 sqrt(n/r) rho` charge, while keeping the analytic-net/parametrix budget
and **uniform relative-residual alignment** explicit. The named target passes
locally with no `sorry` or custom axiom; it is not a probabilistic endgame.

`FixedEntryFilterResidualRecursion.lean` starts the manuscript's alternative
to ballwise relative-residual transport. It proves the exact fixed-filter
one-step identity, finite-prefix forcing sum, and `2 ||K_m-K_1|| ||e_m||`
commutator bound for a generic real normed space. The actual `L²` residual
update, its nonlinear Taylor remainder, and the fixed entry filter's
spectral/coercivity properties are still separate. The edited named `:olean`
target passes with no `sorry` and only standard axioms. No theorem about
the final simultaneous trajectory is claimed by this recurrence alone.

`PositiveRidgeLowFilterContraction.lean` makes the existing resolvent-defined
low filter usable in that recursion: positivity alone gives operator norm at
most one, and resolvent algebra proves exact commutation with the entry
operator. Consequently its commutator at a moving operator costs at most
`2 * ||K_m-K_1|| * ||e_m||`, and its finite-prefix residual norm is bounded by
entry size plus drift and Taylor forcing. The edited named `:olean` target
passes with standard axioms and no `sorry`. Actual-network residual updates,
step contraction, and Taylor budgets remain to be inserted.

`InitializationPostKickSafeRidgeProjectedRowProbability.lean` records one
measurable intersection of the analytic-net ridge event and the new
projected-row good event. Its failure probability is the analytic-net/full-
entry budget plus `1/n`; a manuscript-schedule corollary retains the explicit
`AnalyticCurveNetHoeffdingCalibrationReadyAtRank` hypothesis. Its named target
passes with standard axioms and no `sorry`. This event ledger does not by
itself supply the relative-residual or final scalar budgets.

`InitializationPostKickSafeRidgeProjectedRowLogarithmicRankLedger.lean`
discharges that rankwise Hoeffding-calibration premise by reusing the already
proved eventual analytic-net budget. For every positive logarithmic-rank
exponent and inverse-log failure exponent, the joint actual ridge/row event
eventually has probability at least `1 - 3 * δ_n`. The curve radius and mesh
step may be width-dependent. The named target passes with standard axioms;
the separate ridge-defect, net-size, and residual-alignment inequalities are
not implied by this probability estimate.

`SimultaneousStepResidualL2TaylorIdentity.lean` removes a central placeholder
from the fixed-filter path: for the **literal simultaneous four-block GD
step**, it proves in normalized `L²` that
`e_{m+1} = e_m - eta_m n K_m e_m + R_m`. The first-variation term is proved
equal to the finite-rank tangent-operator action, and `R_m` is identified with
the actual pointwise nonlinear output error. A pointwise allowance transfers
to `L²` at no volume cost. The edited named target passes with standard
axioms and no `sorry`; the quadratic Taylor bound on this remainder from the
network's segment Hessian estimate is the next analytic input.

`ActualSimultaneousGDPositiveRidgeFilterRecursion.lean` instantiates the
fixed rational entry filter along an **actual finite simultaneous-GD
trajectory**. Its filtered `L²` residual is bounded by entry size, the
accumulated moving unnormalized tangent-operator drift, and the literal
nonlinear Taylor remainders. The exact residual update is proved, not assumed;
operator-step contraction remains an explicit hypothesis. The named target
passes with standard axioms and no `sorry`. The next closure is quantitative:
derive contraction from the scheduled Jacobian step bound and bound those
named remainders by the segment network-Hessian envelope.

`PositiveTangentStepContraction.lean` now derives that contraction for the
literal positive self-adjoint tangent operator from the scalar stability
condition `0 ≤ η` and `η ‖K‖ ≤ 2`. `SimultaneousStepNetworkTaylorQuadraticBound.lean`
turns a segment second-variation envelope into the actual pointwise and
normalized-`L²` output remainder bound `Hf η²/2`.
`ActualFixedFilterQuadraticTaylorPrefix.lean` inserts the quadratic remainder
into the finite-prefix filtered residual and bounds its sum by weighted
gradient energy under `η_m ≤ 2η∞`. These three named targets pass locally.
The more concrete stopped-ball cap and fixed-filter stopped-ball-prefix files
also compile locally, but depend on the preexisting **untracked**
`PopulationLossTrainableBallRegularity.lean` chain; they are not included in
this commit until that dependency is made available in a clean checkout.
The geometric stopped-ball conditions and final scalar calibration remain
explicit, not silently assumed.

`ActualTangentOperatorFeatureDrift.lean` identifies the unnormalized actual
tangent operator with the finite rank-one sum of its literal four-block
`L²` coordinate features. The exact moving-operator forcing in the actual
fixed-filter recurrence is thereby bounded by an explicit sum of feature
differences, without an artificial dimension factor. Its named target passes
with only standard axioms. Sharp probabilistic transport bounds for that
entire feature sum along the adaptive trajectory remain open.

The new hidden-response chain consists of
`InitializationPostKickResponseMatrixPrimitive.lean`,
`InitializationPostKickHiddenResponseTransportSplit.lean`,
`InitializationPostKickAnchoredResponseMatrixBridge.lean`,
`InitializationPostKickAnchoredResponseSegment.lean`, and
`InitializationPostKickHiddenResponseL2Transport.lean`. It identifies the
actual hidden-bias response with the anchored matrix field, proves segment
transport, and integrates the resulting hidden feature motion over source
`L²`. The last estimate is conditional on a **uniform anchored matrix-field
cap along each adaptive segment**; fixed-site Gaussian control is not a
substitute for that missing uniform event. The chain has been detached from
the preexisting untracked Gaussian-tail work and its named target passes.

`PositiveRidgeMovingCoercivity.lean` proves a generic rational-filter
replacement for the manuscript's hard high spectral projection: if the
entry low-filter residual is at most one eighth of the current residual
and the moving operator differs by at most one eighth of the entry ridge,
the moving quadratic form is at least half the ridge times residual norm
squared. `PositiveRidgeActualMovingPL.lean` identifies that quadratic form
with the literal four-block population-gradient norm and uses the
loss-above-threshold condition to turn an absolute `sqrt(eps)/8` filter
allowance into the required relative allowance. This proves the actual
deterministic capture-or-PL implication **conditional only on its displayed
low-filter and moving-kernel bounds**, not their probability or trajectory
estimates. Both named targets pass with standard axioms.

`SimultaneousStepNetworkTaylorTrackedBallCap.lean` reconstructs the concrete
row-energy/output-amplitude segment Hessian cap using only Git-tracked
lower-level envelopes. `ActualFixedFilterStoppedBallPrefix.lean` now consumes
that tracked cap in the actual fixed-filter recurrence; unlike the earlier
local variant, this pair has clean-checkout-safe imports. The stopped-ball
membership and margin premises remain explicit. `ActualFixedFilterDescentTaylorBudget.lean`
also consumes the proved half-descent telescoping lemma of `ScheduledMMNNRun`
to bound the quadratic Taylor forcing by `2 Hf etaInfinity E`, leaving the
moving-kernel term visible. Their named targets pass locally with standard
axioms. The superseded local stopped-ball variant that imported an untracked
regularity chain was removed; that preexisting regularity chain was untouched.

`ActualFixedFilterMovingDriftBudget.lean` proves that half descent keeps the
literal post-entry `L²` residual below `sqrt(2E)` and converts a finite-prefix
operator drift cap into the manuscript's `4 δ j etaInfinity sqrt(2E)` forcing
charge. `ScheduledFixedFilterTrackedCapsDescentPrefix.lean` combines the
tracked row/amplitude Hessian envelope with exact scheduled GD and telescoped
half descent, so the Taylor charge is `2 Hf etaInfinity E` without an abstract
second-variation input. `ScheduledFixedFilterFullLowResidualBudget.lean`
assembles the three sources into one bound for the **same full actual fixed
low filter**, with normalized kernel drift charged as `4 n δ j etaInfinity
sqrt(2E)`. The three named targets pass. The stopped-ball, drift, descent,
and scalar threshold conditions are still explicit inputs.

`PositiveRidgeLowFilterWidthOrder.lean` proves that scaling the operator and
ridge by the width preserves the rational low filter, then applies the
tracked Hilbert inverse-order result to compare the output covariance with
the full actual tangent operator. It transfers a strict-reference output
ridge reconstruction to the full entry low filter. The follow-on
`InitializationPostKickFullActualLowFilterEntryBudget.lean` obtains its
absolute `sqrt(eps)/32` entry threshold from `HasRidgeReconstructionBudget`,
a residual upper cap, and the displayed scalar calibration. Their named
targets pass with standard axioms. Probability and scalar compatibility of
those explicit entry inputs are not claimed by this bridge.

`InitializationPostKickMatrixQuadraticPolarization.lean` turns a uniform
signed quadratic matrix-field cap into the bilinear bound needed by the
actual hidden-response segment. The source-support version is proved in a
separate new `InitializationPostKickHiddenResponseL2SourceSupport.lean`,
preserving the previously committed theorem statement, and
`InitializationPostKickMatrixFieldSegmentToL2.lean` transfers the quadratic
cap into aggregate hidden-feature `L²` motion. Their named targets pass.
The required **uniform adaptive** Gaussian matrix-field event is not proved:
the tracked projected-row second-moment event does not imply the needed
fourth-moment scale. At the manuscript's first-kick amplitude displacement,
using only the second moment loses a factor on the order of `sqrt(n)`.

`ScheduledFixedFilterCaptureOrPLPrefix.lean` now consumes the three explicit
`sqrt(eps)/32` charges, the normalized drift cap `delta ≤ mu/8`, and the
actual finite-prefix conditions to prove at **every** index through `N`:
either loss is at most `eps`, or the literal four-block gradient obeys
`n mu * loss ≤ gradientNormSq`. This is the deterministic capture-or-PL
gate in the manuscript's fixed-filter route. Its named target builds with
standard axioms. It does not itself establish the stopped-ball premises,
entry event probability, or a finite-horizon capture theorem.

`ScheduledFixedFilterCaptureHorizon.lean` now converts that capture-or-PL
alternative and finite-prefix half descent into the actual `HitsBy` result
at `paperHorizon`. It also states the complete deterministic fixed-filter
hitting theorem with entry, drift, Taylor, and stopped-ball conditions
explicit. `InitializationPostKickFullActualLowFilterRunBridge.lean` identifies
the literal post-first-kick filter with the initialized scheduled run's
frozen entry filter and transfers the numerical entry bound to that theorem's
premise. Their named targets pass with standard axioms. A separate stopping
argument still has to derive the prefix ball and descent facts from local
spatial envelopes, and the event and scalar inputs still need probability
and schedule calibration.

`InitializationPostKickRowFourthMatrixCap.lean` proves that directional
fourth moments of the initialized outer rows and the adaptive amplitude
increment's squared norm bound the sine-weighted matrix field uniformly in
the hidden phase. `InitializationPostKickAmplitudeSplitMatrixFieldBridge.lean`
splits the post-kick field into the initialized-amplitude Gaussian field and
that adaptive increment, then feeds their two caps into the already verified
source-`L²` hidden-response transport. Both targets pass. No high-probability
uniform initialized-field or row-fourth event is claimed; these are now the
precise analytic inputs still missing for the hidden-block transport.

`InitializationPostKickFullActualLowFilterHorizon.lean` applies the fixed-filter
capture theorem to the literal initialized run, retaining the exact entry
reconstruction and stopped-path premises. `ScheduledFixedFilterStoppedPathClosure.lean`
then proves the accepted-iterate/half-descent induction from local step and
candidate Taylor estimates; `ScheduledFixedFilterSpatialLocalHorizon.lean`
localizes the operator, drift, and second-variation premises to the accepted
ball. `ActualTangentOperatorStoppedBallNorm.lean` proves that the actual full
population tangent-operator norm is bounded by the stopped-ball diagonal
kernel envelope; `ScheduledFixedFilterDiagonalEnvelopeHorizon.lean` uses this
to discharge the spatial operator-norm premise. These are deterministic
finite-horizon `HitsBy` theorems, **not** the common high-probability event assembly.
The initialized horizon and stopped-path files were individually verified
locally with only standard axioms; the diagonal-envelope named target also
passes. The remaining local inputs include moving-operator drift, second
variation, and a candidate-step margin.

`FiniteSourceSmallCovarianceRidgeObstruction.lean` verifies a quantitative
limit of the existing strict-reference route: if a reference covariance norm
is at most `mu²` and `0 < mu ≤ 1/2`, its half-ridge target energy is **at
least** the target's full squared norm. Thus that small-covariance schedule
cannot by itself yield a vanishing target ridge charge for a fixed nonzero
target. The named target passes with standard axioms. The population-Gaussian
parametrix modules provide a different reference candidate, but their current
safe calibration gives a bounded defect, not the inverse-logarithmically
vanishing defect and common-event actual-covariance comparison needed by
`HasRidgeReconstructionBudget`. This is a substantive analytic gap, not a
missing Lean simplification.

`ScheduledFixedFilterLossControlledStepMargin.lean` now derives the literal
complete-step radius at an accepted iterate from its current loss bound and
the scalar budget `4 etaInfinity² (2 Kball E) ≤ stepRadius²`.
`ScheduledFixedFilterLossStoppedPathClosure.lean` bootstraps ball acceptance
and `loss ≤ E` jointly, so using the loss to prove the step margin is not
circular. It exports finite-prefix step and half-descent bounds from that
budget and the local candidate-Taylor estimate. Both named targets pass with
standard axioms. The moving-operator drift, second-variation, candidate-
Taylor, and entry probability estimates still have to be supplied on one
common initialized event.

`InitializationOuterRowTruncatedFourthHoeffding.lean` proves the Gaussian
fourth moment for one projected outer row and an unconditional Hoeffding tail
for the sum of its truncated fourth powers in one fixed direction. The named
target passes with standard axioms. This is **not** the uniform directional
fourth-moment event: the sphere-net interpolation and removal of truncation
remain separate probability steps.

`InitializationOuterRowTruncatedFourthFiniteNetTail.lean` unions that
fixed-direction Hoeffding estimate over the existing explicit finite sphere
grid, paying at most `(8r+1)^r` in the probability charge.
`InitializationOuterRowUniformTruncationEvent.lean` reuses the tracked all-row
energy tail to give one direction-independent event on which every unit-row
projection stays inside the truncation threshold; there the actual and
truncated fourth-power sums coincide. Both named targets pass with standard
axioms. These results still require ℓ⁴-net interpolation before they imply
the fully uniform row-fourth event used by hidden-feature transport.

`InitializationOuterRowFourthL4NetInterpolation.lean` supplies that
deterministic step: for `r ≥ 16`, a fourth-moment cap `B⁴` on the existing
sphere grid implies `((8/7) B)⁴ (sum_i u_i²)²` in every direction. It
uses the Euclidean-to-finite-ℓ⁴ row-projection operator norm, absorbing the
net approximation with only a dimension-free factor. The named target
passes with standard axioms. `InitializationOuterRowAllUnitFourthTail.lean`
then combines this interpolation, the fixed-grid truncated Hoeffding tail,
and the direction-independent row-energy truncation event. It gives an
**unconditional probability bound** for the existence of any unit direction
violating the interpolated fourth-moment threshold, at the sum of the two
explicit failure charges. Its named target also passes with standard axioms.
Numerical calibration of the threshold and its use in the shared post-kick
event remain open; this event alone does not supply the initialized-amplitude
Gaussian matrix-field cap.

`InitializationOuterRowFourthPostKickMatrixBridge.lean` converts the
uniform fourth-moment good event into the exact homogeneous `hfourth`
premise of the post-kick adaptive-amplitude matrix-field cap, with its
explicit failure bound and scale. `InitializationPostKickMatrixFieldFixedSiteGaussianTail.lean`
independently proves the two-sided Gaussian tail for the **initialized**
amplitude matrix field at one deterministic site and direction, with an
exact variance proxy bounded by the directional outer-row fourth moment.
Both named targets pass with standard axioms and have clean-checkout-safe
imports. The latter does not condition on random outer rows or provide a
uniform event over the adaptive hidden-value ball: a conditional-law or
equivalent independent-block transfer, a finite site-direction net, and
an off-net modulus remain required before the initialized-field input of
the hidden-response bridge is discharged.

`InitializationOuterRowAllUnitFourthScalarCalibration.lean` now splits any
failure allowance `0 < δ ≤ 1` equally between the row-energy and finite-net
charges and proves the all-unit fourth event at its explicit truncation and
Hoeffding thresholds. It also specializes to inverse-logarithmic failure
`δ = (log n)^(-D)`. The edited named target passes with standard axioms. Its exact
finite-width formula is formalized, while the asymptotic comparison of the
threshold with `n/r²` on the logarithmic-rank schedule is not yet a Lean
theorem.

`InitializationPostKickMatrixFieldOffNetModulus.lean` supplies a deterministic
joint site/direction modulus under unit outer-row energy and an amplitude
energy cap. Its named target passes with no `sorry` and tracked imports.
It is a tool for a later site-direction net, not itself a uniform Gaussian
event.

`InitializationPostKickMatrixFieldRandomEnvironmentTail.lean` uses the
tracked amplitude/non-amplitude independence and conditional-distribution
machinery to lift the fixed-site Gaussian field tail to **random outer rows
and phases** at a deterministic hidden site and direction. The probability
charge is the complement of a measurable environment variance-good event
plus the explicit frozen Gaussian exponent. Its named target passes with
standard axioms. This removes the fixed-environment restriction at one site;
it does not yet prove the chart-wide initialized-field event or permit an
adaptive site without the net and modulus step.

`InitializationOuterRowAllUnitFourthLogRankTolerance.lean` proves that the
calibrated fourth-moment net tolerance is eventually no larger than one
Gaussian variance-squared baseline at polylogarithmic hidden rank. The
follow-on `InitializationOuterRowAllUnitFourthManuscriptThreshold.lean`
therefore proves the manuscript's literal all-unit threshold `2n/r²` with
inverse-logarithmic failure probability. The intermediate request for a
`2n * (outerWeightVariance r)²` threshold was rejected: it lies below the
Gaussian fourth-moment mean and is not the manuscript's claim. Both named
targets pass with standard axioms.

`InitializationPostKickHiddenSiteBallGrid.lean` gives an explicit indexed
grid covering every Euclidean hidden-value ball at any positive mesh.
`InitializationPostKickFineUnitSphereGrid.lean` gives an arbitrary-mesh
indexed unit-direction grid with explicit cardinality. The verified
`InitializationPostKickMatrixFieldFineGridTransfer.lean` combines these
with the off-net modulus: a bound `T` on all paired nodes yields `T+H`
throughout the ball after choosing its explicit scale-tuned mesh. This
avoids the too-large `sqrt(n)/sqrt(r)` direction error from the coarse
fixed sphere grid, at the cost of a larger finite-grid entropy budget.

`InitializationPhysicalAmplitudeEnergyShell.lean` converts the existing
standardized-amplitude shell to the physical initialized energy bound
`sum_k A₀,k² ≤ B²`, the amplitude premise used by the fine-grid transfer.
Its named target passes with standard axioms. These deterministic inputs do
not yet supply a probability bound at adaptive sites: the conditioned
finite-grid union, measurable row-good environment, entropy calibration,
and uniform-ball event assembly remain in progress.

`InitializationPostKickMatrixFieldFiniteGridTail.lean` now integrates a
Gaussian amplitude tail over arbitrary finite deterministic site and
direction families inside the common non-amplitude conditional kernel. It
charges the exceptional environment **once**, not once per grid node, and
has an explicit hidden-site-grid instance. The named target passes with
standard axioms. Its exact-proxy exponential premise is not derivable from
a mere variance upper bound when the exact proxy is zero, because Lean's
total division makes `exp (-T² / 0)` vacuous. The separately verified
`InitializationPostKickMatrixFieldPositiveVarianceTail.lean` repairs the
fixed-site input by enlarging the sub-Gaussian MGF variance to any positive
upper bound; the corresponding finite-grid positive-variance variant is in
progress.

`InitializationPostKickMatrixFieldUniformBallTail.lean` combines the finite
grid union, scale-tuned off-grid transfer, and physical-amplitude shell into
a probability bound for the existence of a bad site anywhere in the hidden
ball, including a site chosen adaptively from initialization. Its exact-
proxy version passes the named target with standard axioms. The statement
still displays a measurable environment exception and amplitude-shell
failure, and charges the environment exception twice through a simple
outer union; the zero-proxy-safe variant and scalar budget remain open.

`InitializationOuterRowFourthEnvironmentEvent.lean` defines the common
non-amplitude row-norm/fourth-moment good event, proves it measurable and
identifies its exact pullback to initialization coordinates. The old
coordinate-union row-norm bound at level one was too weak to make this event
high probability. `InitializationOuterRowEnergyChiSquareTail.lean` instead
uses the product Gaussian squared-norm Laplace transform to prove an
`exp (-r/8)` one-row charge and an `n exp (-r/8)` all-row charge. For rank
exponent `R ≥ 2`, the combined row-good event consequently has at most
`2 (log n)^(-D)` failure eventually. Both named targets pass with standard
axioms. `InitializationPostKickMatrixFieldEnvironmentVarianceCap.lean`
then proves that this event bounds every matrix-field variance, at every
site and unit direction, by the positive scalar `2/(3r²)`; its named
target also passes with standard axioms.
