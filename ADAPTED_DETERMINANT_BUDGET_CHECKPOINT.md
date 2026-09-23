# Adapted determinant budget checkpoint (2026-09-23)

`InitializationKernelAdaptedChordGridScaledFactorialBudgetSlack.lean` closes the
scalar determinant-error calibration: a common tolerance
`a ≤ min 1 (d / 10000000000)` bounds the six zero-Taylor-error terms, and a
finite Taylor degree then meets the determinant budget. A second theorem
selects the source and kernel meshes automatically from the remaining
profile-deviation and energy-tail bounds.

The named Lake target builds under Lean 4.34.0-rc2. Its three declarations
use only standard axioms. This is not the unconditional manuscript theorem.
The next quantitative step is to prove the profile-deviation and energy-tail
bounds simultaneously at logarithmic rank, with a failure budget small enough
to survive the endpoint-grid cardinality factor.

## Logarithmic-rank slack follow-up

`InitializationLogarithmicRankSourceProfileSlack.lean` now gives fixed positive
relative-band parameters whose profile deviation is eventually below any
specified positive tolerance. The new
`InitializationKernelAdaptedChordGridScaledFactorialLogarithmicSlack.lean`
combines this with the compiled width-energy decay and the mesh/degree
selector above. For every positive reference determinant floor and every
sufficiently large width, finite meshes and a Taylor degree satisfy the
adapted determinant comparison budget. The amplitude functions may vary with
width.

Both named targets build and their five declarations use only standard
axioms. The remaining probability problem is to choose the Gaussian entry
budget and relative-band charge so that the endpoint-grid union bound has
the manuscript inverse-logarithmic rate. The reference determinant floor
must also be inserted into this schedule theorem; the unconditional main
theorem remains open.

## Fixed endpoint grid

`InitializationKernelAdaptedChordGridFixedResolution.lean` now selects the
endpoint grid from the uniform positive reference determinant floor. Its
resolution is independent of width and satisfies the exact `1600 / N` mesh
condition in the compactified fifth-singular-margin theorem. Therefore the
endpoint-grid cardinality is a fixed factor: the per-node `20 / n` cosine
charge is not inflated by an `n²` grid. The named target builds and both
declarations use only standard axioms. Probability-rate calibration remains
open.

`InitializationKernelAdaptedChordGridCosineRate.lean` separately proves that
the exact fixed-grid cosine-image charge, including its `((N+1)^2)` factor,
is eventually below every inverse-logarithmic tail tolerance. This removes
the only `1/n` term from the unresolved rate ledger. Its named target builds
and both declarations use only standard axioms.

`InitializationKernelAdaptedChordGridScaledFactorialHoeffdingRate.lean`
normalizes the exact source and weighted-sine terms in the calibrated
factorial node charge to their exponential-width forms. By reusing the
earlier adapted-grid rate theorem, it proves their sum remains below every
inverse-logarithmic tolerance after multiplication by the fixed endpoint-
grid cardinality. The named target builds and all three declarations use
only standard axioms. The full combined failure budget, including Gaussian
entry and relative-band charges, has not yet been closed.

## Combined real-valued failure budget

`InitializationKernelAdaptedChordGridScaledFactorialChargeReal.lean` identifies
the exact extended-real node ledger with the `ofReal` of one nonnegative
scalar expression. At logarithmic rank and fixed endpoint resolution, it
combines the shared Gaussian-entry quantile, logarithmic-rank reference-mesh
relative-band estimate, hidden-row width-energy charge, and the earlier
cosine and local Hoeffding rates. The complete scalar node charge times the
fixed grid cardinality is eventually below any inverse-logarithmic target.
The mesh-cardinality module also needed an explicit radius-envelope import
and two algebraic `convert` steps for a reproducible targeted build.

Both named targets build under Lean 4.34.0-rc2, and the new theorems use only
standard axioms. The same module now transfers the scalar rate to the exact
`ENNReal` node charge multiplied by the endpoint-grid cardinality; its
targeted build and axiom audit pass. The remaining connector is to discharge
the grid-event probability theorem's deterministic hypotheses at the
scheduled parameters, then combine that event with the positive reference
determinant floor and the singular-margin theorem.
This checkpoint does not prove the unconditional manuscript theorem.

## Matched explicit deterministic schedule

`InitializationKernelAdaptedChordGridScaledFactorialExplicitBudget.lean`
strengthens the deterministic budget construction without changing the
earlier theorem: it exposes the constant source mesh
`ceil(8/a)+1` and the explicit width-dependent reference kernel mesh.
At logarithmic rank, fixed admissible relative-band parameters eventually
admit a Taylor degree meeting the determinant comparison budget with exactly
these mesh choices. These are the choices already covered by the calibrated
fixed-grid failure-rate theorem. The named target builds and all new theorem
declarations use only standard axioms.

The next connector must apply the grid-event tail theorem using this schedule,
including its Gaussian-threshold, rank, and reference-floor side conditions.

## Scheduled grid-event probability

`InitializationKernelAdaptedChordGridGaussianQuantileAdmissibility.lean`
proves the shared trainable Gaussian quantile satisfies the centered-amplitude
condition `(n+1)H ≥ 1`; it also packages eventual positivity, rank, and
small-budget facts. `InitializationKernelAdaptedChordGridScaledFactorialScheduledTail.lean`
then combines those facts with the fixed positive reference determinant floor,
the matched explicit mesh-and-degree schedule, and the calibrated `ENNReal`
failure rate. For every inverse-logarithmic exponent, the actual-section
adapted determinant endpoint-grid event has failure probability below that
rate at all sufficiently large widths, with an existential finite Taylor
degree at each width. Both named targets build and all new declarations use
only standard axioms.

This closes the adapted determinant grid-event probability ledger, not the
manuscript theorem. The next step is to transport the event to a uniform
fifth singular-value margin and then through the stopped dynamics argument.

## Width-independent continuum fifth margin

`InitializationKernelAdaptedChordGridScheduledSingularMargin.lean` applies the
existing grid-to-continuum determinant theorem on the almost-sure unit inner-
frequency support event. A positive fifth singular-value floor can be chosen
independently of width; at every sufficiently large logarithmic-rank width,
some finite Taylor degree has uniform compactified-chart margin failure
probability below any prescribed inverse-logarithmic target. The named target
builds, and both new theorem declarations use only standard axioms.

The margin event is not separately proved measurable here; the proof bounds
its complement as a measurable grid failure plus an almost-sure null set.
The stopped-dynamics and final manuscript-theorem connectors remain open.

## Fixed-grid conditional uniform small ball

`InitializationKernelAdaptedChordScheduledGridSmallBall.lean` applies the
uniform reference-cosine small-ball theorem on the arbitrary fixed grid
selected by the calibrated schedule. It uses the grid determinant event for
the fifth singular margin and derives the zero-amplitude residual-offset cap
from the exposed output-bias bound and the target coefficient envelope. Its
named target builds and the new declaration uses only standard axioms.

This is a fixed-environment conditional amplitude estimate, not yet the
joint initialization probability. The latter needs a measurable joint
small-ball event and transport through the established environment/amplitude
conditional law, plus a calibrated output-bias event charge.

## Measurable good-environment ledger

`InitializationKernelAdaptedChordScheduledGoodEnvironment.lean` defines the
measurable intersection of the scheduled determinant grid event, unit inner-
frequency support, and a strict output-bias cap. The full-entry shared
quantile controls the bias failure, while frequency support has zero failure
charge. With one inverse-logarithmic exponent of budget slack, the complete
good-environment failure probability is eventually below any prescribed
inverse-logarithmic target. The named target builds and all three new
declarations use only standard axioms.

The remaining global small-ball step is joint measurability of the uniform
weighted-field bad event and transport of the fixed-environment bound through
the already-proved environment/amplitude conditional law. No stopped-path
conclusion follows yet.

## Joint measurability of finite weighted-field nets

`InitializationFrozenReferenceCosineCompactifiedFieldMeasurability.lean`
identifies each coordinate of the exact finite reference-cosine field with a
literal source integral. Its integrand is jointly measurable in the exposed
non-amplitude environment and standardized output amplitude. Consequently,
the field and its norm sublevel are jointly measurable at each fixed chord
endpoint, as is the union over any finite endpoint net. The named target
builds under Lean 4.34.0-rc2 and the new coordinate identity and finite-net
event use only standard axioms.

This is the measurable event needed for a finite-net conditional-law
transport. The continuum existential small-ball event is not yet proved
measurable; an economical route is to bound it by a measurable finite-net
cover together with the residual-norm tail, then apply the conditional law to
those measurable components. This module does not claim the global small-ball
estimate or the final manuscript theorem.

## Global finite-net conditional transport

`InitializationKernelAdaptedChordFiniteNetGlobalSmallBall.lean` applies the
existing constant conditional law of standardized amplitudes to the jointly
measurable finite-net event. On the scheduled good-environment set, every
finite-net event is contained in the continuum fiber event already bounded by
the calibrated cubic small-ball theorem. The resulting global initialization
bound charges the good-environment complement once and then adds the same
inverse-log residual-norm charge and cubic term. The named target builds and
the theorem uses only standard axioms.

The continuum existential event is still outside this theorem. The remaining
bridge is a measurable finite-net cover of that event on a residual-norm cap,
with a separately measurable and controlled residual-norm failure event;
then the finite-net theorem can be applied without claiming measurability of
the continuum event itself.

## Joint residual-norm event and global failure charge

`InitializationFrozenResidualNormJointMeasurability.lean` expresses the exact
unmultiplied residual `L²` norm squared as the source integral of the raw
frozen residual squared. A reusable raw-residual measurability lemma was
extracted into the preceding field-measurability module. This proves joint
Borel measurability of the residual-norm cap in environment and standardized
amplitude. The existing fixed-fiber inverse-log norm tail now transports
through the constant amplitude conditional law, charging the scheduled good-
environment complement once. Both edited targets build under Lean 4.34.0-rc2;
the new event and global tail declarations use only standard axioms.

The remaining continuum connector is the deterministic chart covering:
on the residual-norm cap and frequency-support event, a small field value
at any endpoint implies a small value at a node of the canonical finite
grid. Combining that inclusion with the two global charges requires care
with the endpoint threshold and with avoiding duplicate environment charges.

## Continuum weighted-field small-ball bound

`InitializationKernelAdaptedChordContinuumFiniteNetCover.lean` applies the
existing pathwise compactified-grid covering lemma to the actual finite
reference-cosine field. It keeps the determinant grid resolution and the
small-ball covering resolution independent. On the good environment and
residual-norm cap, a value at most `u` anywhere in the continuum chart forces
a value at most `3u/2` on an explicit finite node. The resulting global
initialization probability is bounded by three good-environment failure
charges, two inverse-log residual charges, and the calibrated cubic term at
`3u/2`. This is a valid continuum-event measure bound even though the
continuum event itself has not been proved Borel measurable. The named target
builds and both new theorems use only standard axioms.

The three environment charges are proof bookkeeping from separate conditional
transports; they can be absorbed by the scheduled inverse-log budget after
choosing slack, or reduced by a later single-transport refactor. The next
connector should instantiate the canonical chart mesh and the scheduled
good-environment failure rate, then transfer this field bound to the exact
manuscript score and stopped dynamics. None of those final steps is claimed
here.

## Canonical chart mesh and scheduled continuum tail

`InitializationKernelAdaptedChordContinuumCanonicalMesh.lean` removes the
auxiliary chart-grid parameter by using the standard
`ceil (8 * residualRadius / u)` mesh. It then combines the scheduled
good-environment theorem at one extra inverse-log power with the continuum
bound above. At logarithmic rank, a positive fifth-margin parameter is
independent of width; for all sufficiently large widths there is a finite
Taylor degree for which the continuum weighted-field small-ball probability
is at most the requested inverse-log tolerance plus its explicit cubic
term. The three good-environment and two residual charges are absorbed by
the extra inverse-log power. The named target builds under Lean 4.34.0-rc2;
both new declarations use only standard axioms.

This is still a weighted-field statement, not the exact score or a stopped-
dynamics theorem. An explicit shrinking `u(n)` and bound on the displayed
cubic coefficient are needed before claiming a pure inverse-log small-ball
rate. The score comparison and the final dynamical bridge also remain open.

## Radius-normalized pure inverse-log continuum tail

`InitializationKernelAdaptedChordCubicCalibration.lean` chooses the
deterministic threshold `u = q / (8 * (1 + radius))`, where `q` is the
inverse-log tolerance at exponent `D + 1` and `radius` is the explicit
Gaussian-bias-plus-residual radius. The residual radius is at least one half
eventually, so this threshold lies in the admissible range and the cubic
factor `radius² * (3u/2)³` is at most `q`. A final one-power inverse-log
absorption yields a strict pure inverse-log probability bound for the
continuum weighted-field event. The named target builds under Lean 4.34.0-rc2;
the headline theorem uses only standard axioms.

This closes the explicit cubic-coefficient calibration for the weighted
reference field. It does not yet transfer the bound to the exact manuscript
score or establish the stopped-dynamics conclusion.

## Conditional coefficient-energy to reference-field bridge

`InitializationKernelAdaptedChordEnergyToFieldBridge.lean` makes the
covariance perturbation comparison usable at every compactified chord
endpoint. On the existing centered-covariance good event and a residual norm
cap `L`, literal conditional coefficient energy at most `t` implies weighted
reference-field norm squared at most `3 * (t + radius * L²)`. A continuum
measure inequality covers an existential coefficient-energy sublevel by the
covariance-failure event, residual-norm overflow, and the corresponding
reference-field small-ball event. The same endpoint and amplitude are used
throughout; no independence or Borel measurability of a continuum existential
event is assumed. The named target builds under Lean 4.34.0-rc2 and both new
theorems use only standard axioms.

The failure charges still need width-uniform global estimates, and the
coefficient-energy-to-literal-score comparison must then be scheduled with
the nonlinear remainder and post-kick dynamics. This module does not claim
those steps are complete.

## Continuum compactified residual overflow

`InitializationKernelAdaptedChordResidualOverflow.lean` proves that unit
inner-frequency support makes every compactified chord section an `L²`
contraction of the unmultiplied frozen residual. Consequently, an overflow
at any continuum endpoint is covered by the scheduled environment failure
or the unmultiplied residual-norm failure. The existing global inverse-log
tail bounds the latter, giving two environment charges plus one inverse-log
charge for the entire continuum overflow event. The named target builds
under Lean 4.34.0-rc2; both declarations use only standard axioms.

This closes the residual-overflow charge in the preceding exact-energy
cover. The covariance-good-event failure charge is handled by the next
module. The literal-score and stopped-dynamics bridges remain open.

## Global centered-covariance failure charge

`InitializationFrozenCenteredCovarianceGramEnergy.lean` replaces the
environment-dependent orthonormal-basis matrix energy by a finite Gram sum
of pairwise frozen-cosine inner products. It proves equality with the
existing coordinate energy and joint measurability in the non-amplitude
environment and standardized output amplitude.
`InitializationFrozenCenteredCovarianceGramGlobalTail.lean` identifies each
fibre of the measurable Gram bad event with the existing covariance-good
event complement. Conditional independence and the fixed-fibre Markov bound
then give the full-initialization failure charge
`ENNReal.ofReal (((2 / 9) * n⁻¹) / radius²)` for positive `radius` and
nonzero `n`. Both named targets build under Lean 4.34.0-rc2, and the
measurability, energy-equivalence, and global-tail declarations use only
standard axioms.

This closes the remaining *individual charge* in the exact-energy continuum
cover. The following modules assemble and schedule these charges. This is
not yet an unconditional literal-score tail or stopped-dynamics proof.

## Assembled exact-energy continuum charge

`InitializationKernelAdaptedChordExactEnergyGlobalTail.lean` now combines
those three charges in a single full-initialization bound for the exact
compactified coefficient-energy sublevel. Its hypotheses expose the sole
threshold compatibility needed for the field reduction:
`3 * (t + radius * L²) ≤ u²`, with
`L = B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D`.
The resulting bound is the covariance Markov charge plus two scheduled
environment-failure charges, one inverse-log residual charge, and the
reference-field small-ball charge. The named target builds under Lean
4.34.0-rc2 and the theorem uses only standard axioms.

The next module supplies an eventual width-dependent choice of `radius`,
`t`, and `u` satisfying this compatibility; the subsequent modules allocate
all probability charges at one common choice. The literal-score and
stopped-dynamics bridges remain open.

## Quarter-power covariance and exact-energy threshold schedule

`InitializationFullEntryGaussianTrainableUniformBound.lean` proves that the
shared trainable-coordinate Gaussian quantile is eventually at most `2` at
logarithmic hidden rank. `InitializationFullEntryResidualLogarithmicRadiusBound.lean`
then bounds the full residual radius by
`(3 + target.coefficientSum + D₂) * log n`.
`InitializationKernelAdaptedChordCovarianceRate.lean` proves that the global
covariance Markov charge at radius `n⁻¹ᐟ⁴` beats any fixed inverse-logarithmic
tolerance and establishes the scalar field-threshold budget from that
logarithmic radius envelope.
`InitializationKernelAdaptedChordExactEnergySchedule.lean` combines them:
with `u = (log n)⁻ᴰ / (8 * (1 + L))` and `t = u²/6`, eventually
`3 * (t + n⁻¹ᐟ⁴ * L²) ≤ u²`. The named target builds under Lean 4.34.0-rc2;
the four audited headline declarations use only standard axioms.

This supplies the missing *threshold compatibility*. The next two modules
allocate the field, environment, residual, and covariance charges at one
common index. The literal-score and stopped-dynamics bridges remain open.

## Common-index exact-energy budget interface

`InitializationKernelAdaptedChordExactEnergyBudget.lean` proves that, for all
sufficiently large widths, any one index `M` carrying both the scheduled
environment failure bound at exponent `D + 3` and the reference-field
small-ball bound at exponent `D + 1` yields an exact compactified
coefficient-energy sublevel tail strictly below `(log n)⁻ᴰ` at threshold
`u²/6`. It uses the quarter-power covariance schedule, the residual tail at
exponent `D + 3`, and one-power inverse-log absorption for five charges.
The named target builds under Lean 4.34.0-rc2 and the theorem uses only
standard axioms.

The next module supplies the same `M` for both bounds. The literal-score and
stopped-dynamics bridges remain open.

## Unconditional exact-energy continuum tail

`InitializationKernelAdaptedChordSharedLogarithmicTail.lean` obtains one
fixed grid and, eventually, one common index `M` carrying both the
scheduled environment failure bound and the continuum weighted-field
small-ball bound at the budget-interface exponents.
`InitializationKernelAdaptedChordExactEnergyUnconditionalTail.lean` composes
this witness with the exact-energy budget theorem. For every `R ≥ 2`,
`D ≥ 0`, and trigonometric target, it proves that eventually some `M` has
full-initialization probability strictly below `(log n)⁻ᴰ` for an exact
compactified coefficient-energy sublevel at the explicit threshold
`u²/6`, where
`u = (log n)⁻⁽ᴰ⁺²⁾ / (8 * (1 + L))` and `L` is the scheduled full-entry
residual radius. Both named targets build under Lean 4.34.0-rc2; the two
audited headline theorems use only standard axioms.

This is an unconditional coefficient-energy tail, not yet a theorem for the
literal initialization score, the actual post-kick geometry, or the stopped
training trajectory. Those transfers remain separate proof obligations.
