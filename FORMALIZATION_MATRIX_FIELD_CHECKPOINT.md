# Initialized matrix-field checkpoint (2026-09-25)

The following named Lean 4.34.0-rc2 targets passed local `.olean` builds with
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no
`sorryAx`:

- `InitializationPostKickMatrixFieldFiniteGridPositiveVarianceTail`: a
  conditional finite-grid Gaussian union at one strictly positive variance
  cap, valid even when an exact site variance is zero.
- `InitializationPostKickMatrixFieldUniformBallPositiveVarianceTail`: a
  deterministic fine-grid transfer and the resulting uniform hidden-ball tail.
- `InitializationPostKickMatrixFieldConcreteUniformTail`: specializes the
  variance and row-norm assumptions to the manuscript's measurable outer-row
  fourth-moment event.
- `InitializationPostKickFineGridEntropyCalibration`,
  `InitializationPostKickFineGridGaussianCharge`,
  `InitializationPostKickFineGridVarianceCharge`, and
  `InitializationPostKickMatrixFieldGaussianThreshold`: bound the paired-grid
  cardinality by `n^(15r)` under explicit mesh/radius conditions and choose an
  explicit Gaussian threshold of order `sqrt(log n / r)` whose grid charge is
  at most the requested inverse-logarithmic tolerance.

This is **not** the manuscript's full uniform initialized-field lemma. The
first vector field remains to be assembled; the amplitude-shell inverse-log
tail and the scheduled radius/mesh conditions still need to be joined to the
concrete matrix-field probability theorem. The target-ridge, common-event,
and stopped-trajectory conclusions of the main theorem remain open. Named
target verification does not certify the current dirty worktree or a full
project build.

## Logarithmic schedule and first-field front

The `InitializationStandardizedAmplitudeEnergyShellLogThreshold` and
`InitializationStandardizedAmplitudeEnergyShellLogTail` targets now give the
explicit radius `sqrt(4 log n)`, a shell-failure bound `2/n^5`, and an eventual
inverse-logarithmic tail. `InitializationPostKickFineGridLogarithmicSchedule`
proves the corresponding calibrated mesh floor and `n^(15r)` paired-grid
cardinality for `r = ceil((log n)^R)`, while
`InitializationPostKickMatrixFieldScheduledGridCharge` instantiates the
positive-variance Gaussian charge at that schedule. These named targets pass
Lean 4.34.0-rc2 with standard axioms and no `sorryAx`.

`InitializationPostKickFirstFieldFixedSite` establishes the conditional
Gaussian law and exact fixed-site projection variance of the manuscript's
first vector field. It also proves the `2/(9r)` variance cap **assuming** the
manuscript's row-covariance quadratic bound. This target passes the same local
gate, but the row-covariance premise has not yet been replaced by a concrete
good-environment event, and neither the vector-field finite union nor the
uniform hidden-ball tail is yet assembled.

## Uniform matrix-field probability assembly

`InitializationPostKickMatrixFieldScheduledUniformTail` now combines the
literal outer-row fourth-moment event, the standardized-amplitude shell,
the positive-variance finite-grid Gaussian union, and the deterministic
off-grid transfer. At `r = ceil((log n)^R)` with `R ≥ 2`, it proves eventually
that the probability of a matrix-field cap failure anywhere in the hidden
ball of radius `2n^5` is at most `6 (log n)^(-D)`. The hidden site may depend
on the initialized sample. The named Lean 4.34.0-rc2 target passes with no
`sorryAx` and only the standard axioms. This closes the probability side of
the **second** initialized field at the explicit threshold
`sqrt((4/3)(D+16) log n / r) + 1/n`; it does not yet prove the first-field
supremum or the final network-training theorem.

## First-field variance and off-grid bridge

`InitializationPostKickFirstFieldFourthVarianceCap` derives a strictly positive
`1/r` fixed-site Gaussian variance cap from the concrete all-unit outer-row
fourth-moment event, using finite Cauchy--Schwarz. Its fixed-site absolute-tail
theorem enlarges the variance proxy before applying the Gaussian estimate, so
zero exact variance causes no division issue. Independently,
`InitializationPostKickFirstFieldOffNetModulus` proves that the anchored first
response changes by at most `sqrt(n) * sqrt(E)` times the sum of hidden-site
and direction distances on the row-norm and amplitude-energy events. Both
named Lean 4.34.0-rc2 targets pass local `.olean` builds with standard axioms
and no `sorryAx`. These are the inputs for the still-open first-field finite
grid union and uniform-ball probability theorem; they do not close the
initialized-field event or the final first-hitting theorem by themselves.

## Scheduled uniform first-field probability

`InitializationPostKickFirstFieldFiniteGridTail` integrates the conditional
Gaussian finite-grid union over the exposed non-amplitude environment, charging
the row-good complement once. `InitializationPostKickFirstFieldBallGridTransfer`
passes from deterministic site/direction nodes to the whole ball using the
physical amplitude-energy shell. The scalar threshold and schedule modules
select `sqrt(2 (D+16) log n)` and pay the paired-grid entropy at the positive
`1/r` variance cap.

`InitializationPostKickFirstFieldScheduledUniformTail` proves that for
`r = ceil((log n)^R)` with `R ≥ 2`, the probability of a first-field cap failure
anywhere in the hidden ball of radius `2n^5` is eventually at most
`6 (log n)^(-D)`, at threshold `sqrt(2 (D+16) log n) + 1/n`. The hidden site and
unit test direction may depend on the initialized sample. All six new
first-field named `.olean` targets passed locally under Lean 4.34.0-rc2; the
headline theorem's axiom audit found only the standard axioms. This closes the
first-field whole-ball probability front at the inverse-log rate used by the
main theorem. It does not yet combine both fields with the exact score/ridge
and stopped-trajectory events.

## Common first-and-matrix-field event

`InitializationPostKickCombinedFieldGoodEvent` intersects the two whole-ball
field caps into one measurable event. Its pointwise theorem supplies both
bounds for every site in the ball and every unit direction, including
sample-dependent choices. At logarithmic hidden rank, the common event has
eventual failure at most `12 (log n)^(-D)`. The named Lean 4.34.0-rc2 target
passes locally; its declarations passed the standard-axiom audits, and
the file contains no `sorry` or `admit`. The remaining task is to incorporate
this common event into the literal stopped-region certificate and final
probability ledger.

## LaTeX analytic-class transfer

`Paper/UniformInitializedGaussianFields.lean` now derives the manuscript's
pointwise hidden-site radius from `‖c‖ + ‖a‖₍F₎ ≤ n⁴` and transfers the common
whole-ball event to both initialized fields for every analytic sine curve,
source point, and unit direction. The two new theorems passed a direct Lean
4.34.0-rc2 source check with standard axioms. This is the deterministic
class-to-value-space step of `lem: net`; the full normalized field/operator
statement and its use after the adaptive amplitude update remain separate.
