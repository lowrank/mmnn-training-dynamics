# Finite-rank shell and half-ridge checkpoint (2026-10-02)

## Verified mathematical progress

The source-radius shell no longer needs the crude full-source radius `n^3`.
The actual strict-high and complementary amplitudes reconstruct the full
source field. Their two tail exclusions imply the full Hilbert exclusion
at the sum of the radii; the output coordinate incurs no extra charge.

At logarithmic hidden rank, Gaussian full-entry caps, the finite-rank high
radius `H`, and complementary radius `C = n^(-1/10)`, the shell with full
radius `H + C` has probability at least `1 - (log n)^(-D)` eventually.

The existing long map-error proof is generalized to every fixed kick exponent
`lambda`, with the previous theorem preserved as a wrapper. The confidence
allocation remains `(log n)^(-(D+5))`; it does not determine `lambda` or the
accuracy/ridge exponent.

On this smaller shell the covariance error is at most ten times the
finite-rank map-error scale. Thus it is eventually below half the ridge
`mu = (log n)^(-p)` for any fixed real exponent `p`. The installed
strict-reference condition, covariance accuracy, and probability lower bound
are combined in
`eventually_exists_postKickStrictReferenceHilbertCondition_finiteRank_halfRidge`.

## Verification

Direct checks passed for the edited finite-rank source-tail owner, map-error
schedule, and Hilbert-good-event owner. Checks use one worker pinned to CPU 0:

```sh
taskset -c 0 lake env lean -j 1 MMNNTrain/InitializationPostKickStrictReferenceMapErrorSchedule.lean -o .lake/build/lib/lean/MMNNTrain/InitializationPostKickStrictReferenceMapErrorSchedule.olean
taskset -c 0 lake env lean -j 1 MMNNTrain/InitializationPostKickStrictReferenceHilbertGoodEvent.lean -o .lake/build/lib/lean/MMNNTrain/InitializationPostKickStrictReferenceHilbertGoodEvent.olean
```

The two new eventual half-ridge declarations report only `propext`,
`Classical.choice`, and `Quot.sound`. These checks establish the named
components, not the unconditional main theorem or a clean whole-project build.

The adaptive low-filter Gaussian owner also passes its direct check. Its new
localized adapter integrates the existing conditional tail only on a measurable
exposed-fiber event `A`; shell membership must imply membership in `A`. The
trace bound is required only on `A`, rather than on all frozen environments.
The calibrated corollary gives the `3 U` threshold and `exp(-U/2)` charge
from a local trace budget `7 U / 8`. Both new declarations use only the three
standard axioms listed above. Their trace and exposed-event hypotheses remain
explicit: this concentration adapter does not prove the geometric trace bound.

## Remaining paper-route obligation

The inverse-ridge effective-dimension bound in the installed condition is
adequate for the deterministic comparison but too coarse for the shrinking
low-filter field estimate. The next concentration adapter must use a trace
bound only on a measurable event of the exposed environment and high
amplitude. The paper's sharper effective-dimension estimate must still be
established on those fibers; the full-sample shell cannot simply be treated
as preserved by conditioning.

This checkpoint does not increase the audited completed-paper-package count
by itself. It closes the source-shell/covariance handoff within the still-open
adaptive low-filter package. Selected-parameter integration, component-event
intersection, capture/tube preservation, and the final unconditional theorem
remain subject to their own proof and verification gates.

## Publication gate

A source-import audit of the committed tree found eleven imported local
modules absent from Git. Those sources exist in the mixed worktree, but a
push cannot rely on local `.olean` files to supply them. The missing-module
closure must be intentionally staged and locally verified before publication.
An audit of the full current source graph found 29 untracked imported modules;
that larger count also includes dependencies introduced by other pending edits.
No full-project rebuild was started for this audit.

The publication closure is now verified: the eleven missing direct imports
required 23 untracked source modules. A declaration-use audit additionally
identified six modified tracked owners and one further untracked analytic-grid
owner that those modules use. All 30 publication-closure files passed direct
single-worker checks, with only absent cached prerequisites checked in addition.
The tranche includes those exact sources; unrelated mixed-worktree edits are
not staged. This resolves the missing-source gate, not the remaining theorem
hypotheses or hosted CI verification.

## Local readable trace handoff

After the push, targeted checks also passed for the local dimension/trace
handoff. `exists_readableEffectiveDimensionEqualCellMesh` constructs the balanced
cell count by a ceiling, removing the mesh certificate from the exposed-shell
theorem. The existing equal-cell and derivative-energy lemmas are reused to
obtain `5 * Lambda * ell / qThird` at half ridge on the measurable frozen-high
upper shell. Strict-complement projection cannot increase this trace.

The localized Gaussian adapter consequently charges the complementary energy
at that same trace threshold by `exp (-(13/112) * threshold)`.
`measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_readable_upperShell`
composes this with the deterministic low-filter split and the joint-shell
high-field/map-error charges. All new audited declarations use standard axioms
only. The earlier public global-tail theorem remains a wrapper around the
general joint-shell energy-charge proof, avoiding a duplicate field-split proof.

This closes the local geometric trace input under the displayed upper-shell
and row-covariance assumptions. It does not supply the selected schedule's
sharp upper-shell probability, high-field/map-error charges, or the scalar
accuracy budget. In particular the confidence exponent must not be substituted
for the independently selected accuracy exponent `Q` in that remaining budget.

## Independent accuracy and confidence calibration

The accuracy scalar budget is now proved in
`eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_accuracy_margin`.
For every `zeta + Keff < 2 Q / 3`, with `q = (log n)^(-Q)` and
`mu * Lambda = q`, the finite-width caps `n^(-1/400)` and
`22 n^(-1/400)` together with complementary energy
`5 Lambda q^(-1/3) (log n)^Keff` fit `epsilon / 96^2`, where
`epsilon = (log n)^(-zeta)`. The paper's selected `Q` has this strict margin.
There is no confidence exponent in this accuracy statement.

The generic log-versus-width absorption helper reuses mathlib's little-o
theorem and replaces the previously fixed prefactor/width-power proof.
The separate exponential calibration shows that a positive log-power energy
scale beats any fixed inverse-log confidence tolerance; the previous `7 S`
calibration is preserved as a shorter wrapper. Both edited owners pass direct
checks, and the new scalar helpers' axiom audits use only standard axioms.

The still-open step is event integration at the literal selected schedule:
establish the sharp frozen-high upper shell with its charge, insert the actual
high-field and complementary map-error charges, and intersect with the other
entry components. The calibrated scalar estimates alone do not close that
probability or the main theorem.

## Sharp upper-shell transfer and initialized chord charge

The coarse full-entry upper-bound theorem is now a wrapper around a general
score-energy transfer. A second transfer uses separate initialized-chord and
exact-score norm caps, avoiding the entrywise `n H` loss altogether. The strict
frozen-high shell transfer likewise accepts any actual upper cap, so the sharp
H10 estimate can be inserted without repeating the projection comparison.
Published statements and docstrings are unchanged.

The existing initialized-curve envelope now controls the compactified chord
on the whole endpoint square, including its diagonal derivative. Its literal
logarithmic-rank schedule gives the bound
`sqrt r * (log n)^(D/3 + 3/4)` with failure charge at most `logTail n D`.
This reuses the existing derivative mesh estimate and mathlib's mean value
theorem; no additional Gaussian event or entrywise hidden-weight bound is used.

The three edited source owners pass serialized direct checks on CPU 0.
The new chord charge and transfers have standard axioms only. The remaining
sharp upper-shell assembly must insert the H10 score cap, absorb initialized
and complementary comparison terms at the selected exponents, and combine
their actual event charges. This is not yet a closed adaptive-entry package.

## Sharp actual post-kick upper-shell probability

The H10 point-score route is now connected to the literal first kick.
`eventually_measureReal_exactKickPointH10_postKickUpper_scaled_compl_le`
proves the actual chord cap `2 * sqrt r * Lambda * (log n)^Ksh` with
failure ledger
`100 * (D + 20) * logTail n D + 2 * (n^D)^(-1) + 2 * logTail n D`.
Its exponent hypotheses are `0 < K < Ksh` and `1/2 < lambda + Ksh`;
normalization of the target and logarithmic rank `R >= 2` remain explicit.
The proof reuses the existing unconditional H10 finite-union charge and the
initialized chord charge, rather than introducing another Gaussian tail.

The initialized-envelope proof now accepts any envelope log exponent above
`1/2`, independently of confidence `D`. This removes the previous hard-coded
`3/4` slack from the new upper-shell assembly. The original published envelope
theorem and original chord-charge theorem are preserved as wrappers. The H10
canonical fixed block is explicitly identified with the decoded sample's
fixed block before using the exact update identity.

Nineteen existing untracked H10 dependencies passed serialized source checks;
two existing modified support owners are required by the point-score
measurability route and also pass. The publication closure uses committed
versions of unrelated tracked modules, not their pending worktree edits.
The new unconditional probability theorems have standard axioms only.
The strict frozen-high upper shell still needs the complementary comparison
error absorbed into the remaining one-shell-radius budget and its reference
good-event complement charged. Subsequent adaptive-entry components and the
final theorem remain open.

## Canonical frozen-high upper-shell probability

`eventually_measureReal_exactKickPointH10_strictReferenceUpper_compl_le`
now proves the exposed strict-high reference upper shell at
`3 * sqrt r * Lambda * (log n)^Ksh`, on the canonical `q/4` degree and
renewal cutoff schedule. Its explicit failure ledger is
`100 * (D + 20) * logTail n D + 2 * (n^D)^(-1) + 3 * logTail n D + n^(-D)`.
No upper-shell, comparison-shell, or projected-row probability premise is
left in this statement. The target normalization and exponent/rank conditions
are the same as the verified sharp actual upper-shell theorem.

The normalized comparison term is eventually at most one by the existing
finite-rank high-radius and logarithmic-rank subpower bounds. This fits the
one remaining shell-radius budget after the actual `2 * sqrt r` cap.
The Hilbert-shell proof now exposes its already-used high/complement event
charges as a joint result; its published Hilbert theorem remains a wrapper.
The row failure is the existing self-bounded finite-net charge `n^(-D)`.
These four edited owners pass direct serialized checks; the new reference
probability theorem and the shared source-shell result use standard axioms.

This closes the sharp frozen-high upper-shell probability input for the local
effective-dimension/trace handoff. It does not close the adaptive-entry
package: the actual high-field and map-error charges must still be inserted
in its selected parameter/event assembly, together with the other entry
components. Capture/tube preservation and the final theorem remain open.

## Latest hosted CI diagnosis

The run for published commit `218f577` completed with failure. Its actual
errors are a duplicate common-section energy-bound declaration in
`InitializationCompactifiedActualScoreSharedEnergyBand` and a missing import
for `eventually_sharedGaussianQuantiles_le_width` in
`InitializationKernelAdaptedChordActualScoreTail`. Both fixes now pass targeted
local source checks: the first reuses the existing energy-bound owner (removing
the duplicated proof), and the second explicitly imports the quantile owner.
These are exactly the two reported integration failures, not evidence of a
new hosted green run. CI is not restarted before the next scheduled push.

## Canonical finite-rank high-block error charge

`eventually_measureReal_strictHighBlockMapError_bad_le_logTail` now charges the
literal high-block discrepancy at `n^(-1/400)` by `logTail n D`, on the same
`q/4` Taylor degree and renewal cutoff used by the upper shell. This is an
unconditional eventual probability estimate for every fixed kick exponent
`lambda`; neither a scalar map-error premise nor the coarse `n*A` amplitude
factor remains. It reuses the finite-rank amplitude tail, existing scalar
schedule, full-entry budget, and renewal complement-source Markov charge.

`eventually_strictHighField_tail_le_candidate_add_logTail` transfers any
frozen-candidate field tail to the actual strict-high field with this charged
discrepancy. The candidate probability estimate remains explicit; this is not
an unconditional high-field or adaptive-entry theorem. Unlike the older
transfer, it needs no strict-reference condition and no coarse map-error cap.

Both edited source owners pass direct checks, sequentially with one worker
pinned to CPU 0. Both new declarations use only `propext`, `Classical.choice`,
and `Quot.sound`. No additional source file or whole-project build was needed.
The remaining complementary field error cannot be bounded by replacing its
amplitude with the high-sector finite-rank radius: the project already has a
nested-cutoff small/lower-complement split, which must be reused with its own
conditional Gaussian charge. The candidate renewal tail and that split still
need integration at the selected schedule before closing the entry package.

## Reused complementary-error charge in the readable entry estimate

The existing zero-cutoff three-way route has now been locally verified through
`eventually_measureReal_zeroCutoffStrictComplementFieldError_le_threeLogTail`.
Its degree, `q/4` confidence allocation, and renewal cutoff agree with the
current finite-rank route. It bounds the actual complementary reference error
at `22*n^(-1/400)` with failure at most `3*logTail n D`, for every fixed kick
exponent. The three sectors are the finite-rank small field, the conditional
Gaussian compression-null field, and the correlated actual-map error, whose
source factor is suppressed by the direct Taylor compression remainder.
The cubic full-source radius in the last sector is only a deliberately coarse
bound multiplied by that `n^(-20)` remainder; it is not substituted for the
small Hilbert shell used for covariance accuracy or the local trace estimate.

`eventually_readableLowFilter_tail_le_of_highField_charge` now inserts this
existing probability theorem into the readable low-filter bound. The result
keeps accuracy `q` independent of the confidence allocation and needs no
separately supplied complementary-error probability. Its remaining inputs are
the actual high-field charge, reference condition, upper-shell membership and
row bound, covariance margin, and scalar accuracy budget. Those inputs must
still be assembled at the selected schedule; the whole entry package and
the end-to-end main theorem are not claimed complete.

The existing route's absent cached prerequisites were checked sequentially;
no existing cached prerequisite was rebuilt just for this check. The edited
adaptive low-filter owner passes its direct check, and its new assembly
theorem reports only the three standard axioms. All prerequisite sources were
already in Git; no new source file or duplicate complementary proof was added.

The existing unconditional literal-discrepancy theorem
`eventually_measureReal_zeroCutoffFrozenHighCandidateFieldError_le_threeLogTail`
also passes its direct check and standard-axiom audit. This confirms that the
complementary error charge is about the concrete actual/frozen-candidate
fields, not merely an uninstantiated strict-reference interface.

## Fixed-kick renewal radius calibration

The existing worktree owner
`InitializationActualRenewalStrictHighRadiusSchedule.lean` has been repaired
and generalized without changing its manuscript-schedule wrapper statements.
Its canonical mixed approximation error is eventually at most `n^(-25)` for
every fixed kick exponent `lambda`. On the same logarithmic rank, `q/4`
degree and positive renewal cutoff, the Bernstein/cross-error scalar radius
is eventually strictly smaller than `n^(-1/400)`. Confidence and kick
exponents are independent. The proof reuses the existing quantile, analytic
mesh, finite-rank radius and logarithmic-degree estimates; no new analytic
tail is postulated.

This closes the scalar radius obligation of the literal mixed-net route,
not the selected candidate-renewal probability obligation. In particular,
the frozen-high analytic-class transfer uses coefficient radii `n^5` and
step `(2*n^5+1)/L`, whereas this owner uses the literal canonical step.
Those grids cannot be identified just by comparing their coefficient radii.
The sharper route must calibrate its own approximation error and supply its
curve coefficient budgets and old/new separation before applying the
existing candidate-field probability theorem. The coarse full-entry
old-curve envelope must not replace the sharp Hilbert shell in that step.

Both generalized declarations pass a direct Lean 4.34.0-rc2 source check and
report only `propext`, `Classical.choice`, and `Quot.sound`. Verification is
one worker pinned to CPU 0; no whole-project build is used. This is not a new
completed paper package or an end-to-end theorem claim.

The fixed ambient-grid approximation schedule is now also installed in its
existing analytic-class owner. The new
`eventually_analyticSineAmbientGridApproximationError_le_n25` reuses that
owner's deterministic error estimate and grid-step bounds, uniformly for
every center-plus-Frobenius coefficient budget at most `n^4` at logarithmic
rank. It uses the actual fixed `n^5` grid, rather than identifying it with the
literal mixed-net grid. This adds a 28-line scheduling wrapper, not another
approximation proof or source module. The edited owner passes its direct
single-worker check with only the three standard axioms. Connecting the
fixed-grid radius and probability ledger to the selected geometric events
remains open.

## Fixed ambient-grid strict-high radius

`eventually_frozenHighAmbientRenewalRadius_lt_fourHundredthPower` now
calibrates the exact two-error numerator of
`norm_frozenHighCandidateSourceCross_le_of_uniformRenewal`, on the fixed
ambient coefficient grid and canonical positive strict cutoff. Uniformly
over both `n^4` analytic coefficient balls, its finite-rank field radius is
eventually below `n^(-1/400)`.

The previous scalar calculation was extracted into
`eventually_strictHighRenewalRadius_lt_of_approximationBudget`; the literal
mixed-net theorems keep their signatures and now reuse it. Thus the two grid
choices share one arithmetic proof, not an unsupported identification of
their events. The existing fixed-grid approximation owner supplies both
errors, and `16*n*r*(errorNew+errorOld)` is bounded by `32*n*r*n^(-25)`.

The edited radius owner passes its direct single-worker source check; the
generic and fixed-grid declarations have only the standard three axioms.
This removes the fixed-grid scalar radius premise. The selected renewal
failure ledger, concrete curve coefficient budgets, and uniform old/new
separation still need assembly before the candidate probability theorem can
close the high-field charge. In particular, the existing frozen-high
separation proof consumes a literal uniform point-score event; the radius
calibration does not prove that event. Capture and the final theorem remain
open.

## Unconditional fixed ambient-grid renewal probability

`eventually_measureReal_fixedAmbientRenewalGoodEvent_compl_le` now proves
the probability ledger for the exact fixed `n^5` coefficient grid used by
the frozen-high transfer. Its failure is at most
`logTail n (D+5) + (n^20)^(-1) + exp(-n^(1/5)/4)` at logarithmic rank `R ≥ 2`.
This is an unconditional event estimate, with no source-cross, point-score,
curve-coefficient or separation premise.

The proof directly assembles the existing shared Gaussian full-entry budget,
the sharp outer-row fourth-moment tail, and the fixed-grid Hoeffding bound
through the existing three-charge union ledger. It is installed in the
analytic-class owner, not in another source module; the draft scheduling
and row-ledger files were not needed. Both added imports are already tracked
and cached, and their source dependency graphs introduce no import cycle.
The edited owner passes the direct Lean 4.34.0-rc2 one-CPU check and the new
declaration uses only the standard three axioms.

Together with the fixed-grid radius calibration, this discharges the
renewal-event probability and scalar-radius inputs. The candidate's concrete
coefficient budgets and old/new separation still need to be connected to the
selected sample event. The literal uniform point-score charge and the
post-entry stopped-dynamics assembly are not claimed finished.

## Concrete frozen-high full-entry handoff

The existing fixed-block invariance owner now proves
`fullEntryEvent_postFirstKickStrictFrozenHighSample`: only the new exposed
physical-amplitude threshold needs to be checked when transferring full
entry to a frozen-high replacement. Every fixed support, outer-weight,
output-bias and remaining hidden-coordinate constraint is inherited.

`fullEntryEvent_actualStrictFrozenHighSample` discharges that check for the
concrete actual strict-high projector, at amplitude threshold
`sqrt n * A + 1`. It reuses the existing standardized-amplitude norm envelope
and orthogonal star-projection contraction. It requires neither a new
high-amplitude probability event nor a positive-cutoff assumption; nonzero
width and the original full-entry bounds suffice.

Both declarations pass the edited owner's direct one-CPU Lean 4.34.0-rc2
check and use only the standard three axioms. This supplies the concrete
full-entry input needed to reuse existing frozen-candidate coordinate and
analytic-cover bounds. It does not yet calibrate the `n^4` coefficient budget
at the selected schedule or establish the uniform point-score/separation
event. No new source module was added.

## Concrete analytic coefficient budgets at the charged amplitude radius

The candidate-ball analytic owner now proves both concrete budgets required
by the fixed ambient-grid renewal transfer. On the shared full-entry event,
the initialized old curve remains in the `n^4` center-plus-Frobenius ball
after arbitrary amplitude replacement. For any fixed logarithmic kick,
the literal frozen-high post-kick curve is also in that ball whenever
`norm(high) ≤ sqrt n`. The proof transfers full entry with amplitude threshold
`2` and applies the existing candidate-ball coefficient theorem at radius
zero; it does not redo the coefficient-norm argument.

The ordinary first-kick scalar schedule was refactored to share its small-cap
arithmetic and eventual learning-rate estimate with this application. Its
public statement is unchanged, and that owner is shorter after extracting
the reusable calculations.

`eventually_strictHighGaussianRadius_le_sqrt_width` verifies that the exact
canonical finite-rank Gaussian radius is eventually below `sqrt n`. Thus the
existing amplitude-tail good event supplies the norm premise of the new
post-kick coefficient budget, without requiring a separately charged norm
event. The three edited owners pass direct single-worker Lean 4.34.0-rc2
checks, and both coefficient declarations and the Gaussian-radius comparison
report only the standard three axioms. No import cycle or new module is
introduced.

The remaining candidate integration must apply these budgets inside the
amplitude-good part of the tail argument and supply uniform old/new
separation. The literal point-score probability estimate and final stopped
dynamics are still not claimed complete.

## Candidate tail on its existing amplitude-good event

The frozen-high candidate-field owner now provides amplitude-restricted
versions of its environment-shell and sample-good tail theorems. The
source-cross hypothesis is required only where the concrete strict-high
amplitude norm is at most the finite-rank Gaussian radius. The bad-event
split still uses exactly the same renewal complement and Gaussian tail;
there is no extra amplitude-event failure charge.

The old public theorem statements remain unchanged and delegate to the
generalized proofs. The new variants retain the original probability ledgers
and are checked directly, with only the standard three axioms. No import or
new source module was needed. This is the precise interface needed to apply
the concrete coefficient budgets: on the canonical amplitude-good event,
its Gaussian radius is below `sqrt n`, so both literal curves lie in the
proved `n^4` coefficient balls.

The candidate source-cross estimate must still be assembled there using the
fixed-grid renewal transfer and the selected old/new geometric separation.
This change does not assume that an arbitrary full-sample shell is preserved
under conditioning, and it does not prove the missing point-score charge or
the end-to-end theorem.

## Literal frozen-high source-cross assembly

`eventually_norm_frozenHighCandidateSourceCross_le_fixedAmbientBudget` now
installs the concrete initialized old and frozen-high post-kick curves into
the existing uniform-renewal cross estimate. Their centers, columns,
frequencies and phases are the actual decoder-defined data. The proof
supplies unit-frequency support, both `n^4` coefficient budgets, the fixed
grid's positive step and reach, and its uniform `n^(-25)` approximation
errors from existing owners.

On the fixed-grid renewal event and for an exposed amplitude norm at most
`sqrt n`, the resulting cross-operator bound is
`(Bernstein + 32*n*r*n^(-25) + 3*n*exp(-21*log n))/n`.
It is uniform over the compression degree. The population margin and
normalized old/new lower and upper separation bounds remain explicit
geometric hypotheses; no coefficient-budget, analytic-representation or
approximation-error premise remains.

The existing transfer owner passes its direct one-CPU check and the new
declaration reports only the standard three axioms. No import or module was
added. The next probability assembly must combine this bound with the
canonical radius and renewal failure ledger using the amplitude-restricted
candidate-tail theorem. The selected uniform separation and its point-score
probability input remain open, as do capture and the final theorem.

## Canonical candidate probability assembly

`eventually_measure_frozenHighCandidateField_bad_le_fixedAmbientBudget`
now combines the literal source-cross estimate, fixed ambient-grid renewal
probability, canonical Gaussian radius comparison, and scalar radius
calibration into the amplitude-restricted candidate tail theorem. At the
canonical degree and renewal cutoff, the candidate field exceeds
`n^(-1/400)` on the environment shell with probability at most
`ofReal(sourceFailure + logTail(n,D+5) + n^(-20) + exp(-n^(1/5)/4))`
plus `ofReal(logTail(n,D+5)/4)`.

There is no external renewal ledger, analytic representation, coefficient
budget, cross-operator estimate or scalar-radius premise. The selected
population margin and uniform normalized lower/upper old-new separation on
the sample-good event remain explicit, together with that event's failure
budget. The geometry is used only on the already charged Gaussian
amplitude-good part; an arbitrary full-sample event is not treated as
preserved by conditioning.

The existing radius/schedule owner passes its direct single-CPU check; the
new probability theorem reports only the standard three axioms. Its added
candidate-tail import is tracked and introduces no dependency cycle. No new
module or whole-project build was needed. The geometric event and its
literal point-score probability input must still be supplied before an
unconditional high-field or entry package can be claimed complete.

## Reused literal frozen-high lower separation

The existing point-score and renewal-transfer owners now contain repaired
proofs reused from the unpublished separation drafts. No new source module
was added and existing public declarations were preserved.

`initializationPostKickPointScore_oldNewSeparation_shellScale_of_initialBound`
derives the uniform cross-point actual old/new margin `Lambda/(2*s^2)` from
the literal uniform point-score lower event and an initial-curve envelope.
`initializationPostKickStrictFrozenHigh_oldNewSeparation_shellScale` then
transfers this to the literal frozen-high curves with margin
`Lambda/(4*s^2)`. The proof uses the existing four-term source-L2 score
difference, exact old-curve invariance, and the Euclidean triangle inequality.
It does not replace source-space bounds with coefficient-space estimates.

Both edited owners pass sequential direct Lean checks pinned to CPU 0 with
one worker, and both new declarations report only `propext`,
`Classical.choice`, and `Quot.sound`. The added imports have no path back
to the renewal-transfer owner. No whole-project build was started.

This closes the deterministic lower-separation transfer, not the probability
of its hypotheses. The literal uniform point-score failure charge, source
norm and discarded-source error scheduling, upper geometric envelope, and
population-margin scheduling must still supply the candidate probability
theorem's geometric event. Capture, tube preservation, and the unconditional
main theorem remain open.

## Recovered point-kernel determinant and shared-energy chain

The unpublished point-score route was audited for transitive source changes.
Its 32 changed owners were checked in dependency order, one Lean process at
a time pinned to CPU 0. Every check passed. Unchanged cached prerequisites
were reused; neither a whole-project build nor cache deletion was performed.

The first recovered group supplies the point-kernel adapted Gram margin,
measurability, common-section atlas, determinant bridge, scaled-factorial
margin schedule, finite-grid score comparison, and shared coefficient-energy
band. These are existing draft proofs, not newly invented interfaces. Their
only tracked prerequisite edit is the Euclidean exact/candidate score-family
comparison. The remaining normal-response and H10 promotion owners are
recorded in the subsequent integration checkpoint. No unrelated worktree
paths are included in this group.

## Recovered exact-score comparison and entry prerequisites

The second verified group publishes the existing paper-kick slack comparison
and its required tracked chord-energy, curvature, mixed-net renewal,
residual-energy, exponent, output-bias, sharp-entry, and exact-kick edits.
All twelve owners passed the same sequential direct checks. The full-entry
residual-offset lemma is relocated to the residual-energy owner, rather
than duplicated in the normalized-target owner. The exact-kick estimates
and inspected entry estimates report only the standard three axioms.

This group makes the previously unpublished normal-response/H10 route's
prerequisites available from committed sources. It does not itself discharge
the high-field hypothesis or prove capture or tube preservation.

## Closed literal uniform point-score failure budget

The final recovered group contains the normal-score vector, conditional
normal-basis tail, exact-score response transfer, H10 grid promotion,
scheduled shared-energy band, and paper-rate closure. Their existing
full-actual low-filter and mixed-net amplitude-correction prerequisites are
also included because they are transitive imports of the closure owner.
All eight owners passed sequential direct verification.

The new economical corollary
`eventually_measureReal_uniformPointScore_compl_le_logTail` reuses that
closure and one extra confidence power. For `R >= 2`, `D >= 0`, and a
unit-population-L2 target, the literal uniform point-score event at energy
`(logTail(n, (D+1)/3 + 3/8)/40)^2` has complement probability at most
`logTail(n,D)` for all sufficiently large widths. There are no determinant,
coefficient-energy, H10, normal-response, or probability hypotheses left.
The final owner was rechecked after adding this corollary; its axiom audit
reports only `propext`, `Classical.choice`, and `Quot.sound`.

This supersedes the earlier statement that the literal interval point-score
failure charge is open. The proof was substantially present in unpublished
sources and has now been reused, verified, and committed rather than
reimplemented. It is only the point-score lower event: frozen-high source
error scheduling and upper geometry, the high-field/entry integration,
capture, tube preservation, and the unconditional main theorem remain open.

## Canonical freezing error absorbed by shell dominance

`eventually_strictReferenceNormalizedPointError_le_two` reuses the existing
rank-scaled projection/chord error and finite-rank high-source radius cap.
At the canonical positive cutoff and complement radius `n^(-1/10)`, its
normalized point-displacement scalar is eventually at most two, for every
fixed logarithmic kick exponent. The economical proof uses `sqrt r <= r`
at positive rank; it does not introduce another pointwise concentration
argument or repeat the subpower scheduling estimates.

`eventually_frozenHigh_oldNewSeparation_of_pointScore_and_sourceBounds`
now applies the literal lower-separation transfer on that schedule without
a separate projection-error or residual-offset bound. Full entry supplies
the residual offset. The existing shell dominance `8*s^2 <= Lambda`
supplies `2 <= Lambda/(4*s^2)`, absorbing the proved displacement scalar.
Thus the literal frozen-high old/new lower margin follows from the point
score, initial envelope, canonical high-source and complement-source bounds,
and the shell/kick comparison.

Both edited owners pass sequential direct Lean checks on one CPU, and the
new declarations depend only on the standard three axioms. The new import
has no dependency path back to the renewal-transfer owner. No source module
was added. The probability intersection and remaining shell/kick scheduling,
upper geometry, high-field/entry integration, capture and tube preservation
are not claimed closed by this deterministic scheduling result.

## Literal frozen-high upper geometry from the existing H10 event

The actual old/new point-distance upper estimate now follows from the exact
first-kick vector identity, the initial-point envelope, and the exact
point-score envelope. The source-L2 point comparison formerly embedded in
the lower-separation proof is extracted and shared; the old lower theorem's
statement and docstring are preserved and its proof delegates to that helper.

The existing H10 grid-promotion owner exposes the zeroth-order score-vector
cap `3*(log n)^K` directly from its already scheduled failure event. The
renewal-transfer owner combines this with the same canonical positive-cutoff
source radii and the proved normalized freezing error at most two. It gives
the literal frozen-high cross-point upper bound
`2*s + abs(expansion)*(3*(log n)^K) + 2` uniformly on the source square.
No external score-upper, Taylor-representation, freezing-error, or projected
row-threshold scheduling premise remains in this scheduled result.

The three edited owners were checked sequentially, using the updated
prerequisite OLeans, pinned to CPU 0 with one worker. The new and refactored
declarations report only the standard three axioms. The added H10-owner
import has no dependency path back to the renewal-transfer owner. No new
source module or whole-project build was introduced.

Both deterministic sides of the literal frozen-high geometry are now
available on the point-score/H10, initial-envelope and canonical source
events. Their probability intersection, selected lower-margin and upper
prefactor scheduling, and installation in the candidate-tail theorem remain
to be assembled. Capture, tube preservation and the final theorem remain
open; this checkpoint does not claim unconditional entry geometry.

## Concrete frozen-high geometric-event probability ledger

The canonical full-entry and source-radius intersection now has complement
probability at most `3*q + (4/3)*n^(-1/20)`, where
`q = logarithmicTailTolerance n (D+5)`. It combines the existing finite-rank
high-source tail and positive-cutoff complement tail by a union bound, with
no independence premise.

The paper point-score owner defines one concrete sample event intersecting
the uniform point-score lower event, the initial-point envelope, these source
events, and the scheduled H10 upper event. For a normalized trigonometric
target its complement has probability at most
`100*(D+26)*logarithmicTailTolerance n D`, eventually at logarithmic rank.
The initial-point envelope charge is also exposed at the clean logarithmic
rate by reusing its existing quantile/mesh schedule.

Both edited Lean owners passed sequential local verification on CPU 0 with
one worker. Their new theorem axiom audits contain only `propext`,
`Classical.choice`, and `Quot.sound`. No source module was added. Selected
shell-margin and upper-prefactor scalar scheduling, application to the
candidate-tail theorem, capture, and tube preservation still remain.

## Selected frozen-high shell scalars verified

With `Ksh = (D+1)/3+3/4`, `lambda = 2*Ksh+2`,
`s = (log n)^Ksh`, and `Lambda = (log n)^lambda`, the concrete schedule
now proves all scalar inputs required by frozen-high renewal:
`s >= 2`, `Lambda >= 8*s^2`, the point-score/kick comparison,
positive lower margin `c = Lambda/(4*s^2) = (log n)^2/4`,
`5000*log n <= 36*c^2`, and
`(2*s + 3*Lambda*s + 2)/(6*sqrt r) <= n^2`.
The proof reuses the existing logarithmic-power width bound. The edited
paper owner passes the single-worker CPU-0 check and the new theorem uses
only the standard three axioms. Installation of these scalars and the
concrete sample event in the candidate-tail estimate remains next.

## Frozen-high candidate tail has concrete geometry

`eventually_measure_frozenHighCandidateField_bad_le_concreteGeometryBudget`
installs the literal sample event and all selected shell scalars in the
existing fixed-ambient candidate-tail theorem. At the canonical positive
cutoff and selected kick, the candidate field exceeds `n^(-1/400)` with
probability at most the explicit ledger
`100*(D+26)*logTail(D) + q + n^(-20) + exp(-n^(1/5)/4) + q/4`.
This result assumes only a normalized trigonometric target, `R >= 2`,
`D >= 0`, and a fixed grid parameter `Dnet`; there is no remaining geometric,
coefficient, cross-operator, amplitude-cap, or sample-failure premise.

The proof reuses the previously verified lower/upper geometry transfers,
and identifies their Euclidean distances with the literal continuous-map
finite-sum distances used by renewal. The new radius-owner import has no
dependency path back to the paper closure owner. The edited owner passes
single-worker CPU-0 verification and the theorem has only the standard
three axioms. No source file was added. Transfer to the actual strict-high
field, full entry, capture, and tube preservation remain next.

## Actual strict-high field tail transferred

The concrete candidate estimate now transfers, by the existing scheduled
finite-rank discrepancy charge, to the literal post-first-kick strict-high
field. Its tail radius is `2*n^(-1/400)` and its failure ledger is the
candidate ledger above plus `logarithmicTailTolerance n D`. This transfer
has no strict-reference-condition or global source-amplitude hypothesis.
It uses the already proved comparison theorem instead of reproving its
field split or Gaussian estimate.

The edited paper owner passed single-worker CPU-0 verification, including
standard-three-axiom audits for both concrete field-tail theorems. The
adaptive-low-filter bridge import was checked for a backward dependency
path; none exists. No new module or whole-project build was added. Full
entry still needs the complementary/ridge reference integration; capture
and tube preservation remain open. The end-to-end goal is not complete.

## Actual strict-high tail has one inverse-logarithmic rate

The remaining renewal width charges satisfy
`n^(-20) + exp(-n^(1/5)/4) <= 2/n` eventually. This uses mathlib's
logarithm-versus-positive-power asymptotic and the existing inverse-width
versus inverse-log rate, not a new exponential-concentration argument.
Consequently the actual strict-high tail at `2*n^(-1/400)` is bounded by
`(100*(D+26)+4)*logarithmicTailTolerance n D`, with no remaining analytic
or probability premises. The edited owner and both new declarations pass
the single-worker CPU-0 check with only the standard three axioms.

The next entry splice must install the already implemented frozen-candidate
reference condition on the concrete source shell, schedule its covariance
accuracy relative to the ridge, and supply the readable upper-reference
shell. It must also align the kick/confidence exponents with the existing
sharp first-update-loss theorem; that theorem currently uses the shifted
exponent `Dtail=(D+1)+5`. No full-entry or trajectory closure is claimed here.

## Literal reference constructed on the concrete geometric event

`frozenHighRenewalGeometryReferenceCondition` now installs the existing
frozen-high candidate on the concrete event, for every positive ridge and
positive source width. Full entry supplies the residual and row envelopes;
the event supplies both source-L2 caps. Joint candidate measurability and
the global inverse-ridge dimension bound are reused from their existing
owners. The reference map is proved definitionally equal to the literal
candidate, not supplied by an interface assumption.

The covariance error uses the harmless enlarged high-source cap
`(H+C)+C`, matching the already proved half-inverse-log-ridge covariance
schedule exactly. This global dimension bound is structural only: the
readable local dimension still comes from the upper-reference shell.
The edited owner passes the CPU-0 single-worker check and both new
declarations have only the standard three axioms. Neither new import has a
backward dependency path. No new source module was created.

## Existing adaptive scalar budget accepts the actual high-field cap

The accuracy-margin scalar budget is generalized to an arbitrary fixed
high-field coefficient. Its proof is shared, with the width coefficient
`24*highFactor^2+11616`; the original coefficient-one theorem keeps its
signature and delegates to the generalized result. This allows the actual
strict-high cap `2*n^(-1/400)` to enter the low-filter ledger directly,
without duplicating the logarithmic/ridge scheduling proof.

Only the edited adaptive bridge was checked, on CPU 0 with one worker. Both
the generalized theorem and the preserved wrapper report only the standard
three axioms. No new module or blanket build was introduced. The concrete
upper-reference intersection and low-filter event assembly remain next.

## Finite-net readable shell removes the legacy fourfold mismatch

Auditing the next splice exposed a constant mismatch: the older exposed
uniform-row shell supplies a fourfold row bound, while its readable-geometry
consumer requires `4*threshold <= n/(2r)`. The existing half-domain MGF
threshold only schedules `threshold <= n/(2r)` and has a nonvanishing
sample-covariance-scale leading term. The stronger fourfold premise should
not be treated as an available scheduling lemma.

`initializationPostKickFiniteNetUpperReferenceShell` keeps the finite-net
row event directly, alongside the same frozen-high chord-energy event.
Its measurability is proved from a finite union of closed row-energy sets
and the already closed chord-energy shell. The existing finite-net covariance
theorem supplies the exact paper covariance bound at the already scheduled
threshold. The readable equal-cell dimension proof is extracted once into
`strictReferenceCandidate_effectiveDimension_half_le_five_scale_of_geometry`;
the old shell theorem preserves its signature and calls this helper.
The new finite-net shell consequently supplies the same local complementary
trace bound without the incompatible fourfold scale premise.

The edited shell owner passes its single-worker CPU-0 check, and all new and
refactored declarations have only the standard three axioms. An inference
timeout was removed by making the frozen sample argument explicit, without
raising the heartbeat limit. No new module was added. The finite-net shell
probability ledger and installation in the low-filter event are next.

## Sharp finite-net reference shell probability ledger verified

The finite-net exposed shell's complement is contained in the old exposed
shell complement plus the literal finite-net row bad event. Reinserting the
strict-high amplitude leaves all outer-weight coordinates unchanged; this
identity supplies the exact row-event alignment, rather than a covariance
comparison estimate. The paper H10 schedule therefore supplies an eventual
unconditional complement bound
`100*(D+20)*logTail(D) + 3*logTail(D) + 2/(n^D) + 2*n^(-D)`
for `D>0`, positive H10 exponent, a strict gap to the shell exponent, and
the already required kick/shell dominance.

Both edited owners were checked sequentially on CPU 0 with one worker.
The new comparison and scheduled probability theorem report only the
standard three axioms. All existing public statements are preserved and
no source module was added. This closes the repaired exposed event's
probability gap, not the full complementary-field or entry theorem.

## Actual adaptive low-filter tail assembled without analytic premises

`eventually_measureReal_actualLowFilterField_bad_le_logTail` now combines
the literal reference on the concrete source/score event with the repaired
finite-net readable shell. On their intersection, its covariance error is
below half the inverse-log ridge by the existing independent-exponent
schedule. The localized Gaussian quadratic theorem uses the readable
complement trace, not the reference record's coarse global dimension.
The actual strict-high charge, zero-cutoff comparison-error charge, and
generalized accuracy-margin scalar budget complete the field split.

For `R>=2`, `D>0`, a normalized trigonometric target, `Q>0`, and the
paper's margin `zeta+Ksh < (2/3)*Q`, the literal smooth low-filter field
exceeds `sqrt(logTail(zeta))/96` with probability at most
`1000*(D+26)*logTail(D)` eventually. Here
`Ksh=(D+1)/3+3/4`, `lambda=2*Ksh+2`, and the ridge is
`logTail(Q)/(log n)^lambda`. Accuracy `zeta` and confidence `D` are separate.
There is no remaining covariance-comparison, reference-measurability,
shell-geometry, component-tail, or Gaussian-trace assumption in this theorem.

The edited paper owner passes the CPU-0 single-worker check and its new
theorem reports only the standard three axioms. The large declaration uses
a local 800000-heartbeat limit, matching the existing large paper splices;
no whole-project rebuild or extra worker was introduced. No source module
was added. Sharp full-field entry energy, target-projection integration,
capture, and tube preservation remain open; this is not the final theorem.

## Low-filter rate aligned with the sharp first-update schedule

`eventually_measureReal_actualLowFilterField_bad_le_paperRate` shifts the
internal confidence exponent to `D+5`, aligning the physical kick exponent
with the existing sharp first-update theorem's
`Dtail=(D+1)+5`. The extra confidence slack absorbs the complete prefactor
into the single requested charge `logarithmicTailTolerance n D`, including
`D=0`. Its field threshold is `sqrt(logTail(zeta))/96` and the positive
ridge is `logTail(Q)/(log n)^lambda`; the only accuracy restriction is
`zeta+Dtail/3+3/4 < (2/3)*Q` with `Q>0`.

The edited paper owner passes sequential single-worker CPU-0 verification;
both unconditional low-filter theorems report only the standard three
axioms. No additional source module was added. The last published batch
`8e0742a` is now confirmed CI-successful in GitHub run `37013257695`.
The subsequent local commits have not been submitted to CI yet; publication
remains at the requested twenty-commit cadence.

The next sharp-energy gap is distinct from the low-filter estimate: the
literal frozen-reference covariance needs its shrinking operator-norm bound
on the internal chord-lower/empirical-covariance event, allowing the existing
conditional Gaussian norm theorem to yield the fixed `3/4` full-field cap.
The covariance/Schur and Gaussian composition owners already exist and
should be reused; their actual scheduled geometric inputs must be supplied.
Target-projection integration, capture, and tube preservation remain open.

## Shrinking covariance-share calibration

The existing localized Gaussian Schur owner now proves
`postKickPopulationGaussianLocalizedSchurBound_le_of_share` for every positive
share: `6*pi*r <= 16*share^2*lower` implies the population covariance
contribution is at most that share. The previous `1/128` theorem is preserved
as a specialization, with its public signature unchanged. This removes the
fixed-share restriction from the scalar calibration needed for sharp entry
energy; it does not yet construct the probabilistic chord-lower or empirical
comparison event.

The edited owner passed single-worker CPU-0 verification on Lean 4.34.0-rc2.
The new theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Sharp initial-chord lower-energy transfer

`postFirstKickCompactifiedChordUniformEnergyLower_of_initial_and_score`
now transfers a uniform exact-score norm lower bound and a separately
controlled initialized-chord norm directly to literal post-kick chord energy.
Unlike the old entrywise transfer, its initialized-chord input need not be
`sqrt(r)*n*H`; it can use the already implemented sharp logarithmic envelope.
The old full-entry theorem retains its signature and is refactored through
this helper, replacing rather than duplicating its score-energy argument.

The edited owner passed sequential CPU-0 verification, including the old
specialization. The new theorem uses only the standard three axioms. No source
module was added. Supplying the uniform score probability at the physical
kick schedule and the empirical covariance comparison is still required for
the full-field cap; this deterministic transfer alone does not close it.

## Explicit uniform compactified-chord score rate

The existing chord-jet probability owner now proves
`eventually_compactifiedExactScoreEndpointSmallEvent_le_nineLogTail`:
at logarithmic hidden rank, failure of the literal uniform compactified-score
floor `logTail(D+4)` costs at most `9*logTail(D)` eventually, for `D>=0`.
This reuses its existing unconditional chart/grid Gaussian proof, the
implemented logarithmic residual envelope, and monotonicity of the small
event; no new atlas or score proof was introduced.

The explicit radius confirms that the available continuum result is
inverse-logarithmic and can be compensated by a fixed larger logarithmic
kick exponent. This is different from the unusable width-polynomial radius
of the older fixed-endpoint atlas. The edited owner passed CPU-0
single-worker verification; both its existing theorem and the new theorem
report only the standard three axioms. The physical kick and initialized
chord margins still need to be composed into the frozen covariance event.

## Actual post-kick internal chord lower shell

The stronger existing paper-kick chord-jet theorem was found during reuse
audit and is now composed directly in the paper H10/chord owner:
`eventually_measureReal_actualPostKickChordLower_compl_le` proves that the
literal actual curve has uniform compactified chord energy at least
`r*((log n)^2/4)^2`, outside probability `10*logTail(D+1)`.
Its kick exponent only needs
`lambda > (D+1)/3+3/8+2`, so the existing physical choice
`lambda=2*((D+1)/3+3/4)+2` already suffices; increasing the kick is not
needed. This includes the diagonal derivative chart and does not assume a
geometric lower shell or pay an entrywise `n*H` margin.

The proof reuses the existing paper-scale score probability, sharp initial
chord envelope, zero-cost frequency support, and the verified deterministic
lower transfer. The edited paper owner passed single-worker CPU-0
verification and the new theorem has only the standard three axioms. Strict
projection transport and empirical covariance localization remain to be
joined before invoking the full-field Gaussian theorem.

## Frozen strict-high internal chord lower shell

`eventually_measureReal_frozenPostKickChordLower_compl_le` now proves the
literal frozen strict-high curve has compactified chord energy at least
`r*((log n)^2/8)^2`. It uses the same physical kick and canonical positive
cutoff/source radii as the existing renewal/low-filter route. Its explicit
failure ledger is `10*logTail(D+1)+3*logTail(D+5)+(4/3)*n^(-1/20)`.

The proof composes the verified actual lower shell, existing source good
event probability, existing projection chord error at most one, and existing
deterministic lower-energy transport. No geometric or score-tail premise is
left in this theorem. The edited paper owner again passed the CPU-0
single-worker check; both new chord-shell theorems have only standard axioms.
The remaining immediate full-field input is empirical covariance comparison
for this same literal frozen curve, followed by shrinking Schur calibration
and the existing conditional Gaussian norm-tail composition.

## Frozen shell's population covariance rate

The localized Schur calibration owner now proves exact rank cancellation:
for a chord floor `r*c^2`, its contribution is `sqrt(6*pi)/(4*c)`.
At the verified frozen floor `r*((log n)^2/8)^2`, this is exactly
`2*sqrt(6*pi)*logTail(2)`. Thus the population covariance contribution
shrinks at the needed rate without a hidden-rank loss. The existing
empirical net accuracy `logTail(2)/128` is compatible with that rate.

Both scalar equalities passed single-worker CPU-0 verification and use only
standard axioms. They do not assert empirical comparison or the full-field
energy theorem; the actual adaptive empirical-net event still needs its
probability and deterministic covariance splice.

## Literal frozen empirical covariance comparison

`eventually_measureReal_frozenReferenceCovarianceComparison_bad_le` now
supplies that splice for the canonical positive cutoff and any fixed
logarithmic kick exponent. The literal frozen empirical/population covariance
error exceeds `logTail(2)/128` with probability at most
`logTail(D+5)+exp(-n^(1/5)/4)` eventually. Its inputs are only `R>=2`, `D>=0`,
the target, the fixed analytic degree slack, and the kick exponent: no
analytic-net membership or empirical comparison hypothesis remains.

The proof reuses the projection-robust analytic event, the projected amplitude
cap `sqrt(n)*B+1`, the existing finite-net probability and shrinking accuracy,
and the deterministic operator comparison. It checks the adaptive frozen
curve against the grid selected before initialization. The edited paper
owner passed the CPU-0 single-worker check; all three new actual/frozen
chord and covariance probability theorems report only standard axioms.

This reaches twenty locally verified commits since the previous push. The
next composition is the shrinking norm bound for literal reference covariance
on the measurable intersection, then the Gaussian full-field cap. Final
target projection, capture, and tube preservation are not yet closed.

## Shrinking literal covariance norm and measurable Gaussian shell

The paper chord owner now proves
`eventually_measureReal_frozenReferenceCovarianceNorm_bad_le`: the literal
frozen covariance exceeds `(2*sqrt(6*pi)+1)*logTail(2)` only with the
unconditional sum of the verified chord/source/net charges. No covariance
norm or localization hypothesis remains. The existing scalar continuity
owner now also proves operator-norm continuity of the finite-source reference
map and its covariance, using its already continuous source columns and
Mathlib's bounded rank-one/composition/adjoint maps. This makes the covariance
norm shell measurable for conditional Gaussian integration.

Both edited owners passed sequential CPU-0 verification and all three new
theorems report only standard axioms. These are inputs to, not yet a proof of,
the full-field `3/4` cap. The published twenty-commit batch `9422f9a` passed
an additional local snapshot check of all eleven changed sources against
published versions of the three dirty prerequisites; unpublished edits were
preserved. Its GitHub run `37034525695` is still in progress at this checkpoint.

## Actual full-field sharp entry cap

`eventually_measureReal_actualInitialAmplitudeField_bad_le_logTail` now proves
that the literal initial-amplitude field at the actual first kick exceeds
`3/4` with probability at most `1000*(D+26)*logTail(D)` eventually, for
`R>=2`, `D>0`, and a normalized trigonometric target. Its kick exponent is
`2*((D+1)/3+3/4)+2`. No covariance shell, geometric membership, Gaussian
tail, high-field tail, or comparison-error bound remains as a hypothesis.

The proof composes the existing canonical Gaussian headline with the
measurable covariance sublevel `11*logTail(2)`, the verified shrinking
covariance probability, and the actual high-field and global error tails.
The Gaussian charge is at most `logTail(D)` eventually. This follows the
paper's sharp-entry-energy mechanism; it is not a claim of final capture.

The edited existing paper owner passed direct Lean 4.34.0-rc2 verification
with one worker pinned to CPU 0. Both new declarations report only
`propext`, `Classical.choice`, and `Quot.sound`. No source module was added.
Next: absorb the prefactor at the first-update confidence schedule and feed
the existing loss-cap composition. Target-ridge asymptotic calibration,
capture, and tube preservation remain open.

## Sharp first-update loss without a field-tail assumption

`eventually_measureReal_actualInitialAmplitudeField_bad_le_paperRate` now
absorbs the full-field prefactor by using internal confidence `D+5`.
Its physical kick exponent is exactly the existing first-update schedule
`2*(((D+1)+5)/3+3/4)+2`, and its bad probability is at most `logTail(D)`
for every requested `D>=0`.

`eventually_exists_paperScheduledFirstUpdateLoss_le_two_event` feeds that
proved field tail to the existing sharp loss composition. Eventually there
is a good initialization event whose complement has probability at most
`2*logTail(D)`, on which the literal first-update loss is at most `2`.
The result has no field-tail, shell-membership, or correction-bound premise.
It reuses the existing entry/envelope event and deterministic correction
proof, rather than proving the loss estimate again.

Both new declarations passed direct single-worker CPU-0 verification in
Lean 4.34.0-rc2 and have only the three standard axioms. The concrete good
event is the existing entry/envelope event intersected with the full-field
tail complement. No source module was added. This closes the scheduled
sharp-energy/loss-cap input, not the target-ridge/PL or later-trajectory
requirements of the final theorem. The twenty-commit publication cadence
continues; these results are local checkpoints.

## Sharp tangent route for the target parametrix

The existing two-sided chord owner now derives the literal Euclidean
Taylor remainder from a tangent Lipschitz bound, by Mathlib's convex
mean-value theorem on the unordered source interval. It also proves the
Euclidean hidden-curve derivative identity and the corresponding literal
chord-square error. This avoids inserting the old coordinate majorant
`n*postFirstKickHiddenWeightCoordinateUpper` when a sharp tube derivative
bound is available.

The existing weighted local-kernel owner now accepts an arbitrary calibrated
chord-square error and specializes it to that sharp tangent route in
`abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_tangentLipschitz`.
Its previous public theorem retains its statement and docstring and delegates
to the shared Gaussian comparison proof. No second copy of the concentration
or weighted exponential proof was introduced, and no module was added.

Both edited owners passed sequential direct Lean 4.34.0-rc2 checks with one
worker pinned to CPU 0. The new actual remainder, chord-square, and weighted
kernel declarations, as well as the preserved legacy weighted theorem,
report only the three standard axioms.

This is a deterministic analytic bridge, not the scheduled target-ridge
theorem: its sharp tangent Lipschitz and finite-scale calibration inputs
remain explicit. The next splice is the local Gaussian-moment/defect bound
with this same sharp constant, followed by the actual tube derivative
probability event and asymptotic calibration. Parameter integration must
also respect the manuscript's `lambda>10*Ksh` target-parametrix requirement;
the recently proved field/loss schedule `lambda=2*Ksh+2` alone does not
discharge that requirement. Generalizing the existing schedule proofs while
preserving their APIs is preferable to a separate duplicated route.

## Reused refined parametrix and sharp physical derivative shell

The refined-shell owner already contains the local affine-profile integral,
Gaussian scalar moments, hard-cutoff L2 defect, and safe-budget composition.
The exploratory duplicate integration changes were removed before committing.
Its weighted kernel comparison now delegates to the shared chord-error theorem,
removing 46 net lines while preserving the existing interfaces. A new shell
constructor obtains the Taylor remainder from the tangent Lipschitz bound,
using the same constant rather than a separate remainder hypothesis.

Two existing agent-written sources are now locally verified and adopted:
`InitializationPostKickExactKickH10DerivativeBridge` and
`InitializationPostKickExactKickPhysicalShell`. The bridge proves the literal
physical derivative corrections through order eight at the sharp scale
`3*sqrt(r)*abs(expansion)*(log n)^K`. Its new correction-tail schedule is uniform
in the expansion and inherits the existing H10 probability ledger. The shell
owner combines that event with the initialized derivative envelope and proves
the normalized derivative shell at logarithmic expansion, including its
explicit failure probability. Its missing ENNReal notation scope was repaired;
the existing proofs and statements were reused.

All three source owners passed sequential direct Lean 4.34.0-rc2 checks,
one worker pinned to CPU 0. The audited bridge, correction-tail, refined-event
probability, and scheduled derivative-shell declarations have only `propext`,
`Classical.choice`, and `Quot.sound`. No new source file was authored for this
step; the two adopted sources were previously untracked project work.

Remaining: splice the scheduled physical derivative shell into the sharp
tangent/refined-budget interface, discharge the target-parametrix asymptotic
calibrations, and integrate a kick exponent satisfying `lambda>10*Ksh`.
Capture and tube preservation are still required for the end-to-end theorem.
These results do not establish final-theorem completion.

## Physical curvature to the refined tangent shell

`norm_postFirstKickTangentVector_sub_le_of_physicalSecondDerivative`
now uses Mathlib's vector mean-value theorem to turn the literal Euclidean
physical order-two derivative bound directly into the tangent Lipschitz
bound. There is no extra `sqrt(r)` beyond the physical derivative bound
already established. The tangent derivative is proved through the finite
product derivative and the Euclidean continuous linear equivalence.

`refinedPhysicalParametrixShell_of_exactKickPhysicalDerivativeShell`
feeds the existing exact-kick physical event into the refined parametrix
shell. It supplies both Lipschitz and quadratic-remainder fields with the
same sharp constant, leaving only the independent lower/upper chord events
as geometric premises. This connects the actual probabilistic derivative
route to the existing local integral and L2 defect chain without duplicating
that chain or adding a source module.

The edited physical-shell owner passed direct Lean 4.34.0-rc2 verification
with one worker pinned to CPU 0; both new declarations use only the three
standard axioms. The finite-scale window, defect-radius, and empirical
operator calibrations remain explicit in the existing safe-budget theorem.
Discharging these at the manuscript's logarithmic schedules is the next
analytic task, not something established by the shell constructor alone.

## Localized endpoint estimate required by the manuscript

Auditing the target-parametrix proof against the existing refined defect
radius exposed a genuine quantitative loss: its boundary action estimate
uses the global half-kernel bound. With candidate size proportional to the
kick scale, that radius cannot supply the manuscript's shrinking endpoint
error at the proposed schedules. Merely proving more logarithmic limits
for that coarse radius would not close the paper lemma.

The existing initialized hard-cutoff boundary owner now reuses
`integral_postKickPopulationGaussianCovarianceKernel_le_localizedSchur`.
`abs_initializedHardCutoffAction_le_localizedSchur` bounds the literal
action by candidate size times the localized Gaussian row mass.
`integral_sq_initializedHardCutoffBoundaryDefect_le_localizedSchur`
then gives the endpoint contribution
`(V + C*localizedSchurBound)^2*(2*cutoff)` in place of the coarse
`(V + C/2)^2*(2*cutoff)`. This retains the inverse chord-scale gain
used by the manuscript's shell Schur estimate. The old public theorem
and its statement are unchanged; no new module was introduced.

The edited boundary owner passed direct Lean 4.34.0-rc2 verification,
one worker pinned to CPU 0. Both new declarations have only the three
standard axioms. Next: feed this sharper endpoint contribution into a
shared L2 defect assembly, then discharge the scheduled scalar bounds.
The old coarse refined radius must not be cited as closing this gap.

## Localized endpoint contribution assembled into the actual L2 defect

The refined safe-budget owner now has a shared
`norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_boundaryBudget`
assembly. It combines the already-proved interior estimate with any proved
nonnegative endpoint contribution. The existing coarse-radius theorem keeps
its complete public signature and docstring and delegates to this helper.
Its former interior proof was moved into the helper, not copied.

`initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius` replaces
the coarse endpoint factor by the localized Schur factor, and
`norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_localizedRadius`
bounds the literal initialized L2 defect by that radius. This completes the
endpoint-to-L2 splice and makes the sharper endpoint estimate usable by
the target parametrix, without adding a source module.

The edited owner passed direct Lean 4.34.0-rc2 verification, one worker
pinned to CPU 0. The shared assembly, preserved coarse theorem, and new
localized theorem all use only the three standard axioms. Next: scalar
calibration of the localized radius and its integration with the safe
budget. The theorem still has explicit window/calibration premises and
is not the scheduled paper target-parametrix lemma yet.

## Sharp radius connected to the literal safe budget

`localizedHardCutoffBoundaryFactor_eq` proves the exact identity
`C*localizedSchurBound = upper*V/sqrt(lower)`, cancelling the Gaussian
and hidden-rank factors. The localized radius therefore has endpoint
contribution `(V + upper*V/sqrt(lower))^2*(2*cutoff)`.
`initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius_le`
calibrates this radius by assigning half the squared tolerance to the
interior term and half to that explicit endpoint term.

The safe-budget basis assembly is now independent of the chosen radius.
The existing refined-shell-radii theorem preserves its complete signature
and docstring and calls the shared assembly. The new
`initializationPostFirstKick_safeParametrixBudget_of_localizedShell`
uses the verified localized L2 bound for both basis vectors and then calls
that same assembly, closing the literal budget without reintroducing the
coarse boundary estimate. No source module was added.

The edited owner passed direct Lean 4.34.0-rc2 verification with one worker
pinned to CPU 0. The cancellation, scalar radius criterion, shared budget
assembly, preserved refined interface, and localized budget theorem all
have only the three standard axioms. The logarithmic interior/endpoint
inequalities and empirical operator share remain explicit premises;
proving these at the paper's schedules remains the next substantive gap.

## Manuscript endpoint exponent and its eventual half-budget

`tendsto_logPower_mul_sqrt_logLog` reuses Mathlib's logarithm-versus-power
little-o theorem to prove that
`(log n)^(p-lambda)*sqrt(c*log(log n))` tends to zero for every strict
gap `p<lambda` and `c>=0`. No additional logarithmic power is spent.

`localizedBoundaryContribution_le_logPower` proves the explicit endpoint
bound with chord ratio `q<=9*(log n)^(4*K)` and doubled-cutoff width
`320*(log n)^(2*K-lambda)*sqrt(c*log(log n))`. Its bound is
`32000*V^2*(log n)^(10*K-lambda)*sqrt(c*log(log n))`.
The exponent is exactly the manuscript's: eight powers from squaring the
chord ratio and two from the window width.
`eventually_localizedBoundaryContribution_le_half_budget` then discharges
the endpoint half-budget at every positive fixed tolerance when
`lambda>10*K`, uniformly over all admissible chord ratios.

All three declarations passed direct Lean 4.34.0-rc2 verification in the
existing refined-budget owner, with one worker pinned to CPU 0, and have
only the three standard axioms. The remaining interior calculation still
needs its manuscript-sharp kernel linearization bound; the existing
chord-square estimate contains a window factor and must not silently be
treated as the paper's window-independent weighted error. Actual scheduled
chord inputs and the empirical operator share also remain to be integrated.

## Window-independent weighted Gaussian kernel error

The existing weighted-tangent-comparison owner now proves the missing sharp
mechanism through scalar radial Gaussian estimates and Mathlib's convex
mean-value theorem. `nonneg_mul_exp_neg_sq_le_inv_sqrt` absorbs a first
radial weight at the square-root Gaussian scale.
`abs_radialGaussian_sub_le_weighted` bounds the derivative on radii above
a common floor, with no upper-radius factor.
`abs_normGaussian_sub_le_weighted` transfers this to vector remainders via
the norm triangle inequality.

`abs_postKickGaussianKernel_sub_tangent_le_of_vectorRemainder` applies the
result to the literal hidden chord and tangent kernel. Under the relative
Taylor condition, its error coefficient is the remainder norm times
`2*a/sqrt(a/2)` with `a=1/(6*r)`, while its retained weight is
`exp(-a*delta^2*norm(tangent)^2/8)`. This is the manuscript's `48*r`
Gaussian denominator. Unlike the earlier chord-square route, the coefficient
does not contain the tangent upper bound or the local window radius.
The prior public weighted theorem remains unchanged; no module was added.

All four new declarations passed direct Lean 4.34.0-rc2 verification,
one worker pinned to CPU 0, and use only the three standard axioms.
Existing unrelated linter warnings in the owner remain. Next: insert the
sharp remainder coefficient into the shared local Gaussian moment estimate
and discharge the manuscript-scale interior bound. The full scheduled
target parametrix and end-to-end theorem are still not established.

## Actual refined-shell radial bound and reusable scalar integration

`abs_two_mul_postKickPopulationKernel_sub_tangent_le_radial_of_refinedShell`
specializes the sharp radial comparison to the literal post-kick curve.
The existing refined shell supplies its Taylor remainder, and the diagonal
lower-chord bound supplies the tangent floor. Its finite-window calibration
is `remainder*(U/scale)<=sqrt(lower)/2`; the window appears only there,
not in the new `postKickPopulationRadialKernelErrorCoefficient`.
The retained Gaussian uses the manuscript's denominator `48*r*scale^2`.

The existing uniform scalar-bound owner now has
`abs_integral_kernel_profile_error_le_scalar_of_weighted_bounds`.
It accepts arbitrary proved weighted kernel and profile-variation estimates
and invokes the existing local-error integration plus the existing first,
second, and third Gaussian moment bounds. Thus the sharp comparison can use
the same scalar assembly without copying the integration proof.

Both edited owners passed sequential direct Lean 4.34.0-rc2 checks with
one worker pinned to CPU 0. The actual radial bound and generic scalar
integration declaration have only the three standard axioms. No module
was added and existing public statements were retained. Next: supply the
literal profile-variation estimate to this shared assembly and derive the
sharp interior radius; its scheduled asymptotic calibration remains open.

## Literal sharp local affine-profile integral

`abs_affineParametrixProfile_add_div_sub_le_of_refinedShell` extracts the
existing profile-variation calculation into a reusable helper. The legacy
local integral now calls it rather than retaining a second copy.
`abs_integral_postKickPopulation_local_affineProfile_error_le_radialScalar`
combines that literal profile estimate with the actual radial kernel bound
and the shared scalar integration assembly. Its scalar bound has the sharp
window-independent coefficient and the `48*r*scale^2` Gaussian weight.
No new profile-variation or integration argument was proved from scratch.

`postKickPopulationGaussianLocalMomentErrorBound_mono_coefficients`, in the
existing uniform scalar-bound owner, proves that lower Gaussian coefficients
majorize the shared moment expression. It will replace point-dependent
tangent coefficients by the uniform lower-chord coefficients in the sharp
radius without repeating the moment integrals.

Both edited owners passed sequential direct Lean 4.34.0-rc2 checks, one
worker pinned to CPU 0. The shared profile estimate, literal sharp local
integral, and moment monotonicity lemma all have only the three standard
axioms. Existing public signatures and docstrings were retained; no module
was added. Remaining: hard-cutoff transfer and uniformization of the sharp
local bound, then its assembly with the already-proved tails and localized
endpoint contribution, followed by the scheduled interior calibration.

## Uniform sharp hard-cutoff local bound

`integral_local_hardCutoffProfile_error_eq_uncut`, in the existing cutoff
integral owner, supplies a kernel-independent local cutoff equality. Both
the new sharp route and the existing refined route use it; the duplicated
restricted-integral equality proof in the latter was removed.

`postKickPopulationGaussianLocalMomentErrorBound_mono_profile` replaces
the pointwise profile value by its existing uniform cap. Combined with
the previously verified Gaussian-coefficient monotonicity and literal
lower-chord floor, it yields
`abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_radialUniformScalar`.
This bounds the actual hard-cutoff local error by the shared scalar moment
expression with the radial coefficient and uniform Gaussian coefficients
`lower/(6*r*scale^2)` and `lower/(48*r*scale^2)`. The scalar right-hand side
contains no source point or pointwise tangent/profile value.

The three edited owners passed sequential direct Lean 4.34.0-rc2 checks,
one worker pinned to CPU 0. The generic cutoff equality, profile-cap
monotonicity, and actual uniform sharp local bound have only the three
standard axioms. No module was added; existing public signatures and
docstrings were retained. Next: assemble this sharp local error with the
already-proved Gaussian tails and localized endpoint contribution, then
prove the scheduled interior calibration. The final theorem remains open.

## Sharp local error assembled with both Gaussian tails

`abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_localBound`
extracts the existing pointwise defect assembly: action/local-tail splitting,
exact tangent Gaussian reference, and both uniform tail charges. It accepts
any proved local integral error, so the tail argument is not copied for the
new radial comparison. The original refined-shell theorem retains its
complete public signature and docstring and now delegates to this assembly.

`initializationPostFirstKickRadialAffineHardCutoffInteriorError` records
the sharp scalar interior error, with the radial coefficient and uniform
`48*r*scale^2` weight, plus the two existing Gaussian tails.
`abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_radialInterior`
proves this bound for the literal initialized hard-cutoff parametrix defect.
It feeds the already-verified uniform sharp local estimate directly to the
shared local/tail assembly. No module was added.

The edited owner passed direct Lean 4.34.0-rc2 verification with one worker
pinned to CPU 0. The shared assembly, preserved legacy theorem, and actual
radial interior theorem have only the three standard axioms. Next: combine
this sharp interior bound with the localized endpoint contribution in the
actual L2 radius, then discharge its logarithmic scalar calibration. Actual
scheduled chord inputs, operator calibration, capture, and tube preservation
remain necessary for the final theorem.

## Sharp radial interior and localized endpoint L2 radius

The existing L2 assembly now accepts an arbitrary proved interior error and
boundary integral budget. The previous public boundary-budget theorem retains
its signature and delegates to this shared assembly.
`norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius`
combines the literal sharp radial interior estimate with the localized Schur
endpoint estimate. Its radius is
`sqrt(E_radial^2 + (V + upper*V/sqrt(lower))^2*(2*cutoff))`.
Thus neither the old window-dependent kernel comparison nor the global
boundary row cap is used in this actual L2 bound.

The edited owner passed direct Lean 4.34.0-rc2 verification with one worker
pinned to CPU 0. Both new assembly and radial L2 theorem have only the three
standard axioms. No module was added. Scheduled scalar calibration and its
connection to the safe budget remain next; the final theorem is still open.

## Sharp radius safe-budget connection and mixed-term absorption

The radial radius now has an explicit interior/endpoint half-budget criterion.
`initializationPostFirstKick_safeParametrixBudget_of_radialLocalizedShell`
feeds the two proved literal radial L2 basis bounds into the existing safe-budget
assembly. Its radius tolerances, shell geometry, and empirical operator share
remain explicit hypotheses, not discharged probabilistic conclusions.

In the existing scalar-moment owner,
`postKickPopulationGaussianLocalMomentErrorBound_le_shellPower` shows that
coefficient bounds `C1 ≤ c1*S`, `C2 ≤ c2*S/scale`, `|p0| ≤ p*S`, and moment
budgets of degrees 3, 3, and 5 yield a degree-5 interior bound divided by
`scale`, provided `1 ≤ S` and `S^2 ≤ scale`. The potentially larger mixed
term is absorbed by the latter inequality. For `S=(log n)^(2*K_sh)`, this
is the paper's exponent `10*K_sh`, not an extra exponent charged to the
mixed term. The coefficient and moment schedule inputs still need to be
instantiated; the lemma alone does not discharge the scheduled interior gap.

Both owners passed sequential direct Lean 4.34.0-rc2 checks with one worker
pinned to CPU 0. New declarations have only the three standard axioms. The
existing owners and integration assembly were reused; no module was added.

## Gaussian moment budgets discharged from a coefficient floor

The scalar-moment owner now derives all three moment budgets from
`1/q0 ≤ A*S^2` and `1/q1 ≤ A*S^2`. A shared square-root mass estimate
supplies the required degree-1 Gaussian masses; multiplication and `S ≥ 1`
give the degree-3, degree-3, and degree-5 moment expressions.
`postKickPopulationGaussianLocalMomentErrorBound_le_of_inverseCoefficient`
combines these estimates with the previous mixed-term absorption. Its local
error bound therefore requires coefficient/profile caps and one common
Gaussian floor, rather than three independent moment hypotheses.

The edited owner passed direct Lean 4.34.0-rc2 verification on CPU 0 with
one worker, without new warnings. All three new declarations have only the
standard axioms. No module was added. Next: instantiate the normalized
physical-shell coefficients and logarithmic schedules, including the tails.

## Rank-free normalized physical-shell coefficients

The refined-shell owner proves exact identities at upper/tangent/remainder
size `3*sqrt(r)*scale*S`. The radial Taylor coefficient is
`sqrt(12)*S/scale`; profile variation and the uniform profile cap each have
one power of `S`, with constants depending only on the target and affine
coefficients. Rank and kick-scale factors cancel exactly.

All three identities passed direct Lean 4.34.0-rc2 verification with one
CPU-0 worker and only the standard axioms. No module was added. The next
step is substitution into the verified common-floor moment estimate, then
the logarithmic limit and Gaussian-tail calibration.

## Literal normalized-shell local moment bound

`postKickPopulationGaussianLocalMomentErrorBound_le_normalizedPhysicalShell`
now instantiates the actual profile, radial Taylor, and Gaussian coefficients
at `lower=r*scale^2/(9*S^2)` and `upper=L=M=3*sqrt(r)*scale*S`.
It proves the local moment error is at most `C_target(a,b)*S^5/scale`, with
an explicit target-dependent constant and no remaining coefficient or
moment-bound hypotheses. The only scalar restrictions are `S ≥ 1`,
positive scale, and `S^2 ≤ scale`; rank is arbitrary and nonzero.

The edited owner passed direct single-worker CPU-0 verification on Lean
4.34.0-rc2. The theorem has only the standard three axioms. No module was
added. This discharges the normalized local moment calculation, not yet
the tail contribution or the literal scheduled probabilistic shell. The
twenty-commit batch passed its isolated intended-publication snapshot check.

## Twenty-commit publication snapshot and prerequisite repairs

The snapshot checked all thirteen changed Lean owners and eight additionally
reachable dirty prerequisites, using their intended published sources rather
than relying on local modified imports. Three unchanged published prerequisites
retain the preceding batch's verified isolated artifacts. The current published
import graph contains 1665 reachable modules, with no missing or untracked import.
Only changed owners and the necessary prerequisite sources were elaborated;
one Lean worker ran at a time, pinned to CPU 0.

The check exposed failures in the old published target-reference limit. Seven
already-present, small compatibility repairs were reviewed, reused, and verified
in isolation: the diagonal/cofinal target-reference limits, target-density
nonvanishing, target quadratic form, and source-five data/mesh/tail owners.
They correct the dominating function, finite-product convergence application,
namespace/finite-index elaboration, and explicit nonnegativity arguments;
public theorem statements and docstrings remain unchanged. Their affected
public proofs were axiom-audited and use only the standard three axioms.
The unrelated wider-ridge scalar theorem and all other dirty edits were left
out of publication. The final actual-field-tail owner passed against this
isolated dependency set. Existing linter/deprecation warnings are nonfatal.

## Literal interior rate, including both Gaussian tails

`postKickPopulationGaussianTail_le_normalizedWindow` calibrates the exact
window `40*S*sqrt(c*log ell)`: the uniform Gaussian tail is bounded by
`sqrt(108*pi)*S*ell^(-c)`. The normalized interior assembly combines this
with the verified local moment estimate, without assuming a tail bound.

`initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_logPower`
then substitutes `S=ell^(2*K)`, `scale=ell^lambda`, and
`c=lambda+10*K+1`. It proves the literal interior error is at most an
explicit target-dependent constant times `ell^(10*K-lambda)`, for `ell≥1`,
`K≥0`, and `lambda≥10*K`, uniformly over nonzero rank. This includes both
Gaussian tails and discharges all moment/coefficient/tail scalar premises.

The existing owner passed direct Lean 4.34.0-rc2 verification with one
worker pinned to CPU 0; all three new theorems have only the standard axioms.
No module was added. Next: turn the strict exponent gap into the interior
half-budget and combine it with the verified endpoint half-budget. The
scheduled actual shell, empirical operator share, and final trajectory
closure remain open. The pushed batch's CI is still running at this checkpoint.

## Interior half-budget at the strict manuscript exponent gap

`eventually_radialInterior_sq_le_half_budget` turns the literal rate into
the reserved interior square budget at every fixed positive tolerance,
uniformly over all nonzero ranks, under exactly `K≥0` and `lambda>10*K`.
It reuses mathlib's negative-power limit and the verified normalized error
bound. A shared nonnegativity lemma was extracted from the existing L2
assembly, which now calls it; no positivity proof was duplicated.

The edited owner passed direct Lean 4.34.0-rc2 verification with one worker
pinned to CPU 0. Both new declarations have only the standard axioms; existing
public signatures and docstrings remain unchanged. No module was added.
Next: combine interior and endpoint half-budgets for the normalized L2 radius,
then supply actual scheduled shell geometry and the empirical operator share.

## Complete normalized radial L2 radius calibration

The exact normalized chord ratio is `upper/sqrt(lower)=9*S^2`, independently
of rank and kick scale. Substituting `S=ell^(2*K)` into the already-proved
endpoint half-budget and combining it with the literal interior half-budget
proves `eventually_radialLocalizedRadius_le_tolerance`. At every fixed
positive tolerance, the full sharp normalized radius is eventually below
that tolerance under exactly `K≥0` and `lambda>10*K`, uniformly over all
nonzero ranks. There is no separately assumed interior, tail, endpoint, or
radius bound in this scalar theorem.

The existing owner passed direct Lean 4.34.0-rc2 checks on CPU 0 with one
worker. The normalized ratio and combined calibration have only the three
standard axioms. No module was added. Remaining before application to the
literal safe budget: scheduled geometric window/Taylor calibration, actual
probabilistic shell membership, and the empirical operator share. Final
capture and tube/trajectory closure still remain open; this is not the
unconditional paper theorem.

## Geometric window and relative Taylor calibration discharged

`eventually_normalizedRadialShell_window_calibration` proves, at the same
`lambda>10*K` schedule, that the normalized cutoff is nonnegative and at most
one, `U/scale≤cutoff`, and the actual shell remainder coefficient satisfies
`upper*(U/scale)≤sqrt(lower)/2`. These are precisely the scalar geometric
conditions of the radial L2 theorem. The cutoff is exactly `4*U/scale`.
The Taylor condition reduces through the verified rank-free chord ratio to
the decay of `720*ell^(6*K-lambda)*sqrt(c*log ell)`; no stronger exponent
restriction is imposed. The conclusion is uniform over all nonzero ranks.

The existing owner passed direct Lean 4.34.0-rc2 verification on CPU 0 with
one worker, and the theorem has only the standard axioms. No module was added.
The scalar geometry and constant-tolerance radial radius calibration are now
closed. Next: supply the actual probabilistic lower/upper/derivative shell
at these normalized scales and the empirical operator share, then finish
capture/tube closure. The existing lower-shell probability proof discards
its stronger kick-scaled margin; the economical next step is to expose that
margin in the shared proof and reuse its score/envelope tail ledger.

## Actual lower-shell probability ledger made margin-preserving

`eventually_measureReal_actualPostKickChordLower_compl_le_of_margin`
extracts the existing continuum score/envelope/frequency union proof. Any
nonnegative margin below the literal kick-scaled score floor minus the
initialized chord envelope now receives the same actual-event failure bound
`10*logTail(D+1)`. The old lower-shell theorem retains its exact signature
and docstring, supplies its former coarse `log^2/4` margin, and delegates
to the shared ledger. The probability argument was moved, not duplicated.

The edited paper owner passed direct Lean 4.34.0-rc2 verification on CPU 0
with one worker. Both shared ledger and preserved wrapper have only the
standard axioms. The existing unrelated linter/tactic diagnostic remains
nonfatal. No module was added. Next: choose the normalized kick-scaled
margin and absorb constants at the existing score-to-shell exponent gap.

## Actual normalized kick-scaled lower-shell probability

`eventually_measureReal_actualPostKickChordLower_normalizedShell_compl_le`
now supplies the literal lower shell at `r*scale^2/(9*S^2)`, where
`scale=ell^lambda` and `S=ell^(2*K)`, with failure at most
`10*logTail(D+1)`. It chooses the margin `ell^(lambda-2*K)/3` in the shared
probability ledger and verifies its equality with the normalized energy floor.
No lower-shell event or score-tail estimate remains as a hypothesis.

The two scalar hypotheses are explicitly retained:
`(D+1)/3+3/8 < 2*K` and `(D+1)/3+3/8+1 < lambda`. They are the existing
score-to-shell and initialized-envelope dominance conditions, not a claim
for arbitrary exponent choices. The edited paper owner passed direct Lean
4.34.0-rc2 verification on CPU 0 with one worker; the new probability theorem
has only the standard axioms. No module was added. Next: assemble this with
the reusable actual upper and physical derivative shell probability bounds.

## Actual normalized upper-shell probability by reuse

`eventually_measureReal_actualPostKickChordUpper_normalizedShell_compl_le`
specializes the existing scaled H10 upper-shell theorem and enlarges its
factor 2 to the normalized factor 3 by event monotonicity. The actual upper
event at `3*sqrt(r)*scale*S` has the same established H10/initial-envelope
failure ledger. No probability or concentration argument was reproved.
Its requirements are explicitly `D>0`, `K>0`, normalized target energy,
and `lambda+2*K>1/2`, in addition to the existing rank schedule `R≥2`.

The edited paper owner passed direct Lean 4.34.0-rc2 verification on CPU 0
with one worker; the theorem has only the standard axioms. No module was
added. Lower and upper normalized actual-event charges are now available.
Next: retain the initial derivative envelope divided by the kick scale in
the existing physical derivative proof, so it supplies the same normalized
curvature/Taylor shell without charging an extra logarithmic power. Then
intersect the shell events and discharge the empirical operator share.

## Physical derivative proof retains kick-scale normalization

The common H10/initialized-envelope proof now yields
`eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedEnvelope`:
the normalized order-two-through-eight derivative is bounded by
`ell^(D/3+3/4)/scale + 3*ell^K`, with the same proved common-event probability.
The initial envelope is no longer replaced by the kick envelope before
dividing by scale. This result needs neither nonnegative `lambda` nor the
old `D/3+3/4≤K` restriction; the kick scale is positive eventually for every
real logarithmic exponent.

The original `...GoodEvent_logPower` theorem retains its exact signature and
docstring and now recovers its old bound from the shared sharper estimate.
The triangle inequality, physical H10 correction, initial derivative envelope,
and probability assembly were moved rather than reproved in another module.
Both the shared estimate and preserved wrapper passed direct Lean 4.34.0-rc2
verification with one MMNN worker pinned to CPU 0 and have only the standard
axioms. No module was added. Next: absorb the two scalar contributions into
the normalized shell curvature bound, then intersect the actual shell events.

## Actual normalized physical derivative event

`eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedShell`
now proves that the common event bounds every order-two-through-eight
post-kick physical derivative by `3*sqrt(r)*scale*ell^(2*K)`. It retains
the established event probability and assumes only the explicit initial
dominance `D/3+3/4 < lambda+2*K`, besides positive confidence/score exponents
and normalized target energy. The proof absorbs the two scalar contributions
separately using the already-implemented strict log-power comparison.
It does not require `K≥1` or increase the physical shell exponent to `K+1`.

The edited existing owner passed direct Lean 4.34.0-rc2 verification with
one MMNN worker on CPU 0; the new theorem has only the standard axioms.
No module was added. Next: intersect the actual lower, upper, and derivative
events to supply the literal normalized refined shell with a proved charge.

## Actual normalized refined-shell probability assembled

`eventually_measureReal_normalizedRefinedPhysicalParametrixShell_lower`
now supplies the literal actual refined physical shell at
`lower=r*scale^2/(9*S^2)` and `upper=L=M=3*sqrt(r)*scale*S`.
It intersects the proved lower, upper, and physical derivative events,
derives tangent Lipschitz continuity from the actual second derivative,
and uses the existing remainder constructor. Its explicit failure charge is
`(200*(D+20)+4)*logTail(D) + 4*n^(-D) + 10*logTail(D+1)`.
No shell membership, derivative estimate, score tail, or concentration
bound is assumed in the result.

Requirements remain explicit: `R≥2`, `D>0`, normalized target energy,
`(D+1)/3+3/8 < 2*K`, and `lambda>10*K`. The latter two imply the constituent
initial-envelope and upper-shell dominance conditions. They can be met by
choosing exponents in the existential main theorem; this does not claim
every arbitrarily small auxiliary exponent gap in the paper is formalized.
The existing physical-shell owner passed direct Lean 4.34.0-rc2 verification
with one MMNN worker on CPU 0; the assembled actual probability theorem has
only the standard axioms. No module was added. Next: connect this actual
shell and the verified scalar calibration to the two literal basis defects,
and supply the empirical operator share before capture/tube closure.

## Actual shell supplies both literal safe basis defects

`eventually_normalizedRefinedPhysicalShell_safeBasisDefects` combines the
actual shell probability with the existing window calibration and radial
radius convergence. On that same shell, the literal hard-cutoff L² defects
for `(a,b)=(1,0)` and `(-target.cosine 0,1)` are both bounded by
`target.initializationPostFirstKickSafeDefectBasisTolerance` eventually.
Rank nonvanishing and positivity proofs are supplied in the result, as are
all cutoff/window/Taylor calibration requirements; none are extra hypotheses.
The failure charge and explicit exponent restrictions are unchanged from
the actual normalized refined-shell theorem.

This is the two-basis defect part of the safe budget, not the complete
budget: the empirical analytic-net operator share remains unproved on this
actual event. Larger-scale first-loss compatibility and capture/tube closure
also remain. No new module or replacement public contract was introduced.
The edited owner passed direct Lean 4.34.0-rc2 verification with one MMNN
worker pinned to CPU 0. The new theorem uses only `propext`, `Classical.choice`
and `Quot.sound`; no admitted proof or additional axiom was introduced.

## Reuse the mixed-net inverse-power operator accuracy

The existing `InitializationPostKickMixedNetDiagonalSchedule` already
transfers mixed-net interpolation to the single-curve operator error.
Its proof now exposes
`eventually_initializationPostKickAnalyticCurveNetOperatorError_le_twiceRenewalAccuracy`,
retaining the bound `2*n^(-2/5)` instead of weakening it to `1/128`.
The old `...le_one_div_128` contract and docstring are preserved as a wrapper.
The passoff, Gaussian quantile calibration, Taylor degree, coefficient grid,
and endpoint mesh are reused, not reimplemented. No module was added.

The schedule still requires the kick expansion to be eventually at most
the width; logarithmic kick schedules satisfy this asymptotic restriction.
Next: compare this inverse-width accuracy with the literal target-dependent
safe operator tolerance on the normalized shell, and combine the already
available diagonal failure charge with the actual basis-defect event.
The edited owner passed direct Lean 4.34.0-rc2 verification with one MMNN
worker pinned to CPU 0. Both the sharper theorem and preserved wrapper use
only the standard axioms. The last published CI run remains in progress.

## Literal safe operator tolerance versus inverse-width accuracy

The existing refined-shell calibration owner now exposes the exact identity
`initializationPostFirstKickTargetHardCutoffParametrixNormRadius_normalizedShell`:
at `upper=3*sqrt(r)*scale*S`, the norm radius equals a fixed target constant
times `scale*S`, independently of nonzero rank. The square-root rank factors
cancel exactly, without an additional rank-dependent estimate.

`eventually_normalizedShell_operatorTolerance_dominates_widthAccuracy`
then compares `2*n^(-a)` to the literal safe operator tolerance, for every
fixed `a>0`, nonnegative `K,lambda`, and every nonzero rank. It uses the
existing mathlib logarithm-versus-power little-o theorem. This supplies the
scalar comparison needed for the reused mixed-net accuracy `a=2/5`; no
operator concentration or event membership is assumed by this comparison.
Next: connect that schedule to the actual normalized shell and its two
basis defects, retaining the proved probability charges.
The scalar calibration owner passed direct Lean 4.34.0-rc2 verification with
one MMNN worker on CPU 0; both new results have only the standard axioms.

## The existing analytic net meets the normalized safe tolerance

`eventually_normalizedShell_analyticCurveNetOperatorError_le_safeTolerance`
specializes the preceding scalar comparison to the reused mixed-net schedule.
It supplies the literal operator-error bound at kick scale `ell^lambda`,
endpoint mesh `n^25-1`, and the existing manuscript Taylor/coefficient grid.
The kick-versus-width premise is also discharged using mathlib's log-power
little-o estimate, rather than left as a caller hypothesis. This theorem
requires positive rank exponent and nonnegative confidence/shell exponents.

This closes the scalar operator share for the normalized safe budget.
The next assembly must still intersect the analytic-net and actual shell
events and apply the safe parametrix result. Capture and tube closure remain
separate final-theorem obligations.
The edited diagonal-schedule owner also passed direct Lean 4.34.0-rc2
verification with one MMNN worker pinned to CPU 0. Its new safe-tolerance
theorem uses only the standard axioms; no additional module was created.

## Actual shell and analytic net close the literal safe budget

`eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower`
supplies the single-curve net's full-entry/diagonal event probability at the
existing manuscript degree, coefficient grid, canonical step and `n^25-1`
endpoint mesh. Its failure charge is `logTail(D)+exp(-n^(1/5)/4)`. It reuses
the proved mixed-net diagonal tail and shared Gaussian quantile calibration.

`eventually_normalizedPhysicalShell_analyticNet_safeParametrixBudget` then
intersects that actual analytic-net event with the actual normalized physical
shell. It supplies nonzero rank and positivity proofs, both literal basis
defects, the calibrated operator-error bound, and the strict literal safe
parametrix budget on the same event. The charge is the previously proved
shell charge plus the preceding analytic-net charge; no independence is
claimed or required. Its only mathematical premises are normalized target
energy and the explicit exponent conditions already used for the shell.
The natural number `Dnet` chooses the existing Taylor-net schedule.

The result is a proved safe-budget event, not yet the final paper theorem.
Next: transfer its analytic-net membership and strict budget through the
existing empirical parametrix/ridge interface. Larger-kick first-loss
compatibility and the capture/tube trajectory closure remain outstanding.
Both edited owners passed direct Lean 4.34.0-rc2 verification sequentially,
using one MMNN worker pinned to CPU 0. The new actual safe-budget event and
the diagonal probability result use only `propext`, `Classical.choice` and
`Quot.sound`. No new source module or admitted proof was introduced.

## Fixed half-margin retained for quantitative ridge transfer

The operator-share proof now exposes its actual quarter-budget bound as
`initializationPostKick_operator_quarter_budget_of_tolerance`; the previous
strict half-budget statement and docstring are retained as a wrapper.
The shared basis-radius assembly similarly exposes
`initializationPostFirstKick_safeParametrixBudget_le_half_of_basisRadii`.
Its proof retains the quarter-share for the two weighted basis defects and
the quarter-share for the operator times the safe parametrix norm, yielding
a literal total budget at most `1/2`. The old strict-budget contract remains
unchanged and follows from the same proof, rather than a duplicate argument.

`eventually_normalizedPhysicalShell_analyticNet_safeParametrixHalfBudget`
supplies this uniform margin on the actual common shell/net event with the
same proved failure charge. The earlier actual strict-budget event remains
available under its original statement and docstring as a wrapper. This
fixed margin is needed for a quantitative empirical ridge bound; merely
positive pointwise ridge constants would not suffice for capture.
Next: transfer the half-margin through the existing empirical ridge theorem
and bound its denominator by the calibrated target norm radius.
All three edited owners passed direct Lean 4.34.0-rc2 verification
sequentially, using one MMNN worker pinned to CPU 0. The strengthened shared
assembly and actual half-budget event have only the standard axioms.

## Actual empirical target ridge with deterministic denominator

`quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius`
reuses the existing empirical safe-parametrix ridge theorem. The retained
half-margin bounds its numerator below by `1/4`; the existing parametrix
norm estimate bounds its denominator by `(1+normRadius)^2`. The resulting
quadratic lower bound has deterministic coefficient
`rho=1/(4*(1+normRadius)^2)`, rather than an uncontrolled sample-dependent
positive rate. No covariance or parametrix proof is reimplemented.

`eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower`
transfers the actual common shell/net event to the literal post-first-kick
normalized output covariance. It proves `rho>0` and the complete prior
probability lower bound for the event where every vector in the target L²
subspace obeys that quadratic lower bound. The canonical-step reach and
positive endpoint-mesh premises are supplied internally. The additional
`centeredTargetL2Energy>0` premise is the existing rank-two target interface's
nondegeneracy condition; it has not been silently omitted.

Next: express the deterministic normalized-shell ridge as an explicit
inverse-logarithmic rate, and connect target nondegeneracy to the manuscript
target assumptions. This proves target-subspace coercivity at the first
kick, not the full capture/tube trajectory or final training theorem.
Both edited owners passed direct Lean 4.34.0-rc2 verification sequentially
with one MMNN worker pinned to CPU 0. The quantitative transfer and actual
probability theorem have only the standard axioms. No source module was added.

## Explicit actual inverse-logarithmic target ridge

`eventually_normalizedShell_radiusRidge_ge_logPower` absorbs the fixed
target-dependent norm-radius coefficient into one extra logarithmic power.
For every nonzero rank, it bounds the deterministic safe ridge below by
`ell^(-(2*lambda+4*K+1))`, with no remaining target-dependent constant or
scalar numerical premise. It reuses the normalized radius identity and the
existing strict log-power comparison; `K,lambda` are nonnegative.

`eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower`
then supplies this literal inverse-log ridge on the actual first-kick target
subspace, keeping the complete proved shell/net probability charge. The
edited existing owner passed direct Lean 4.34.0-rc2 verification with one
MMNN worker pinned to CPU 0; both new theorems have only the standard axioms.
No source module was added.

The manuscript's target assumptions at `MMNN_GD.tex:589` require only a fixed
finite trigonometric polynomial of unit norm: constant targets are allowed.
Thus centered-energy positivity cannot be deduced from those assumptions.
The current rank-two empirical ridge keeps that premise explicit. Existing
`TargetConstantModeProjection` and centered-coordinate scaffolds identify
the zero-centered-energy target space as the span of `oneL2`; reuse that
one-dimensional case next instead of narrowing the main theorem to
nonconstant targets. Capture/tube closure and compatible larger-kick
first-loss bounds remain additional obligations.

## Constant-target branch of the same safe ridge

`quadratic_lower_on_targetL2Subspace_of_calibratedSafeHardCutoffParametrix_normalizedOutputCovariance_allTargets`
extends the existing calibrated safe ridge without a centered-energy
positivity premise. The positive-energy branch calls the existing rank-two
theorem unchanged. At zero centered energy, the reused
`TargetConstantModeProjection` theorem identifies the target subspace with
the span of `oneL2`. The same parametrix operator reduces to its constant
Riesz coordinate, its weighted defect constant becomes the literal constant
defect norm, and its safe norm is `1+norm(q0)`. Those identities feed the
existing normalized empirical/population ridge transfer. This is a
one-dimensional specialization of the existing proof, not a new stochastic
or covariance estimate.

The original rank-two public theorem and docstring are unchanged. No source
module was added. The previously missing local artifact for the existing
constant-mode module was checked as the one necessary prerequisite.
Next: use the all-target core in the analytic-net/radius bridge and the
actual inverse-log ridge event, preserving their older rank-two contracts.
The edited safe-ridge owner and the required constant-mode prerequisite
passed direct Lean 4.34.0-rc2 verification sequentially, with one MMNN worker
pinned to CPU 0. The new all-target core uses only the standard axioms.

## All-target analytic-net and deterministic-radius interfaces

`quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix_allTargets`
uses the all-target calibrated core with the existing literal analytic-net
covariance comparison. Its coefficient is the same exact safe ridge as
before, without centered-energy positivity as an extra premise.
`quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius_allTargets`
then retains the deterministic coefficient `1/(4*(1+normRadius)^2)`.
The existing half-margin and denominator comparison proofs are shared,
not reimplemented for a separate constant-target net.

Both older rank-two interface statements and docstrings remain unchanged
as wrappers. No new source module or additional stochastic event was added.
Next: propagate this all-target interface to the actual radius and
inverse-logarithmic ridge probability theorems, so their target assumptions
match the manuscript rather than a nonconstant-only restriction.
Both edited owners passed direct Lean 4.34.0-rc2 verification sequentially
with one MMNN worker pinned to CPU 0. Both all-target interfaces have only
the standard axioms. The retained historical centered-energy parameters
produce harmless unused-variable warnings in the backwards-compatible
wrappers; their original binder names were preserved intentionally.

## Actual inverse-log target ridge now covers the manuscript target class

`eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower_allTargets`
and `eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower_allTargets`
use the all-target analytic-net/radius bridge on the actual shell/net event.
Their target hypothesis is precisely unit population norm; no centered-energy
positivity or nonconstant-target assumption remains. The explicit inverse-log
rate `ell^(-(2*lambda+4*K+1))` and complete previously proved failure charge
are unchanged. The earlier rank-two statements and docstrings remain as
backwards-compatible wrappers.

This closes the target nondegeneracy gap for this first-kick empirical ridge
route, but not the final training theorem. Larger-kick first-loss compatibility,
the capture/tube closure, and the complete final trajectory assembly remain.
No new source module or separate constant-target stochastic event was added.
The edited actual-shell owner passed direct Lean 4.34.0-rc2 verification
with one MMNN worker pinned to CPU 0. Both new all-target probability
theorems use only the standard axioms. Historical wrapper premises retain
their original binder names and produce only unused-variable warnings.

## Twenty-commit publication checkpoint: actual all-target ridge route

The twenty local commits following `12830c6` were checked as a committed
publication snapshot, independently of unrelated worktree changes. The
published import audit reached 1,468 tracked sources with no missing imports.
The seven changed Lean owners and the existing constant-mode prerequisite
were compiled sequentially from `git show HEAD`, with Lean 4.34.0-rc2 and
one MMNN worker pinned to CPU 0. The isolated verification cache initially
lacked that newly reached constant-mode artifact; compiling its committed
source supplied it, and the complete targeted snapshot check passed.
No whole-project rebuild or unrelated source staging was performed.

The new actual all-target ridge theorems and their calibration path have
only the standard axioms. All twenty commits use the configured author
`YIMIN ZHONG <yzz0225@auburn.edu>`. The remote repository remains private.
Hosted CI is a separate check; the preceding published run was still in
progress at this checkpoint, so no hosted success is claimed here.

## Larger-kick first-loss compatibility by confidence reallocation

`eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent`
reuses the existing unconditional first-loss theorem for every kick exponent
at least its original prescribed exponent at the requested confidence `D`.
The proof chooses the higher allocation
`confidence=D+(3/2)*(lambda-lambdaPaper(D))`. It proves `confidence≥D` and
`lambdaPaper(confidence)=lambda`, then weakens the stronger inverse-logarithmic
failure charge back to `2*logTail(D)` using the existing antitone tail lemma.
All covariance, initial-field, renewal and first-update estimates are inherited
from the prior theorem unchanged; none is reproved or assumed as an interface.

This supplies first-step loss at most two at the same arbitrarily large kick
exponents needed by the normalized shell/ridge route. The original first-loss
API and docstring are unchanged, and no new module was added. Next: put this
first-loss cap and the actual all-target ridge on one initialization event,
then address the capture/tube conditions on that route.
The edited first-loss owner passed direct Lean 4.34.0-rc2 verification with
one MMNN worker pinned to CPU 0. The new larger-kick theorem uses only
`propext`, `Classical.choice` and `Quot.sound`. No dependency rebuild was run.

## Same-event first-loss cap and all-target inverse-log ridge

`eventually_measureReal_firstLoss_and_empiricalTargetLogRidge_lower` joins
the actual all-target covariance ridge and the first-update loss cap at the
same logarithmic kick exponent. Its common event gives loss at most two
for every continuation learning rate and the explicit ridge
`log(n)^(-(2*lambda+4*K+1))` on the manuscript target subspace.
The failure charge is the previously proved shell/net charge plus
`2*logTail(D)`. The exponent must satisfy both existing shell and first-loss
conditions; no constant-target exclusion or stochastic interface is added.

The proof reuses the finite-measure intersection ledger. The existential
first-loss failure event is contained in the previously supplied good-event
complement, so neither independence nor new event-measurability assumptions
are needed. No source module was added and existing declarations were preserved.

The next substantive obligation is residual alignment and covariance transport
over the stopped tube, not another proof of the initial target ridge. Existing
stopped-ball assembly already exposes the source-alignment, movement and
positive PL-strength conditions; these still need to be supplied on the actual
scheduled event. The final trajectory theorem is not yet closed.
The edited shell owner passed direct Lean 4.34.0-rc2 verification with one
worker pinned to CPU 0. The new joint-event theorem uses only `propext`,
`Classical.choice` and `Quot.sound`. No dependency rebuild was run.

## Actual physical-shell basis defects at the selected shrinking rate

`eventually_normalizedRefinedPhysicalShell_basisDefects_le_logRate` attaches
the new scalar radial calibration to the actual normalized refined shell.
Both literal affine defects, for `(a,b)=(1,0)` and `(-g.cosine(0),1)`, are
at most `tolerance*log(n)^(-rate)` on that event. Its previously proved
shell failure charge is unchanged. Rank positivity, window geometry and
curvature calibration are supplied internally, not assumed as interfaces.

The former fixed safe-basis theorem is now the zero-rate specialization
of this shared proof. Its statement, binders and docstring are preserved.
This reuses the same actual-event proof rather than maintaining a parallel
kernel argument, and introduces no source module. Next: retain this shrinking
defect when assembling the empirical covariance remainder and actual low-filter
bound; initialized-output splitting and stopped-filter propagation still remain.
The edited actual-shell owner passed direct Lean 4.34.0-rc2 verification
with one worker pinned to CPU 0. The new rate theorem and the preserved
safe-basis wrapper use only `propext`, `Classical.choice` and `Quot.sound`.
No dependency rebuild or whole-project check was run.

## Weighted empirical operator error at every fixed inverse-log rate

`eventually_normalizedShell_weightedWidthAccuracy_le_logRate` proves that
`2*n^(-a)*(1+NormRadius)` is eventually at most
`tolerance*log(n)^(-rate)`, uniformly in nonzero rank, for every positive
width exponent and tolerance. It uses the exact normalized-shell rank
cancellation and mathlib's logarithmic-power little-o theorem.

`eventually_normalizedShell_weightedAnalyticCurveNetOperatorError_le_logRate`
then applies this bound to the already proved actual mixed-net diagonal
operator accuracy `2*n^(-2/5)`. The canonical quantiles, kick scale,
Taylor degree, grid and mesh remain unchanged, and the kick-versus-width
condition is supplied internally. This retains a shrinking covariance
reconstruction remainder instead of weakening the operator error to a fixed
safe share. The historical safe-operator-tolerance theorem is now its
zero-rate, quarter-budget specialization, with the original contract preserved.

Both edited owners passed direct Lean 4.34.0-rc2 verification sequentially,
using one worker pinned to CPU 0; the new scalar and actual operator-rate
theorems use only `propext`, `Classical.choice` and `Quot.sound`.
No new source module or whole-project rebuild was introduced. Next: assemble
the shrinking defect and weighted operator shares on the actual common event,
then transfer this remainder to the actual low filter and initialized output.

## Shrinking covariance reconstruction remainder on the actual common event

`eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget`
joins the actual shrinking basis defects and weighted empirical operator
accuracy on the existing normalized physical-shell/analytic-net event.
The literal remainder `defectConstant + operatorError*safeParametrixNorm`
is at most `log(n)^(-rate)/2`, under `rate≥0` and
`lambda>10*K+2*rate`. The shell/net probability ledger is unchanged.
Neither radius, operator accuracy, basis norms nor probability is supplied
as an additional caller premise.

Each contribution fits a quarter of the shrinking rate. The defect proof
uses the exact safe-basis normalization, and the operator proof uses the
already proved parametrix norm-radius majorant. The fixed half-budget API
is its zero-rate wrapper, with statement, binders and docstring preserved;
no parallel kernel proof or source module was introduced.
Next: use this literal remainder in the actual covariance resolvent and
low-filter estimate, then complete the initialized-output and stopped-filter
parts of the paper. A positive ridge alone is not the final capture theorem.
The edited shell owner passed direct Lean 4.34.0-rc2 verification with
one worker pinned to CPU 0. The new logarithmic remainder theorem and
its fixed half-budget wrapper use only `propext`, `Classical.choice` and
`Quot.sound`. No dependency rebuild or whole-project check was run.

## All-target reconstruction to the full actual tangent low filter

`norm_and_defect_safeHardCutoffParametrix_le_allTargets` exposes the norm
and population reconstruction-error bounds of the same literal hard-cutoff
operator for every target, including the constant-target degeneration.
The existing all-target ridge now uses these shared bounds, rather than
maintaining its own constant-case reconstruction proof. Its public contract
and docstring are preserved.

`sq_norm_postFirstKickFullActualLowFilter_le_of_output_reconstruction`
reuses the finite-rank resolvent energy theorem to bound the full actual
tangent low filter directly from a reconstruction by the literal post-kick
output covariance. No strict-reference covariance or comparison-smallness
premise is needed. Its all-target safe-hard-cutoff application gives the
finite-scale estimate
`||lowFilter(f)||^2 ≤ (2*mu*B*(1+epsilon)+4*epsilon^2)*||f||^2`,
where `B` is the safe parametrix norm and `epsilon` is the actual covariance
reconstruction remainder. This retains the shrinking remainder proved on
the actual shell/net event and does not exclude constant targets.

Both results are in existing tracked owners; no untracked adapter or new
module was introduced. Next: select the logarithmic ridge scale and absorb
the target-dependent norm-radius coefficient on the actual event, then
complete initialized-output splitting and stopped-filter propagation.
Both edited owners passed direct Lean 4.34.0-rc2 verification sequentially,
with one worker pinned to CPU 0. The shared all-target reconstruction lemma,
preserved all-target ridge, direct actual reconstruction transfer and its
safe-hard-cutoff low-filter application use only `propext`, `Classical.choice`
and `Quot.sound`. No dependency rebuild or whole-project check was run.

## Initialized-output tail aligned with the physical-shell schedule

`eventually_measureReal_actualLowFilterField_bad_le_paperRate_of_largeKickExponent`
reuses the already proved actual smooth-filter Gaussian tail at every kick
exponent at least the paper confidence baseline. Affine confidence reallocation
preserves the physical kick and weakens its failure charge back to `log(n)^(-D)`.
Its only additional scalar condition is
`zeta + (lambda-2)/2 < (2/3)*Q`; no Gaussian, trace, covariance or shell estimate
is a new caller premise.

`eventually_measureReal_actualLowFilterField_bad_le_normalizedShellRate`
sets `Q=lambda+4*K+1` and supplies the ridge identity internally. Thus the
actual initialized-output smooth-filter tail uses exactly the same first kick
and normalized ridge `log(n)^(-(2*lambda+4*K+1))` as the all-target shell bound.
The threshold is `sqrt(log(n)^(-zeta))/96`, uniformly for each admissible smooth
cutoff, with failure charge at most `log(n)^(-D)` eventually.

Both declarations passed direct Lean 4.34.0-rc2 verification in their existing
owner, with one worker pinned to CPU 0 and only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. No new module or whole-project build was
needed. This corrects the earlier checkpoint's overly broad claim that the
Gaussian low-filter field estimate itself remained unproved: it already existed
in the paper schedule owner; the missing handoff was the kick/ridge calibration.
The rational target bound still needs its explicit smooth-filter resolvent
transfer, component-event assembly and stopped-filter capture/trajectory closure.

## Actual all-target low-filter rate with the supplied probability ledger

`eventually_normalizedShell_lowFilterCoefficient_le_logRate` selects
`rho=log(n)^(-(2*lambda+4*K+1))` and absorbs the fixed target norm-radius
coefficient. For a remainder at most `log(n)^(-rate)/2`, the finite-scale
low-filter coefficient is at most `2*log(n)^(-2*rate)`. The same strict gap
`lambda>10*K+2*rate` already used by the radial calibration suffices.

`eventually_measureReal_normalizedPhysicalShell_fullActualTargetLowFilter_lower`
applies this scalar result and the proved literal covariance comparison to
the actual physical-shell/analytic-net event. It gives
`||fullActualLowFilter(f)||^2 ≤ 2*log(n)^(-2*rate)*||f||^2`
for every `f` in the manuscript target space, at the literal first update
and full unnormalized tangent ridge `n*rho`, with the existing shell/net
failure charge. No centered-energy, reconstruction, covariance-comparison,
net-accuracy or event-probability estimate is a caller premise. Rank and
width nonzeroness, ridge positivity, mesh reach and all scalar signs are
supplied internally. No new source module was introduced.

The edited shell owner passed direct Lean 4.34.0-rc2 verification with one
worker pinned to CPU 0. Both new rate/probability theorems use only `propext`,
`Classical.choice` and `Quot.sound`; no dependency rebuild or whole-project
check was run. The target contribution to the fixed-filter entry estimate
now has an actual selected-rate probability theorem. The initialized-output
part of the entry residual and stopped-filter propagation/capture still remain;
this is not yet the final first-hitting theorem.

## Shared literal resolvent transfer to the manuscript smooth filter

`postFirstKickOutputRidgeQuadratic_le_of_output_reconstruction` extracts the
already proved literal covariance reconstruction argument into a shared
resolvent bound. The previous rational reconstruction theorem keeps its exact
statement and now calls that bound, rather than duplicating its proof.

`sq_norm_postFirstKickSmoothLowFilter_le_outputRidgeQuadratic` combines the
existing smooth-cutoff domination with output/full-tangent inverse order and
the exact finite-source resolvent identity. Its reconstruction corollary gives
`||smoothFilter(f)||^2 ≤ 3*(2*mu*||h||*(||f||+||remainder||)+4*||remainder||^2)`
from the literal identity `f=actualOutputCovariance(h)+remainder`.
No strict-reference condition is required. The factor three is explicit;
the rational and smooth filters are not identified.

The edited existing owner passed direct single-worker, CPU-0 verification
with Lean 4.34.0-rc2. The new shared resolvent and both smooth-transfer
declarations report only the three standard axioms. The preserved rational
reconstruction and safe-parametrix theorems also passed in that check.
Next: reuse the all-target hard-cutoff reconstruction norm/defect bounds for
the smooth estimate on the actual shell/net event, then assemble the entry
components and close stopped-filter propagation/capture.

## All-target safe hard-cutoff budget for the smooth filter

`postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix` extracts
the existing all-target norm/defect and empirical-covariance error argument
into one shared resolvent estimate. The historical rational safe-parametrix
theorem retains its statement and uses this estimate as a short wrapper.
`sq_norm_postFirstKickSmoothLowFilter_le_of_safeHardCutoffParametrix` transfers
the same budget to the paper smooth filter, with the explicit factor three.
Constant targets remain included; centered target energy is not a hypothesis.

The edited owner passed the direct Lean 4.34.0-rc2 check on one CPU-0 worker.
Both new declarations and the preserved rational theorem use only the three
standard axioms. The next step is supplying this smooth-filter budget on the
already proved actual physical-shell/analytic-net probability event.

## Actual smooth all-target filter rate on the supplied shell event

`eventually_measureReal_normalizedPhysicalShell_actualTargetRidgeQuadratic_lower`
exposes the actual resolvent estimate underlying the previously proved rational
target-filter probability theorem. The shell, analytic-net comparison and
scalar absorption proof now have a single owner; the historical rational
probability theorem retains its exact statement as a short transfer wrapper.

`eventually_measureReal_normalizedPhysicalShell_smoothTargetLowFilter_lower`
gives `||smoothFilter(f)||^2 ≤ 6*log(n)^(-2*rate)*||f||^2` simultaneously for
all admissible cutoff functions and all vectors in the manuscript target
space. It uses the same literal first kick, normalized ridge and actual
shell/net failure ledger as the rational result, under
`lambda>10*K+2*rate`. Constants are included. All covariance accuracy,
reconstruction, nonzero-width/rank and ridge-sign facts are supplied internally.

The edited shell owner passed direct Lean 4.34.0-rc2 verification with one
worker pinned to CPU 0. The shared probability estimate, smooth corollary
and preserved rational theorem report only the three standard axioms.
Next: apply this shrinking estimate to the target/bias residual, intersect
with the already aligned Gaussian field and correction events, and then
complete stopped-filter propagation/capture. The main theorem is still open.

## Actual smooth target/bias component at the entry threshold

`eventually_measureReal_targetBiasResidual_norm_bad_le_logTail` supplies the
literal target/bias norm cap `9/8` from the existing shared full-entry Gaussian
quantiles, with failure at most `log(n)^(-D)` for a unit population-norm target.

`eventually_measureReal_normalizedPhysicalShell_smoothTargetBias_lower`
intersects that cap with the actual smooth all-target estimate. Choosing
`rate=zeta/2+1` absorbs the fixed coefficient and gives the paper entry
threshold `sqrt(log(n)^(-zeta))/96` at the literal kick and common normalized
ridge, uniformly over all admissible cutoffs. Its failure ledger is the
already proved shell/net charge plus one `log(n)^(-D)` bias charge, under
`lambda>10*K+zeta+2`. No target-space membership, Gaussian norm bound or
cutoff estimate is a caller premise; constants are included.

Both additions passed direct Lean 4.34.0-rc2 verification in the existing
shell owner with one CPU-0 worker and only the standard three axioms.
The target/bias entry component is now supplied with an actual probability
bound. Next: match the actual correction tail to the same kick, intersect
the three component events, and close stopped-filter propagation/capture.

## Actual correction tail matched to the selected entry kick

`eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent`
reuses the already proved residual/net/envelope correction event. Confidence
reallocation starting from `max D zeta` realizes every sufficiently large
chosen kick exponent. Monotonicity then gives an actual correction-sum tail
at `sqrt(log(n)^(-zeta))/96`, with failure at most `log(n)^(-D)`.
No mixed-net, residual-cap or envelope estimate is a caller premise, and the
long correction proof is not duplicated.

The edited paper-schedule owner passed direct Lean 4.34.0-rc2 verification
on one CPU-0 worker. The new tail theorem reports only the standard three
axioms. The actual target/bias, initialized-field and correction bounds
can now be intersected at one physical kick and normalized ridge.

## Actual smooth entry residual assembled at one kick and ridge

`eventually_measureReal_normalizedPhysicalShell_smoothEntryResidual_lower`
intersects the actual target/bias event with the complements of the actual
initialized-field and correction tails. The existing three-component smooth
filter assembly gives `||smoothFilter(actualFirstUpdateResidual)|| ≤
sqrt(log(n)^(-zeta))/32` at the literal first kick and common normalized ridge.
The bound is stated for each admissible manuscript cutoff, without any
covariance, effective-dimension, reconstruction, field, correction or event
probability hypothesis. The explicit exponent inequalities are still visible.
The failure ledger is the physical-shell/analytic-net charge plus three
`log(n)^(-D)` component charges. No independence or unproved event
measurability is assumed in the intersections.

The edited shell owner and its newly explicit existing component-assembly
prerequisite passed direct sequential Lean 4.34.0-rc2 checks on CPU 0.
The new actual entry theorem reports only `propext`, `Classical.choice`
and `Quot.sound`. No new source file or whole-project build was introduced.
The former actual entry-component assembly gap is closed at compatible scalar
exponents. Parameter selection/ledger simplification and the stopped-filter
propagation/capture/trajectory closure remain; the main theorem is not complete.

## Selected entry exponents independent of the target

`eventually_measureReal_actualSmoothEntryResidual_selectedExponents` chooses
`K=D+2` and `lambda=20*K+6*zeta+10*D+100`. These explicit exponents depend
only on the requested confidence and tolerance, not on the target or net
degree. They discharge the physical-shell gap, the common kick baseline,
and the initialized-field margin internally. For every `R≥2`, the actual
smooth entry-residual probability estimate follows with no remaining scalar
calibration premise. Its ridge exponent is `2*lambda+4*K+1`; equivalently
the field tolerance schedule uses `Q=lambda+4*K+1`.

The edited shell owner passed direct Lean 4.34.0-rc2 verification with one
worker pinned to CPU 0; the selected-exponent theorem uses only the three
standard axioms. No new modules were added. This selects the entry schedule,
not the later learning-rate, stopped-transport or horizon schedule. The
remaining route is to connect the literal initialized-run entry, bounded
first loss and selected spatial-ball estimates to the existing stopped
capture theorem, then simplify its probability/horizon ledger and prove
the unconditional main theorem.

## Literal initialized-run entry premise

`eventually_measureReal_actualRun_smoothEntryResidual_selectedExponents`
transfers the selected actual entry estimate to the literal initialized
population-gradient run at post-entry index zero. The good event supplies
the filter bound for every later learning rate `etaInfinity`, since this
index is exactly the first simultaneous-gradient kick. Its residual is the
same `residualL2` used by the existing readable-shell stopped-capture theorem.
The selected exponents and actual failure ledger are unchanged.

The edited shell owner passed direct Lean 4.34.0-rc2 verification with one
CPU-0 worker; the adapter reports only the standard three axioms. The next
handoff is a same-event first-loss cap and the spatial-ball/transport budgets
needed by stopped capture, not another reconstruction or Gaussian proof.

## Literal-run entry and first-loss cap on one event

`eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_selectedExponents`
intersects the selected initialized-run smooth-entry event with the actual
first-loss event at the same kick. For each admissible cutoff, the resulting
event gives the time-zero filter bound and `initializedMMNNPostEntryLoss≤2`
for every later learning rate. The only additional failure charge is the
proved `2*log(n)^(-D)` first-loss charge. No entry-energy premise is needed.

The edited shell owner passed direct Lean 4.34.0-rc2 verification with one
CPU-0 worker, and the joint theorem reports only the standard three axioms.
The selected spatial-ball bounds and their kernel-motion, Taylor and step-size
calibration remain the next stopped-capture obligations. The event's failure
ledger still requires its final inverse-log simplification for publication
as the unconditional headline theorem.

## Manuscript inverse-log rate for the joint literal-run entry event

`eventually_actualSmoothEntryFailureLedger_le_logTail` absorbs the polynomial
width and stretched-exponential terms into the requested logarithmic rate,
using the existing log-versus-power estimate. The total joint entry/first-loss
charge is at most `(200*(D+20)+21)*log(n)^(-D)` eventually.
`eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_confidenceRate`
applies this scalar bound to the already proved literal-run event, without
changing the selected kick, ridge or tolerance.

Both additions passed direct Lean 4.34.0-rc2 verification with one CPU-0
worker and only the standard three axioms. The headline entry event now has
the manuscript failure-rate form, not an unsimplified width/net ledger.
The final confidence-shift corollary will absorb its fixed coefficient while
preserving target-independent parameter selection; stopped capture remains open.

## Joint actual entry event with the requested paper probability

`eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_paperRate`
raises the internal confidence to `D+1` and absorbs the fixed ledger
coefficient. For each admissible smooth cutoff, the actual initialized run
now has the entry-filter bound `sqrt(log(n)^(-zeta))/32` and first loss at
most two on an event of probability at least `1-log(n)^(-D)` eventually,
uniformly in the later learning rate. Its explicit kick and ridge exponents
still depend only on `D,zeta`, not on the target. Any rank exponent `R≥2`
is allowed here, so later spatial/capture calibration can choose it larger.

The edited shell owner passed direct Lean 4.34.0-rc2 verification on one
CPU-0 worker; the paper-rate theorem reports only the standard three axioms.
No new source modules were introduced. This closes the actual selected
entry event and its probability ledger, not the stopped trajectory theorem.

The publication import audit finds all 1,666 reachable local source modules
tracked. The batch reaches twenty local verified commits since `90d76b4`;
the committed-source gate passed all six changed owners and two necessary
prerequisites sequentially on CPU 0, using the published source versions
of their dependencies rather than the unrelated dirty worktree. The log
`/tmp/mmnn-publish-entry-batch.log` ends with `PUBLISHED SNAPSHOT CHECK PASSED`
and contains no errors or `sorryAx`. This is a targeted publication check,
not a whole-project build or a proof of the still-open main theorem.
The previous hosted run for
`90d76b4` completed successfully; the upcoming push needs its own CI result.

## Actual entry exponents represented in the existing capture ledger

`selectedQExponent_encode` and `selectedLambdaExponent_encode` express
calibrated entry exponents using the existing capture selectors.
`actualSmoothEntryExponents_selectedCaptureLedger` instantiates them for
the proved paper-rate entry choice with slack `1/4`. Its profile and target
parameters are nonnegative, the kick/tolerance selectors are exact, the
anchor is `lambda`, and the selected rank exponent is at least two.
The existing step exponent becomes `2*lambda+1/4`, and the time exponent
becomes `3*lambda+Q+1/2`.

The edited existing scalar-ledger owner passed direct Lean 4.34.0-rc2
verification on one CPU-0 worker. All three new declarations use only
standard axioms. This allows reuse of the stopped-capture scalar calculations
without choosing a conflicting entry kick or ridge. It does not yet supply
the capture data's spatial-ball events or prove unconditional first hitting.

## Shrinking radial parametrix budgets for the paper's fixed-filter route

## Actual entry event at the selected capture rank and learning rate

`eventually_measureReal_actualRun_selectedCaptureEntry_le_paperRate`
specializes the actual joint entry/first-loss event to the existing capture
ledger's rank exponent and later learning rate. It uses
`R=selectedRankExponent lambda Q lambda zeta (1/4)` and
`M_eta=selectedStepExponent lambda (1/4)`, with the same actual kick and
ridge `log(n)^(-(Q+lambda))`. Rank admissibility follows from the verified
entry/capture exponent alignment. The good event gives the literal-run
entry-filter cap and first loss at most two, with probability at least
`1-log(n)^(-D)` eventually. There is no free rank or learning-rate choice
left in this handoff.

The edited shell owner passed direct Lean 4.34.0-rc2 verification with one
CPU-0 worker; the new specialization reports only standard axioms.
The next step is constructing selected-capture data using the existing
analytic-net and TA1 spatial events, and preserving the older strict-core
interfaces as wrappers. The stopped-capture/main theorem remains open.

### Shrinking radial budgets

`eventually_localizedBoundaryContribution_le_logRate` and
`eventually_radialLocalizedRadius_le_logRate` strengthen the previously
constant-tolerance calibration to `tolerance*log(n)^(-rate)`, uniformly in
every nonzero rank, under `rate≥0` and `lambda>10*K+2*rate`.
The endpoint contribution fits half the square of that shrinking tolerance;
the sharp radial interior error fits the other half. The proofs reuse the
existing rank-normalized kernel estimate, endpoint coefficient bound,
log-log little-o theorem and L2 radius assembly. No new analytic estimates,
source modules or assumptions about the actual initialization event were added.

This follows the manuscript fixed low-filter mechanism. A fixed safe budget
is enough for a positive target ridge but not for a vanishing filtered target
error. The new rate removes that scalar calibration gap. It still needs to
be attached to the actual physical shell and combined with the actual
covariance resolvent estimate, initialized-output split and stopped-filter
transport. The older direct target-alignment PL interfaces alone do not
constitute the manuscript's capture proof.
The edited radial-calibration owner passed direct Lean 4.34.0-rc2 verification
with one worker pinned to CPU 0. Both new inverse-log rate theorems use only
`propext`, `Classical.choice` and `Quot.sound`; no dependency rebuild was run.

### Actual common event at the selected capture schedule

`eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower` combines
the verified actual run's time-zero smooth-filter bound and first-loss cap
with the scheduled analytic-net event and the initialized TA1 spatial input
event. All four hold on one event with failure at most
`18*log(n)^(-D) + exp(-n^(1/5)/4)`, at the already selected rank, ridge,
kick and later learning rate. This is an unconditional initialization
probability bound for each supplied smooth spectral cutoff, not a premise
asking the caller for event probability or source alignment.

The proof reuses the three existing probability estimates and two event
intersection bounds. Giving the analytic net an explicit typed set binding
also avoids a Lean 4.34.0-rc2 escaped-local-variable elaboration failure
in the nested selected schedule. The complete edited shell owner passed
direct verification with one worker pinned to CPU 0; the new theorem uses
only `propext`, `Classical.choice` and `Quot.sound`.

Next: specialize the existing selected stopped-capture argument to net-event
inputs, retaining the older strict-core interfaces as wrappers, then supply
those inputs from this common event. The final capture/main theorem is still
open; this event bound alone does not establish tube invariance or hitting.

### Net-only whole-ball regularity and kernel transport

Verified the pending net-good-event specializations in `Paper/RegularityBall`
and `InitializationPostKickMatrixFieldBallHiddenTransport`. Their original
source-core statements remain compatibility wrappers, extracting the
analytic-net component. The shared proofs supply the same sharp-row
whole-ball Jacobian/Hessian bounds and normalized tangent-kernel movement;
they do not need the strict source-alignment component of that core event.

Both complete edited owners passed direct Lean 4.34.0-rc2 checks sequentially
on CPU 0. Printed theorem dependencies contain only standard axioms. Two
unchanged, missing candidate-step prerequisites were also checked locally;
no whole-project build was run. This removes an unnecessary event input
from transport, not the remaining actual-event-to-capture assembly.

### Deterministic capture from the net and spatial events

Verified the pending `readableShellSpatialBounds_of_scheduledTA1NetGoodEvent`
and `initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent`.
The first assembles the readable whole-ball bounds from the net event and
TA1 event; the second reuses the existing stopped-prefix argument to obtain
capture-or-PL and hitting. Older strict-core interfaces remain wrappers.
This is the paper's fixed entry-filter/whole-ball transport route, without
reproving its deterministic descent machinery or assuming source alignment.

`ScheduledFixedFilterSpatialCapture` and
`InitializationPostKickScheduledSpatialCapture` passed full file checks
sequentially with one CPU-0 worker; printed dependencies are standard only.
Their scalar drift, Taylor, step and kernel-motion budgets are still explicit.
The next selected-schedule specialization must discharge them and connect
the actual common event; deterministic hitting alone is not the main theorem.

### Selected net-only capture and width-only horizon

`SelectedTA1ScheduledNetCaptureData` removes the strict source-alignment
core from the selected-schedule capture inputs. The existing long scalar
proof is shared by
`eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1NetSchedule`:
the chosen late-step rate supplies the step, drift, Taylor and kernel-motion
budgets uniformly for entry energies between the tolerance and a fixed cap.
The needed uniform Jacobian/Hessian bounds reuse the pending
`InitializationSelectedTA1RegularityEnvelopeBounds` scaffold.

`eventually_initializedPostEntry_captureBy_selectedLogarithmicHorizon_of_selectedTA1NetSchedule`
reuses the existing scalar horizon comparison to give the width-only
logarithmic hitting horizon. There is no second copy of the long scalar
capture proof. The fixed-rate strict-core interfaces are projections of the
net-only result, with explicitly separate names/data. The published
arbitrary-rate `SelectedTA1ScheduledCaptureData` and its original hitting
theorem are preserved verbatim; replacing them was an API incompatibility
in the older pending draft, not needed by the actual-event route.

The required missing prerequisites and edited ancestors were checked
sequentially with one CPU-0 Lean 4.34.0-rc2 worker. The regularity-envelope
owner passed; the complete selected-capture owner also passed after expanding
`div_pow` in an older squared-quotient scalar lemma. Both new capture/horizon
results and retained compatibility results report only standard axioms.
Logs: `/tmp/mmnn-net-capture-route.log` (prerequisite passes and the original
quotient-rewrite failure), `/tmp/mmnn-selected-net-capture-final.log` (fixed
scalar proof), and `/tmp/mmnn-selected-net-capture-compatible.log` (final
successful owner check, including the unchanged published API).

Next: supply this net-only data from the verified actual common event and
the already available eventual threshold, rank, kick and stopped-radius caps.
Then assemble the actual first-hitting probability and expose the stopped
half-descent/geometric conclusions. Neither the conditional net-only result
nor its horizon comparison alone is the unconditional main theorem.

### Automatic selected capture data on the actual-entry event

`eventually_selectedTA1Capture_of_net_TA1_and_actualEntry` now fills the
selected net-only capture record automatically. The actual scheduled
Gaussian thresholds are eventually at most two; the rank, target coefficient
and first-kick caps follow from existing asymptotic lemmas. The stopped-radius
fit follows from the actual entry energy cap. On the uncaptured branch the
net and TA1 memberships and full entry-filter estimate therefore yield
logarithmic-horizon hitting, without caller-supplied record fields, step
budgets or radius fit. The already-captured branch uses index zero.

The complete edited selected-capture owner passed direct Lean 4.34.0-rc2
verification with one CPU-0 worker. The new theorem reports only standard
axioms; log `/tmp/mmnn-actual-net-data-capture.log`. The probability splice
into the actual common event is implemented separately and still pending
its own file check at this checkpoint.

### Actual logarithmic-horizon hitting probability

`eventually_measureReal_actualRun_selectedCaptureHitting_lower` now gives an
unconditional initialization probability bound for the literal initialized
post-entry loss trace: its first loss is at most two and it hits
`log(n)^(-zeta)` by the selected logarithmic horizon. The failure charge is
`18*log(n)^(-D) + exp(-n^(1/5)/4)`. Its only mathematical inputs are positive
confidence/accuracy exponents and a unit-normalized fixed real trigonometric
polynomial; no analytic certificate, event-probability premise, capture record
or spectral cutoff is supplied by the caller.

The proof maps the existing actual common event into hitting using the
automatic capture-data theorem. A concrete clipped ramp satisfies the four
pointwise facts in `TeXSmoothSpectralCutoff`; no claim that this ramp is
infinitely differentiable is made or needed by the deterministic interface.
A local parameterized predicate holds dimension-dependent instances fixed
while the pure exponent-ledger equalities rewrite its scalar arguments.
Direct rewrites inside the indexed sample/operator types failed Lean's
dependent-motive check; the encapsulation avoids transport of those instances.

The isolated splice and complete edited physical-shell owner both passed
Lean 4.34.0-rc2 verification with one CPU-0 worker. The actual hitting theorem
reports only standard axioms; final log `/tmp/mmnn-actual-hitting-probability.log`.
The selected-capture import has no back-import to this shell owner.

Still required for the complete manuscript statement: absorb the residual
stretched-exponential charge into the inverse-log rate, supply positive
exponents and a width threshold, account for the source-index first-kick
offset, and expose the stopped half-descent/geometric and explicit first-hit
conclusions on the same event. Post-entry hitting alone is not claimed to
be the full source-indexed main theorem.

### Paper-rate normalization of the actual hitting event

`eventually_stretchedRenewalCharge_le_logTail` reuses the existing log-power
exponential decay lemma and log-versus-power little-o theorem to absorb
`exp(-n^(1/5)/4)` into any fixed inverse-log tolerance.
`eventually_measureReal_actualRun_selectedCaptureHitting_paperRate` consequently
gives the actual post-entry hitting/first-loss event probability at least
`1 - 19*log(n)^(-D)`, with an absolute coefficient and no extra hypothesis.

The isolated additions and complete edited physical-shell owner passed
direct Lean 4.34.0-rc2 checks with one CPU-0 worker; both new theorems use
only standard axioms. Final log `/tmp/mmnn-actual-hitting-paper-rate.log`.
The remaining geometric conclusion will reuse the existing
`PrefixOneStepDescent.exponential_bound`; the readable-shell argument already
proves the needed whole-prefix half-descent internally, but its published
interface does not yet expose that certificate. Preserve its old statement
as a projection of a stronger export instead of reproving the stopped path.

### Geometric decay through the least first hit

`ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell`
exposes the whole-prefix half-descent already proved inside the readable-shell
stopped argument. Its original capture-or-PL/hitting interface is a projection,
with the original docstring and signature retained. The candidate-segment and
stopped-ball proof is shared, not copied into a second argument.

`ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL` uses
`Nat.find` to select the least hit from the existing finite hitting witness.
Before that index, the capture-or-PL disjunction yields actual PL. It then
reuses `postEntry_exponential_bound_of_local_halfDescent_pl`, with the exact
energy radius, to give the exponential estimate through the first hit.
It does not assume or claim PL after capture.

`ScheduledMMNNRun.firstHit_geometric_of_readableShell` composes those results
on the same spatial and entry certificate. The least hit is bounded by the
paper horizon; every preceding loss exceeds the tolerance; exponential decay
holds up to and including the hit. This is the manuscript stopped-geometric
conclusion at the deterministic readable-shell layer, not yet its actual
initialization probability export.

Both edited owners passed direct Lean 4.34.0-rc2 checks sequentially on CPU 0;
all new theorems report only standard axioms. Logs:
`/tmp/mmnn-first-hit-geometric-prefix.log` and
`/tmp/mmnn-readable-shell-first-hit-geometric.log`.
Next: carry the certificate through the net/TA1 and selected scalar adapters
into the actual common event, then assemble the source-index shift, explicit
ceiling horizon, positive exponents and width threshold of the full theorem.

### Net/TA1 geometric adapter

`initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent`
exports the least hit, absence of any earlier hit, and exponential decay
through that hit for the literal initialized population-gradient run.
The existing net/TA1 spatial construction is shared with the old
capture-or-PL/hitting interface; its original docstring and signature remain
as a projection. The half-descent certificate from the readable shell and
the existing abstract first-hit theorem supply the new conclusion.

The complete edited adapter owner passed direct Lean 4.34.0-rc2 verification
with one CPU-0 worker. All new and retained interfaces report only standard
axioms; log `/tmp/mmnn-net-TA1-geometric-adapter.log`. The required rate bound
is obtained from the same `etaInfinity*n*mu≤1/4` premise after exposing the
literal rate, rather than relying on an unreduced run projection.
The selected scalar specialization is implemented and still pending its
separate owner check at this checkpoint.

### Selected-schedule least-first-hit geometry

`eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule`
now exports least-first-hit geometric decay alongside the existing capture,
PL alternative, and derived scalar margins. The long scalar calibration proof
is shared; the published capture-or-PL interface keeps its original docstring
and signature as a projection. No PL or decay is assumed after the first hit.

The complete edited owner passed Lean 4.34.0-rc2 verification with one CPU-0
worker; all new and retained printed interfaces use only standard axioms.
Log: `/tmp/mmnn-selected-TA1-geometric-schedule.log`.
Next: expose this prefix on the automatic net/TA1/actual-entry constructor,
retaining the source-index horizon reserve, then lift the same event through
the actual initialization probability bound.

### Automatic actual-entry geometric constructor

`eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry`
derives the least-hit geometric certificate directly from the analytic-net,
TA1, actual filtered entry, and entry-loss cap events. It supplies the scalar
record internally and retains `tau+1` within the width-only logarithmic
horizon. The already-captured case uses `tau=0`. The original hitting-only
constructor is a projection with its docstring and signature preserved.

The full edited owner passed single-worker CPU-0 Lean 4.34.0-rc2 verification,
with only standard axioms: `/tmp/mmnn-actual-entry-geometric-constructor.log`.
The probability extension and manuscript source-index adapter are drafted
but are not counted as verified at this checkpoint.

### Actual initialization probability for least-hit geometry

`eventually_measureReal_actualRun_selectedFirstHitGeometric_lower` lifts the
least-hit geometric prefix and source-index horizon reserve onto the existing
common initialization event. The earlier hitting-only probability interface
retains its docstring and signature as an event projection.
`eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate` absorbs
the same stretched-exponential charge and gives failure at most
`19 * logarithmicTailTolerance n D`, together with the absolute entry cap two.
No analytic record or trajectory estimate is assumed by either new theorem.

The full edited probability owner passed direct Lean 4.34.0-rc2 verification
on one CPU-0 worker, with only standard axioms. Log:
`/tmp/mmnn-actual-probability-first-hit-geometric.log`.
The manuscript-indexed headline owner is drafted and pending verification;
its status must not be inferred from this probability-owner check.

### Manuscript-indexed finite-width headline

`MMNNTrain/Paper/FiniteWidthFirstHitting.lean` now supplies a locally verified
`finiteWidthFirstHitting` theorem. The five explicit positive exponents are
chosen from `D,zeta` before the target is quantified; an eventual threshold
`n0≥2` is then extracted for each unit-norm real trigonometric polynomial.
The event gives entry loss at source iterate one at most two, a least hit
at or after that iterate within the floor-logarithmic horizon, exponential
decay through that hit, and the manuscript's explicit ceiling bound.
The failure bound is `19 * logarithmicTailTolerance n D`.

The short source-index adapter reuses the actual post-entry probability
certificate. It converts `t` to `t+1` and `paperHorizon` to the explicit
`ceil(4/(etaInfinity*n*mu)*log(2E/epsilon))`; it neither duplicates the
stopped proof nor assumes decay after capture.

The new owner passed direct single-worker CPU-0 Lean 4.34.0-rc2 verification,
and its headline and adapters print only standard axioms. Log:
`/tmp/mmnn-paper-finite-width-first-hitting.log`.
This is a source-level verified headline milestone, not yet a fresh published
snapshot/CI validation. Next: committed dependency-route audit, intentional
export integration, and final source/statement correspondence checks.

### Exact-iterate scalar continuity

`InitializedRunScalarContinuity.lean` proves continuity of every coordinate
of the actual exact simultaneous-GD iterate by induction on the concrete
recurrence, reusing the existing decoded gradient continuity theorems.
Its coordinate encoding decodes to exactly the original fixed sample and
trainable iterate, not a surrogate dynamics. Compact-source integration
then gives continuity of the actual population loss at every source index.

Both theorems passed direct single-worker CPU-0 Lean 4.34.0-rc2 verification
with only standard axioms: `/tmp/mmnn-initialized-run-scalar-continuity.log`.
Next: derive measurability of the complete headline event from these scalar
loss maps. The isolated committed-route check has also identified missing
links for newer unchanged artifacts in its older temporary layer; those
links have been added without replacing its verified isolated outputs.

### Measurable full headline event

`measurableSet_sourceFiniteWidthFirstHittingEvent` proves measurability of
the entire entry-cap/least-hit/geometric-prefix/explicit-ceiling event.
It reuses exact-iterate scalar continuity, Mathlib's natural-ceiling
measurability, and countable unions/intersections over the time indices.
No event measurability is left as an assumption of the headline.

The committed dependency-route check passed after repairing its temporary
artifact links. Logs: `/tmp/mmnn-published-first-hitting-headline.log`
(verified prefix) and `/tmp/mmnn-published-first-hitting-resume.log`
(verified remainder and success marker). The updated headline owner then
passed against that isolated committed artifact layer, with only standard
axioms: `/tmp/mmnn-paper-main-event-measurability.log`.
Only the previously uncached, unchanged Mathlib floor/ceiling prerequisite
was compiled additionally; no whole-project rebuild or cache deletion was
performed. The finite-minimum projection and staged root export remain
pending their separate checks.

### Literal finite minimum

`sourceFiniteWidthLossMinimum` expresses the minimum of the actual source
losses at all indices from zero through the logarithmic horizon.
`sourceFiniteWidthLossMinimum_le_of_mem` proves the manuscript's displayed
minimum inequality on the same measurable least-hit event, using Mathlib's
finite-set minimum and nonempty-range lemmas. It is not a substitute bound
on a different terminal iterate.

The complete edited headline owner passed again against the isolated
committed dependency layer, with only standard axioms:
`/tmp/mmnn-paper-main-finite-minimum.log`. The root export is next; only its
one intended import is staged, leaving unrelated root worktree edits out
of the commit.

### Final main-theorem publication gate

The manuscript main theorem is now formalized end to end in
`MMNNTrain/Paper/FiniteWidthFirstHitting.lean`, including the literal finite
minimum projection and measurability of the complete probability event.
Its only mathematical inputs are positive `D,zeta` and a unit-norm real
trigonometric polynomial target; no analytic certificate, stopped-trajectory
estimate, or measurability premise is supplied by the caller.

The final exact committed-source check passed against the isolated committed
dependency artifacts. All five printed headline/event/projection interfaces
use only `propext`, `Classical.choice`, and `Quot.sound`. Log:
`/tmp/mmnn-paper-main-final-committed.log`. The committed import audit finds
1694 reachable project owners, all tracked; none requires an untracked
draft. Earlier isolated checks cover the changed owners and the necessary
dirty dependencies' committed versions.

The proposed umbrella import was withdrawn after its check found dozens of
uncached alternative-route modules outside the paper proof. Both the live
and staged versions have had only that proposed import removed. Existing
umbrella/worktree edits were preserved. Use the direct paper module rather
than interpreting this checkpoint as a clean build of the legacy umbrella
or a verification of every historical alternative module.

`PAPER_MAIN_THEOREM.md` records the statement correspondence, direct entry
point, and targeted build command. This audit checkpoint is the twentieth
local commit since `af8a1c2`; the batch is ready for the requested normal
push. Hosted CI for that publication remains a separate, unverified check
until its run completes. No full-project rebuild or cache deletion was used.
