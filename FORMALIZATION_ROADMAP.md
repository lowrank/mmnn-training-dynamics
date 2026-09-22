# MMNN first-hitting theorem: Lean roadmap

## Scope and source boundary

This project targets Theorem `thm: main` (``Finite-width first hitting'')
in [MMNN_GD.tex](MMNN_GD.tex), especially equations `main hitting
conclusion`, `main geometric conclusion`, and `main explicit horizon`.
It uses Lean `v4.34.0-rc2` and the matching Mathlib release.

The manuscript's proof is intentionally divided at its actual logical
interfaces.  We will not state the theorem as an axiom and we will not turn
the probabilistic and analytic estimates into opaque assumptions without
recording precisely what they must prove.

## Economic dependency path

1. **Scalar exponent ledger.** Formalize the ordered choices in
   `lem: final scalar check`: the entry exponents determine `Q` and
   `lambda`; these determine `K_anc` and `R`; then `M_eta` and `M_T`.
   The first deliverable proves positivity and the strict rank/step-size
   margins from the displayed formulas.
2. **Deterministic descent kernel.** Formalize the discrete part of
   `lem: decay`: Taylor descent plus the Hessian/step-size/PL conditions
   gives a nonnegative one-step contraction; that gives a power bound, the
   exact displayed logarithmic horizon gives a hit, and the least hit is a
   genuine first-hitting index.  This is independent of neural-network
   representation details and can be reused by every later certificate.
3. **Certificate-to-main-theorem bridge.** Package the concrete entry and
   spatial event as a measurable outcome event.  On this event, the exact
   GD trajectory supplies the one-step contraction and the scalar ledger
   supplies the terminal bound.  Lean then derives the high-probability
   first-hitting conclusion by event inclusion and measure monotonicity.
4. **Analytic certificates, in paper order.** Discharge the certificate
   fields from (a) exact first-update identities and shell geometry,
   (b) target parametrix plus empirical ridge, (c) conditional Gaussian
   split for the initialized residual, and (d) uniform tangent/Hessian
   bounds on the stopped ball.  Each belongs in its own module and must
   expose its failure probability.
5. **Concrete population-gradient realization.** The sine MMNN, population
   loss, exact simultaneous GD, pointwise first variation, and tangent
   pairing are now present.  The source regularity, tangent-coordinate
   integrability, compact-rectangle domination lemmas, and concrete
   parameter-line population-loss derivative are also proved.  The
   integral-coordinate gradient pairing and `IsPopulationGradientAt` are now
   proved for every continuous target.  The exact-update specialization is
   also available for trajectories using that field.
6. **Full probabilistic realization.** The source-faithful finite-product
   initialization law, individual coordinate marginals, and pairwise product
   laws are proved from continuous uniforms and Mathlib Gaussians.  Connect
   this concrete GD trajectory to the first-update shell, target parametrix, conditional
   Gaussian split, and uniform tangent/Hessian events.  Only after all four
   analytic modules are proved can the source theorem be exported with no
   certificate hypotheses.

## Current economical target-reference subpath

For a nonconstant target, reference positivity now follows a raw two-row
route rather than a fixed-fiber Gaussian-kernel strict-PD route:

1. Select a nonzero positive-frequency Fourier coefficient from positive
   centered target energy.
2. Use a near-identity hidden coordinate and one outer sine/cosine row to
   retain a nonzero centered-target correlation at a small positive scale.
3. Pair that row with an exactly constant row, zero-extend it to width
   `2 + m` and rank `1 + s`, and use interior compact coordinates for support.
4. Factor the literal raw two-target Gram as a two-column analysis minor times
   its transpose. Its determinant is a positive normalization factor times
   the square of the selected correlation.
5. Lift the open positive raw-determinant event through the exact finite
   product support theorem, then apply the compiled raw-Gram-to-reference
   Fubini/PSD bridge and the existing rank-decaying determinant tail.

All five interfaces are now compiled in
`InitializationNearIdentityTwoRowTargetBasisTestWitness.lean`. Its final
theorem selects a positive `epsilon < 1` by the explicit scalar radius
`min 1 (D / (1 + S)) / 2`, transfers the selected Fourier correlation, and
therefore proves a strictly positive deterministic reference determinant from
positive centered target energy at every width `2 + m` and rank `1 + s`.
This route applies only to positive centered energy; the normalized
constant-target branch needs a separate output-bias argument.

The raw direct-Taylor determinant now reaches this same bounded deterministic
reference without an assumed random-truncated-mean reference tail.
`InitializationDirectTaylorTargetBasisTestActualBridge.lean` compares the
literal raw Taylor Gram with the literal bounded actual-test Gram outside the
existing common-environment and outer-row failures. The successor
`InitializationDirectTaylorTargetBasisTestReferenceTransfer.lean` transfers
the existing unconditional bounded-reference tail through that comparison and
the finite `2 x 2` determinant stability bound. Its cap is the canonical
finite sum of all four factorial Taylor-entry budgets, so no caller-supplied
uniform-cap premise remains. This is a valid tail reduction with no unproved
mean-reference-tail charge, but its displayed cap and positive
reference-margin premises are not yet calibrated to theorem scale: the open
analytic work must make the determinant loss smaller than the margin while
keeping the displayed charges small.

## Line estimate and completion boundary

### Disjoint anchor-block probability primitive (unverified source addition)

`InitializationOuterFeatureAnchorBlocksIndependence.lean` specializes the
existing Mathlib finite-set independence theorem to two disjoint initialized
outer phase/weight anchor blocks.  Its second theorem gives the exact product
formula for two measurable block events.  It also proves the corresponding
independence and a.e. product formula under the literal conditional product
kernel given the common non-outer-feature environment.  Since that kernel is
constant, the module additionally exposes a named conditional kernel and an
exact *every-environment* factorization for two disjoint projected blocks.
It then applies the new general pair-fiber integration lemma to give a
concrete two-block conditional amplification interface: two measurable,
environment-dependent anchor failures of conditional charge at most `q` cost
`q^2`, plus only the common-environment complement.  The remaining analytic
work is exactly to establish those blockwise anchor-margin bounds; this does
**not** claim that they already hold.

`InitializationReferenceCosineAnchorTwoBlockAdaptiveTail.lean` now connects
that probability primitive to the literal adaptive five-row determinant
event.  It extracts the deterministic anchor-margin-to-selected-minor
inclusion from the one-block proof, permits the two disjoint blocks to use
different injected selectors, and shows that adaptive-minor failure requires
both anchor margins to fail.  Thus a shared conditional fiber charge `q`
becomes `q^2`; no numerical or uniform lower bound for `q` is asserted.

### Literal finite covariance-matrix concentration (unverified source addition)

`InitializationFrozenHiddenTaylorFiberCovarianceMatrixFiniteTest.lean`
packages the literal complete-row frozen cosine covariance as a finite matrix
of centered bilinear entries.  Its bad event ranges over ordered pairs of a
finite test family.  Rather than introduce a matrix concentration theorem, it
reduces every entry to the already available quadratic Hoeffding bound by real
polarization; a test norm bound `B` gives the exact `2 B` polarized bound.
Outside that event, every reassembled conditional covariance entry differs
from its product-fibre mean by strictly less than the selected threshold.
This is the finite-net empirical-covariance component of the manuscript
route.  It deliberately does not assert a population limit, a chart modulus,
or the fifth singular margin.

`InitializationFrozenHiddenTaylorFiberCovarianceMatrixConditionalLaw.lean`
then transports the entire finite centered matrix through the existing
common-environment product kernel.  Its named Markov kernel and exact
`HasCondDistrib` theorem retain the full matrix law, rather than losing the
off-diagonal correlations by applying scalar conditional laws separately.
It is still source-only and does not itself integrate the finite-net tail.

`InitializationFrozenHiddenTaylorFiberCovarianceMatrixGlobalTail.lean`
integrates the uniform polarized charge through that matrix kernel.  It gives
an unconditional finite-test covariance-matrix tail for every deterministic
finite family, while preserving the exact common-environment dependence of
the fibre mean.  The remaining gap is therefore not finite concentration: it
is the construction of the growing chart family, its population comparison,
and the uniform fifth singular-value margin.

The paired literal sine covariance now has the same bilinear Gram and real
polarization formulas as the cosine covariance.  This is the deterministic
`K_{s,n}` counterpart needed for the manuscript's two-factor covariance
product.  `InitializationFrozenHiddenTaylorFiberSineCovarianceHoeffding.lean`
now gives its fixed-direction complete-row Hoeffding tail by the same bounded
independent-sum theorem used on the cosine side, and its finite-test successor
unions those quadratic deviations.  The polarized bilinear successor now
controls every finite sine covariance matrix entry.  Its matrix conditional
law and unconditional integrated tail now reuse the same entrywise Borel event
as cosine, avoiding a second measure-theoretic integration proof.  The
new simultaneous sine--cosine good event charges only the sum of those two
tails, which is the finite covariance event needed for a fifth-margin
perturbation.  The remaining work is chart uniformization and comparison to
the compact population kernel.

This is a planning estimate, not evidence that the missing results hold.  The
active worktree currently contains **197,012** Lean source lines in 1,535
modules: 181,844 lines in tracked modules and 15,168 in untracked source
additions.  This is an implementation inventory, not verification evidence.
It includes the finite stopped-prefix, stopped-region, candidate-segment, and
full-entry manuscript-budget closures.  Reusing the existing
finite-dimensional, measure-theoretic, and calculus results in Mathlib, the
remaining quantified work is now estimated at roughly **17,000--31,000**
additional Lean lines.  The earlier 43,400--72,500 top-down forecast included
separate first-update, stopped-dynamics, and tail-plumbing constructions that
are now present as source-level routes.  The revised estimate is dominated by
the manuscript-aligned analytic tail: 9--16k for the literal sine/cosine
finite-covariance convergence and fifth-margin event, 5--10k for its
compact-chart Gaussian small-ball transport, and 3--5k for the remaining
certificate/event closure.  It assumes reuse of the existing finite
probability, small-ball, and stopped-dynamics interfaces rather than a second
parallel route.  It remains a planning estimate, not evidence that the
unconditional theorem is proved.

Measured by logical closure rather than lines, the project is presently about
78% complete: the exact model, gradient/descent bridge, initialization law,
finite tail ledgers, compactified first-kick score factorization and mesh
regularity, certificate-to-hitting implication, and the finite candidate
stopped-region architecture are compiled.  In particular,
`StoppedTrajectoryPrefix.lean` proves that local half descent gives the
energy/radius bootstrap, local PL gives contraction through the exact paper
horizon, and `InitializedStoppedPrefixCertificate.lean` exports that result
to the actual initialized probability event.  `StoppedTrajectoryRegion.lean`
then proves, by the same finite energy induction, that local half descent on
the actual radius-and-loss stopped region preserves both invariants through
the horizon.  The new `CandidateSegment.lean` gives the literal simultaneous
GD segment and its Euclidean/Frobenius geometry; `CandidateTaylorDescent.lean`
converts a complete-segment Taylor bound plus stability into half descent;
and `StoppedCandidateRegion.lean` formalizes the manuscript's
`3 rho / 4 + rho / 10 < rho` order before invoking Taylor.  Its exact
paper-horizon capture theorem is exported to the initialized probability
event by `InitializedCandidateTaylorCertificate.lean`.  The new analytic
reduction layer supplies four literal bridges: `CandidateRadiusBudget.lean`
proves the manuscript's strict `3 rho / 4` radius budget from its displayed
entry-energy, logarithmic, and step-size scalars; `CandidateStepMargin.lean`
turns a squared population-gradient envelope into the all-fraction candidate
margin; `PopulationLossCandidateTaylor.lean` proves the exact first derivative
of the population loss on that actual segment; and `StoppedRegionPL.lean`
turns a uniform product-measure tangent-energy lower bound on the true ball
into concrete population-gradient PL for the scheduled run.  None supplies
the random entry event, the uniform tangent lower bound, or the Hessian/Taylor
remainder bound.  This is not yet an unconditional statement of `thm: main`.

The finite tangent Gram kernel and its positive-semidefinite finite quadratic
forms are now available without an operator-theory wrapper.  The next
operator step is to control this concrete kernel along the entry shell, not
to introduce a second abstract kernel model.

A reusable unit-mass normalized-integral envelope now turns a pointwise
absolute bound into the same integral bound.  It is a direct invocation of
Mathlib's norm-integral estimate and avoids repeating source-measure algebra
in the first-kick and entry calculations.

The exact population-gradient norm is now its finite product-measure
tangent-kernel energy, after a compact-square integrability and Fubini
argument.  This makes the later PL step a quantitative lower bound for this
concrete energy, rather than a separate gradient identity.  The corresponding
energy-lower-bound-to-PL implication is now a one-line checked bridge, so the
eventual parametrix needs only establish its exact displayed product-energy
bound.

The deterministic post-entry bookkeeping now converts the manuscript's
weighted energy budget into an accumulated path-length bound and, through a
finite Euclidean flattening plus Mathlib's triangle inequality, into the true
endpoint displacement bound.  The later stopped-ball proof still needs the
actual regularity/PL estimates that supply that budget.

The first population-gradient kick is also reduced exactly to the normalized
finite inner-feature kernel.  The remaining entry work is therefore a
quantitative statement about this exact identity under the initialization
law, rather than a surrogate or frozen-residual update.

The recursive exact population-gradient run is now pulled back to every
sample of that finite-product initialization space.  Thus the first-kick
kernel identity is already a pointwise statement about the actual randomized
experiment; measurability, shell geometry, and its probability bound remain
separate quantitative obligations.

An explicit initialization good event, its probability lower bound, and
samplewise scheduled-trajectory conditions now build the exact
initialized-run first-hitting certificate directly.  The resulting theorem
gives the paper-horizon hitting probability for the actual initialized loss
trace with no hidden analytic field; establishing that event and its
trajectory closure remains the final substantive obligation.  Adding the
displayed per-sample paper-horizon comparison now similarly constructs the
fixed-horizon certificate and its initialized bounded-hitting conclusion.

The inner kernel itself now has its exact finite Gram identity and uniform
sine bounds.  What remains is the random geometric lower bound and the
conditional operator analysis, not elementary kernel positivity.

Under the compact unit-frequency condition, its normalized finite kernel is
now one-Lipschitz in either source coordinate.  This is a deterministic
upper-regularity input for spatial discretization, not a replacement for the
random kernel lower bound.

Its joint continuity and normalized-source integrability are also proved, so
the next shell/operator step is quantitative rather than a missing
measurability or compactness prerequisite.

The exact frequency-scaled inner-feature chord inequality is now also
available, with its unit-frequency corollary.  On the already-formalized
uniform-frequency support event this is the deterministic chord input for
the entry-shell geometry; its quantitative lower bounds are still open.

The finite chord calculation now propagates through the learned hidden curve
and fixed outer phase.  Together with the actual compact-frequency support,
this removes the elementary upper-chord component of the entry-shell proof;
the nondegeneracy/lower-chord event is still the difficult missing part.

The same elementary chord calculation now reaches each outer sine feature.
It is a finite upper bound only; the randomized lower-chord condition needed
for shell geometry remains a separate analytic obligation.

It also now reaches the complete MMNN output by a finite outer-amplitude
sum.  This supplies deterministic source regularity for later spatial
estimates, while making no lower-bound or random-shell claim.

Elementary deterministic synthesis bounds are also now available for the
hidden coordinates and network output directly from the sine envelope.  They
are the reusable boundedness input for later spatial and residual estimates,
not a substitute for the needed random shell control.

The hidden tangent-feature blocks now have analogous finite envelopes in
terms of the output amplitudes and outer weights.  These remove elementary
pointwise bounds from the later tangent/Hessian regularity argument, whose
uniform stopped-ball estimates remain open.

Those componentwise envelopes now combine into a direct diagonal bound for
the concrete finite tangent kernel.  The bound is still pointwise and
parameter-dependent, so it neither supplies a stopped-ball uniform bound nor
the operator lower bound required by the PL certificate.

At initialization, uniform coordinate envelopes for output amplitudes and
outer weights now simplify that diagonal bound to an explicit finite scalar.
This is an upper envelope only; the required tangent-operator spectral lower
bound remains open.

Finite positive semidefiniteness also gives an economical two-point control:
the absolute cross kernel is at most the average of its two diagonal values.
This avoids a separate coordinate expansion in later integrability and upper
operator estimates, but cannot provide their required positive lower bound.

The explicit coordinate diagonal envelope therefore now controls every
tangent-kernel cross value by the same scalar.  This completes elementary
upper-kernel bookkeeping at initialization; no spectral lower bound follows
from it.

Combining that synthesis bound with the target coefficient norm gives a
pointwise residual envelope for the actual trigonometric target.  This
removes a routine boundedness step from the initialized-residual and spatial
event work, while leaving their probability estimates open.

The entry population loss is now bounded directly from coordinatewise output
bias and output-amplitude envelopes.  Later tail-event complements can supply
those hypotheses without reproving the normalized integral estimate; this is
only initial energy bookkeeping, not the entry-shell lower bound.

Those two output-block tail complements are now packaged as a measurable
initialization good event, with its exact finite failure bound and decoded
entry-loss conclusion.  It realizes the elementary `E` upper-bound portion of
the entry package, while leaving its required feature-kernel lower bound open.

Adding the outer-weight matrix tail complement produces a basic entry event
with simultaneous decoded loss and tangent-diagonal upper bounds and an
explicit finite failure probability.  This is the completed elementary upper
half of entry bookkeeping; its missing lower-kernel event remains the central
analytic task.

The same basic event now bounds every decoded tangent-kernel cross value by
that explicit scalar.  This supplies an entry operator upper envelope, but
does not deliver the lower spectral estimate required for PL.

Intersecting this event with the almost-sure compact fixed-block support now
adds the exact decoded frequency/phase/bias domain without reducing its real
probability.  This is an economical interface for later uniform spatial
estimates: it carries the already-proved entry upper bounds and compact fixed
parameters, but not the missing shell lower bound.

On that same packaged event the exact decoded network and residual source
chord bounds now hold pointwise.  This reuses the existing finite chord
calculation instead of reproving it under a new event; it still leaves the
quantitative chord lower bound and conditional Gaussian field estimate open.

The full finite-coordinate entry event now adds a separate uniform bound for
the output bias, hidden biases, and hidden weights to the basic output/outer
weight bounds.  Its explicit failure probability is exactly the union of the
already-proved basic and remaining-coordinate tails; the compact fixed block
is charged no additional failure probability.  This is complete elementary
coordinate bookkeeping, not the source's conditional Gaussian split or shell
event.

On full entry, the decoded network and residual also have the explicit
pointwise envelopes `B + n A` and `B + n A + target.coefficientSum`.  These
will be the deterministic boundedness input for any first-kick integral
estimate, while the lower shell geometry remains entirely unproved.

The same full event now reduces the network source chord to the explicit
finite scalar `n^2 r A W H` and adds the target chord scalar for the residual.
Its tangent-kernel cross envelope is also inherited verbatim.  These are
upper regularity estimates only: they deliberately do not assert the lower
chord geometry or positive spectral lower bound needed by the first update.

The output-bias and every output-amplitude coordinate of the concrete
population gradient now inherit the residual scalar `B + n A +
target.coefficientSum` on full entry.  The proof reuses the unit-mass
normalized-integral envelope and `|outerFeature| <= 1`, leaving no duplicated
integrability work.  These are coordinatewise upper estimates, not a
gradient-norm bound or a first-kick shell estimate.

The hidden tangent coefficient and its hidden-bias/hidden-weight tangent
feature coordinates are likewise bounded by the finite row scalar `n A W` on
the same event.  This factors out the only nontrivial finite sum needed for
the hidden gradient and first-kick upper estimates; it makes no assertion
about the tangent operator's lower spectrum.

Multiplying the two shared scalar envelopes inside one normalized integral
now gives the hidden-bias and hidden-weight population-gradient coordinates.
This is deliberately kept coordinatewise: a later finite norm calculation
can count blocks once, while the missing lower shell remains a separate
probabilistic question.

That finite count is now explicit: the squared trainable gradient norm is
bounded by the four block cardinalities times the two coordinate-envelope
squares.  This gives the exact deterministic upper input for a time-one
movement budget, while remaining logically disjoint from the required PL
lower bound.

For the output block, exact simultaneous-step identities already turn those
gradient coordinates into first-kick displacements of at most `|eta|` times
the residual scalar.  This settles the routine finite update algebra without
assuming any sign or contraction property.

The hidden-coordinate first kick is now also bounded directly from its exact
normalized inner-kernel integral: `2 n |eta| (n A W) (B + n A +
coefficientSum)`.  The factor two is the existing elementary kernel bound;
this is a deterministic movement ceiling, not the positive lower displacement
or random shell separation used in the manuscript.

Inserting the parameter-level hidden-weight update envelope into the existing
unit-frequency hidden-curve estimate now gives the corresponding post-kick
source-chord bound for every hidden coordinate.  This completes the
deterministic upper-chord half of the first-kick geometry using no new
integral or probabilistic argument.  The essential missing half remains a
uniform lower anti-concentration estimate for the adaptive kick-score field
over points and compactified chord sections.

The exact adaptive score field is now isolated before any lower-bound
argument: `initialHiddenKickPointScore` and
`initialHiddenKickChordScore` retain both appearances of the initial output
amplitudes, while the latter is defined as a difference of point scores rather
than by an unjustified differentiation under the integral.  The squared
Euclidean point and chord displacements of the actual simultaneous
`etaKick` update are exactly `r * expansion^2` times the corresponding sum of
squared scores.  Consequently, a future uniform score lower bound transfers
directly to first-kick shell geometry without freezing the residual.  This is
only the deterministic handoff: the source's compressed hidden-phase space,
conditional orthogonal Gaussian split, uniform fifth-singular-value margin,
two-dimensional net/small-ball estimate, and surrogate-to-exact comparison
are still all required for the lower shell.

The exact amplitude dependence is now exposed rather than treated as a
conditional Gaussian: for arbitrary environment, target, and test section,
the score is the finite sum of its explicit offset--response linear
coefficients and its explicit ordered-pair quadratic coefficients, provided
exactly those coefficient integrands are integrable.  There is no constant
term.  This identifies the necessary degree-two surrogate interface, but
neither makes the score Gaussian nor proves its conditional small-ball bound.
For continuous targets and continuous test sections, compact-source
integrability now discharges those coefficient hypotheses automatically; in
particular every point score uses the public continuity of its fixed
inner-kernel section.  The remaining obstruction is therefore the quadratic
anti-concentration analysis itself, not a missing integral interchange.
The existing high/small/null amplitude split cannot be substituted for that
analysis: it is independent only after fixing the complementary environment,
and, more importantly, conditioning on its high component leaves genuine
quadratic terms in the small/null complement of the exact score.  Thus it
does not produce a conditionally Gaussian score or a valid small-ball bound.
The next sound route is the manuscript's separate compressed hidden-phase
construction: establish a measurable linear Gaussian surrogate from unused
outer-row directions, prove its uniform rank-five covariance margin over the
point/chord chart, and only then compare that surrogate to the exact score.

The first fixed-geometry precursor to that route is now compiled.  For a
prescribed deterministic submodule `V` of one outer row's Euclidean space and
prescribed row coefficients `d`, the sum of the actual outer rows after
orthogonal projection to `Vᗮ` is defined explicitly.  Pairing it with a fixed
test vector is proved equal to its literal finite weighted sum of independent
outer-weight coordinates, and that scalar has `HasGaussianLaw`.  Its variance
is exactly `outerWeightVariance r * (sum_k d_k^2) * ||P_{Vᗮ} u||^2`; pairs of
such scalar functionals are jointly Gaussian as well.  This is the finite
normal/covariance interface for a later projected-row calculation, but it has
no rank-five lower bound and, crucially, neither the random phase span nor the
measurable conditional law after exposing its parallel components.  It
therefore does not yet yield the adaptive surrogate or any score small-ball
estimate.
For one fixed initial row, the companion tangential and normal projections
are now proved jointly Gaussian with zero cross-covariance against every pair
of Euclidean probes, hence independent by Mathlib's Gaussian independence
theorem.  This completes the deterministic orthogonal-split calculation, not
its random or conditional counterpart.

There is now also an economical kernel interface for the *whole* row.  If a
matrix `P` is selected measurably by the complete environment outside that
row, its action on the row has an explicit parametric conditional kernel, and
at each fixed environment that kernel is jointly Gaussian.  A later random
projector should therefore be represented by measurable matrix coordinates,
rather than by an unproved measurable map into `Submodule`s.  This does not
condition on `P(e) W_k` while retaining `(I-P(e)) W_k`: proving that
complementary projected images have the required conditional independence is
still an indispensable separate disintegration lemma.  The same kernel
construction now packages an arbitrary pair `(P(e) W_k, Q(e) W_k)` and its
fixed-environment joint Gaussian law, so a future disintegration lemma can
reuse a single pair interface instead of redoing measurability bookkeeping.

That interface has a conditional fiberwise closure under an explicit,
checkable representation hypothesis.  If measurable matrices `P` and `Q`
pointwise realize the tangential and normal star projections for a frozen
subspace `V(e)` (the selector `V` itself need not be measurable), then in
every pair-kernel fiber the two coordinates are independent.  The theorem is
only a fiber statement: it neither constructs the matrix coordinates from the
compressed hidden curve nor promotes the rowwise result to an all-row
conditional exposure theorem.  Those are the remaining probability-interface
tasks, before any rank-five or small-ball estimate.

Separately, the complete unprojected outer-weight matrix is now proved
independent of the tuple of every non-outer initialization coordinate and has
the corresponding constant conditional kernel.  For a fixed subspace, its
all-row tangential/normal pair is also jointly Gaussian by one continuous
linear image of that matrix.  This supplies the correct joint reservoir for
the later assembly, but deliberately does not infer all-row independence from
rowwise facts.
The distinct-row independence calculation is now compiled as well: different
Euclidean outer rows are independent, and a tangential image from one row is
independent of a normal image from another.  Together with the same-row split,
this supplies the finite cross-block ingredients for a future all-matrix
independence aggregation; that aggregation itself is not yet stated.

For the all-row adaptive formulation, a measurable common pair of `r` by `r`
matrices selected from the all-outer-free environment now has an explicit
conditional kernel for its actions on every outer row simultaneously, with a
proved conditional-distribution identity and fiber evaluation formula.  Its
frozen all-matrix kernel is now jointly Gaussian by one finite linear image.
For a fixed subspace, the `Fin 2 × Fin n` family of all tangential and normal
Euclidean row components is now `iIndepFun`, by a joint Gaussian image and
the same-row/cross-row covariance split.  This is the finite all-row
independence statement actually needed before grouping components.  A
function-space `IndepFun` packager for the two matrices is still not named,
because its direct `PiLp` transport is only a representation issue.  The
immediate substantive next step remains construction of the actual measurable
phase-projector coordinates, after which the existing all-row kernel can use
this componentwise split.

The first substantive part of that selector is now compiled. The complete
environment outside the outer-weight matrix has a measurable canonical lift
which sets precisely those outer coordinates to zero and preserves every other
coordinate. On that environment,
`outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M` is a measurable
`r` by `(M + 1)` matrix, and each entry at a raw sample is proved equal to the
corresponding `m`th source-rescaled hidden-coordinate derivative at zero. This
is the literal finite phase/Taylor column field from the manuscript, including
the hidden-bias contribution at order zero, rather than a surrogate Gram
matrix. Its associated phase space is now defined exactly as the range of the
Taylor matrix's Euclidean linear map. For every fixed subspace, the coordinate
matrices of its tangential and normal star projections are also defined
explicitly, act by `mulVec` exactly as the corresponding Euclidean
projections, and satisfy `Q = I - P`. Thus the remaining selector work is
finite and explicit: stratify the phase matrix by a deterministic nonzero
minor and prove the resulting coordinate projector measurable. These results
do not choose that minor, establish a rank-five margin, or prove a small-ball
estimate.

The generic measurable part of the nonzero-minor construction is now also
compiled. For any finite real column matrix `B`, the Gram formula
`B * (B.transpose * B)^(-1) * B.transpose` is measurable in `B`, and the set
where its Gram determinant is nonzero is measurable. The total inverse is
intentionally used only as a measurable formula: at a singular Gram matrix it
is zero and is not a pseudoinverse. The exact finite-algebra bridge is now
compiled too: under nonvanishing Gram determinant, the formula is symmetric,
idempotent, has precisely the Euclidean range of `B`, and equals the Mathlib
star projection onto that range. This uses the standard finite-dimensional
`IsSymmetricProjection` characterization instead of a new coordinate-inner-
product proof. The fixed-tuple selector algebra is now compiled as well.  Its
Gram determinant is equivalent to column independence, its maximality stratum
is measurable, a valid tuple spans the complete source-column space, and its
explicit Gram projector is exactly the original Euclidean star projection.
Mathlib's finite spanning-basis theorem also gives at least one such tuple for
every finite matrix, including rank zero.  The finite measurable assembly is
now compiled: valid tuples are bounded by the source-column count, enumerated
in a finite candidate type, and pasted by a finite measurable-cover induction
into a fixed universal matrix selector.  Applied to the literal hidden Taylor
matrix, that selector is measurable in the outer-weight environment and is
exactly the star projection onto the named hidden Taylor phase space.  This
completes the finite selector layer only; it neither supplies a rank-five
margin nor establishes the later small-ball or analytic tail estimates.

The selected phase now also reaches the existing all-row conditional Gaussian
interface.  Its complementary measurable coordinate field is literally
`I - P`; specializing the parametric outer-matrix kernel gives the actual
pair `(P(e) W, (I - P(e)) W)` as a conditional distribution given the complete
outer-free environment, and every such fiber is jointly Gaussian.  This is a
distributional interface.  Within each frozen fiber, independence also gives
the normal matrix its constant conditional law after exposing `P(e) W`.
The fiberwise product factorization now also assembles those laws into the
literal raw-sample conditional kernel given the pair of the outer-free
environment and random phase coordinate.  It supplies neither a rank-five
covariance margin nor a score small-ball estimate.

The representation hypothesis for fiberwise independence is now discharged
for this literal selector as well.  Pointwise in the frozen environment, the
selected matrices equal the established coordinate tangential and normal star
projection matrices.  Reusing the finite all-row independent-component family
and grouping its two finite index sets proves that the phase and normal matrix
coordinates are independent in every actual conditional-kernel fiber.  This
is an actual conditional distribution after phase exposure **inside each
frozen fiber**.  Mathlib's composition-product law now converts the exact
fiberwise factorization into the global `HasCondDistrib` statement conditioned
on `(environment, P(environment) W)`, without choosing a measurable subspace
map.  The disintegration interface is therefore closed; the rank-five margin
and every score small-ball estimate remain open.

The next finite bridge is now compiled as well.  For any number `q` of
coordinates, explicit row weights and test vectors define a continuous linear
map from the phase-exposed normal matrix to `Fin q -> ℝ`.  Its actual raw
sample response has the corresponding mapped conditional kernel given
`(environment, P(environment) W)`, that kernel is Markov, and each frozen
fiber is jointly Gaussian.  In particular, the manuscript's five-coordinate
surrogate has an exact probabilistic container by taking `q = 5`.  This is
only a distributional reduction: proving that its covariance has a uniform
positive fifth eigenvalue, choosing the coefficients from the point/chord
charts, and deriving a small-ball bound all remain open.

The frozen response is now also packaged as its literal finite covariance
matrix: each entry is `outerWeightVariance` times the inner product of the
two row-coefficient vectors and the inner product of their normal-projected
test vectors.  This makes the covariance object consumed by the surrogate
rank calculation explicit, without asserting a lower eigenvalue.  In the
same frozen fiber, an arbitrary finite-dimensional linear postcomposition of
the five-coordinate response now has a norm small-ball bound from a supplied
`H H*` covariance representation and a supplied diagonal five-minor.  This
strictly generalizes the existing coordinate-box handoff, but the required
covariance representation, uniform minor, chart construction, and fiberwise
probability bound remain hypotheses.

The carrier is now tied exactly to the manuscript's frozen normal surrogate:
each coordinate of the finite normal-response action, evaluated on the
normal member of the selected projection pair, is the corresponding
fixed-subspace normal scalar surrogate.  This is a literal finite-sum
identity, so it removes no probability or covariance hypothesis.  In
particular it is deliberately not an identification with the actual score or
first kick: the latter's cosine phase still depends on the full outer matrix.
Formal frozen phases, frozen residual coefficients, and the deterministic
surrogate-to-exact comparison are the next necessary bridge.

The frozen phase itself is now formalized at the exact algebraic level.  The
outer-free hidden-Taylor matrix evaluates to the source-rescaled Taylor
polynomial, and at a raw sample this is the existing hidden Taylor candidate.
Its vector lies in the selected hidden-Taylor subspace, so pairing it with an
outer row is unchanged after tangential projection.  Thus the frozen phase
formed with the exposed tangential matrix is exactly the phase formed with the
unprojected outer matrix on the Taylor candidate.  Separately, every finite
outer-matrix response now splits exactly into its tangential response and the
normal response already represented by the Gaussian carrier.  These are
deterministic identities only: sine/cosine frozen features, the
amplitude-dependent frozen residual and coefficient field, and the comparison
to the actual nonlinear score remain to be constructed.

The source-coordinate realization is now compiled.  It names the frozen sine
and cosine features, transports the existing factorial-event Taylor bounds to
them, and defines the frozen residual and the manuscript's coefficient
`d_k = a_k integral(residual * section * cosine_k)`.  Its scalar normal
response is exactly the existing singleton finite normal-response action.
The finite Taylor-candidate output and response fields also now give an exact
conditional comparison with the actual first-kick score: assuming explicit
residual and section bounds and integrability, its error is bounded by
`V [DeltaF (L W + DeltaH) + (R + L) DeltaH]`, where `L` is the amplitude
`ell^1` norm and `DeltaF = L epsilon`, `DeltaH = L W epsilon` use the
compiled factorial Taylor error `epsilon`.  This is still deterministic and
conditional.  The scalar frozen candidate score's normal component is now
identified exactly with that coefficient response/action after exchanging its
finite row sum and the normalized-source integral.  Continuous targets and
test sections discharge the needed row-integrability hypotheses (and make the
frozen sine, cosine, residual, and coefficient integrands continuous).  This
is now connected to the existing raw Taylor-candidate score: against a
coordinate covector, the latter is exactly the full frozen scalar score.  The
full score splits exactly under the hidden-Taylor projection into a tangential
term and a normal term.  Crucially, phase invariance rewrites the normal
coefficient field at the tangential matrix before the normal matrix appears,
so the latter is literally the existing singleton normal-response action with
phase-exposed coefficients.  This is the manuscript's algebraic
`tilde Z_v = tilde Z_v^parallel + tilde Z_v^perp` bridge for one scalar
section, not yet a conditional probability statement: a parameter-dependent
conditional-map lemma and measurability of those coefficient integrals are the
required next ingredients for applying the frozen normal fiber law.  Uniform
point/chord charts, the covariance minor, and the small-ball bound remain
after that.

That conditional-map gap is now closed.  A reusable `HasCondDistrib`
parameter-dependent mapping lemma takes a measurable function of both the
conditioning variable and its conditionally distributed input.  Separately,
the finite hidden-Taylor phase, sine/cosine features, residual, coefficient
integrand, and coefficient vector are jointly measurable in the outer-free
environment and exposed tangential matrix.  Combining them gives an exact
conditional law for the frozen normal-score summand after exposure of
`(environment, tangential matrix)`: its kernel is the existing normal kernel,
followed by the deterministic coefficient-dependent action.  The raw
Taylor-candidate score's exact split identifies this variable as its normal
summand.  What remains is to identify each fiber of this dependent kernel
with the existing static normal-response Gaussian kernel, quantify its
five-dimensional covariance margin uniformly over the point/chord chart, and
derive the uniform small-ball bound; none of those probability or lower-bound
claims is made by this bridge.

The finite-dimensional singular-value handoff is now also explicit.  A
strictly positive zero-indexed fifth singular value of any finite real
linear map gives a range of dimension at least five, and Mathlib supplies the
corresponding positive squared eigenvalue of its domain Gram operator
`T^* T`.  This is deliberately only an algebraic consequence of a supplied
margin: it neither constructs the five response coordinates nor transfers
the conclusion to the manuscript's codomain covariance `H H^*`.

The first codomain-Gram bridge is now compiled without building a duplicate
SVD theory.  An `H^* H` eigenvector maps under `H` to an `H H^*` eigenvector
with the same eigenvalue; a positive eigenvalue keeps that image nonzero; and
the inner products of images are exactly the eigenvalue times the original
inner products.  These are the three algebraic facts needed to map an
orthogonal domain eigenfamily to codomain directions.  Selecting the first
five eigenvectors and proving their common margin is still separate.

That finite selection is now compiled under a supplied fifth-singular-value
lower bound.  The first five `H^* H` eigenbasis vectors map to five nonzero,
pairwise-orthogonal `H H^*` eigenvectors; their eigenvalues are the first five
squared singular values and are all at least the supplied squared margin.
This is the exact finite codomain direction package needed by a Gaussian
covariance argument, but it still does not prove the manuscript's uniform
singular margin for its source-specific operator.

The same family is now normalized to an orthonormal `Fin 5` codomain family
without changing its `H H^*` eigen equations or squared lower margin.  This
matches the coordinate form consumed by the finite Gaussian small-ball
reduction.  Connecting these abstract directions to the manuscript's
conditional surrogate covariance remains the still-open analytic step.

The complete finite Hilbert-Gaussian reduction is now compiled as well.  If
a finite Hilbert-valued Gaussian variable has covariance bilinear form
`H H^*`, then the fifth singular margin produces an orthonormal five-family
whose simultaneous projection box has the explicit fifth-power small-ball
bound.  Thus the only missing premise for this route is now the
source-specific covariance identity together with its uniform singular
margin; no finite eigenvector or multivariate Gaussian argument remains.

The source-amplitude covariance premise is now discharged at its proper
generality.  Every continuous linear postcomposition `A` of
`sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e`, evaluated on
the standardized amplitude vector, is Gaussian and has covariance exactly
`(1 / 3) * A*T_e*(A*T_e)^*`.  In a finite-dimensional target, rescaling this
map by `sqrt (1 / 3)` gives the literal `H H^*` identity consumed by the
five-direction theorem, and a supplied fifth singular-value margin therefore
immediately gives its explicit small-ball estimate.  This uses the existing
source operator rather than introducing a duplicate `K_s` object.  It still
does **not** define the phase-conditioned postcomposition `A_alpha`, make its
target finite-dimensional, or prove a uniform fifth singular-value margin.

The separate finite-net wrapper is also compiled: a finite family with a
common Hilbert-Gaussian fifth-margin is charged precisely the finite sum of
the individual fifth-power bounds.  Thus the remaining analytic tail is the
construction of the compact point/chord chart, its finite approximation and
stability transfer, and the uniform margin for its source-specific operators;
there is no remaining finite-dimensional Gaussian or union-bound gap.
Its source-amplitude specialization now takes a literal finite family of
postcompositions of the existing `T_e` and invokes that wrapper directly.
Consequently a future net needs no additional probabilistic bookkeeping at
all: only its finite family of `A_alpha` maps and their common margin.
The continuum-to-net transfer is compiled separately as well: any pointwise
`delta` approximation of an arbitrary Hilbert field by such a finite net
changes the radius only from `u` to `u + delta`.  Its source-amplitude
specialization has the same explicit hypothesis for a family of
postcompositions.  This is deliberately agnostic about the chart metric;
the manuscript's compact point/chord geometry must still prove the required
finite cover and approximation estimate.

The point/chord indexing layer now has literal source-amplitude maps: each
finite inner-kernel point section and each two-endpoint chord difference is
an `L²` section, and pairing every hidden-response coordinate against it is a
continuous finite-dimensional postcomposition of the existing source field.
Those fields are explicitly Gaussian.  This is intentionally only a linear
surrogate interface: it is not identified with the exact quadratic first-kick
score, and it has no fifth-margin assertion.
The rowwise pairings are additionally assembled in a Euclidean target, with
their exact composed source-Gram covariance and a direct fifth-margin to
five-direction small-ball handoff.  Thus a source proof for a concrete point
or chord needs no new probability layer once it supplies the required
deterministic margin; its remaining task is to relate this linear field to
the manuscript's phase-conditioned surrogate.

The physical first-kick connection is now exact at the only valid linear
level.  Pairing the source response against the residual-weighted point
section is precisely the linear amplitude polynomial of the corresponding
point score; the residual-weighted chord is the difference of these source
pairings.  Consequently each exact point or chord score is now compiled as
that literal source-linear response plus its displayed quadratic amplitude
remainder (or the difference of the two quadratic remainders).  This does
not make the exact score Gaussian: the remaining nonlinear comparison must
control that quadratic remainder rather than silently dropping it.

The quadratic comparison now has a literal deterministic first bound.  With
`Q_x` the displayed double amplitude sum in the exact point score,
`|Q_x|` is at most
`2 * (sum_k |a_k|) * sum_l |a_l| * |outerWeight_l,i|`; the corresponding
two-point difference is at most the same expression with constant `4`.
The compiled rewrite uses this `Q_x` definition directly in the exact
source-linear score decomposition, so there is no unrecorded algebraic
identification.  This is only an upper remainder estimate: a usable
surrogate-to-exact lower bound still needs a high-probability amplitude and
row-weight budget that is small relative to the source linear margin.

The literal finite inner-kernel compactification is now separate from the
older raw two-point difference interface.  Its diagonal is the explicit
first-source derivative, its off-diagonal value is the quotient, and the
fundamental theorem of calculus proves the exact interval-average formula
`q_(x,y)(z) = integral_(0..1) partial_1 K(y + t*(x-y), z) dt`, including
the diagonal.  The derivative is jointly continuous in its point and source
variables, while every fixed compactified section is continuous in the
integration variable.  The same average formula now proves joint continuity
of the full `(x,y,z)` chart, with no diagonal case split.  The remaining
analytic issue is a finite cover with a usable cardinality and a uniform
source-margin certificate, not removable-singularity regularity.

The first two of those follow-on interfaces are now concrete.  Under the
unit inner-frequency event, both the derivative and every compactified kernel
section have uniform absolute bound one.  A continuous target therefore gives
a residual-weighted compactified section in normalized `L²`; its pairing with
the physical hidden response, and its standardized source-amplitude
postcomposition, are exactly the linear coefficient score for the literal
compactified section.  This is a new linear source field, not a claim about
the old raw two-point score or the full quadratic first-kick score.  The
remaining tasks are joint chart regularity/mesh control and a uniform control
of the amplitude-quadratic component relative to this source-linear field.

That derivative-aware transport is now exact at the score level.  The
generalized score paired with the literal compactified kernel is the quotient
of the two physical point scores off the diagonal.  On the diagonal, Mathlib's
dominated differentiation theorem applies with the derivative envelope above,
so it equals the actual derivative of the physical point-score field.  Hence
one definitionally compactified point-score divided difference agrees with the
literal kernel score on the entire chart.  The accompanying nested
fundamental-theorem formula retains the source integral outside the segment
integral, so it makes no unproved Fubini interchange.  What remains nonlinear
is exactly the amplitude-quadratic score component and its uniform comparison
with the source-linear field.  That component is now named for the literal
compactified score and has the sharp deterministic bound
`|Q| <= (sum_k |a_k|) * sum_l |a_l| * |outerWeight_l,i|` under the unit
frequency event.  Thus the nonlinear bridge is reduced to a quantitative
amplitude/row-weight budget that is small relative to the source-linear
five-direction margin; no score algebra or hidden differentiation remains
implicit.

The full finite entry event now instantiates this nonlinear envelope without
any unstated random-coefficient step: every compactified-score coordinate has
`|Q_i| <= n^2 * A^2 * W`, and the full row energy is at most
`r * (n^2 * A^2 * W)^2`.  The proof obtains the unit-frequency condition from
the packaged support event and uses its literal amplitude and outer-weight
bounds.  This is an exact deterministic event implication; comparing that
envelope to the positive source margin remains the final nonlinear
anti-concentration budget.

One part of the missing mesh argument is now quantitative: on the diagonal
subchart, the compactified chord (equivalently the left derivative) is
one-Lipschitz in its source coordinate under the unit-frequency event.  The
proof reuses Mathlib's cosine Lipschitz estimate and normalized finite-sum
averaging.  It intentionally does not claim a modulus for simultaneous
changes of both chord endpoints or for the source-field postcomposition; a
finite cover of the full compact chart still requires those estimates.

That provisional diagonal statement is now upgraded to the complete
deterministic chart modulus.  Under the same unit-frequency event, the
compactified chord is one-Lipschitz in each chord endpoint and in its third
integration variable; hence
`|q(x,y,z) - q(x',y',z')| <= |x-x'| + |y-y'| + |z-z'|`.  The endpoint proofs
use the segment-average derivative formula, so they remain valid on the
diagonal.  A residual envelope `|R_0(z)| <= R` transfers this to the actual
normalized source section with bound
`R * (|x-x'| + |y-y'|)`.  Thus a future finite cover has the exact
deterministic source-section error it needs; its explicit cardinality and
the nodewise covariance-minor certificate are still open.

The cardinality part is now explicit as well.  For every positive integer
`N`, the affine grid on `[-1,1]` has `N + 1` nodes and its Cartesian endpoint
grid has exactly `(N + 1)^2` nodes; it covers every endpoint pair in the
`ℓ¹` metric within `4 / N`.  On the full entry event the amplitude-free
residual has the sharper envelope `B + T` whenever `|target| <= T`, so the
actual compactified source sections at covered endpoints differ by at most
`(B + T) * (4 / N)` in normalized `L²`.  Finally, if every hidden-response
component has `L²` norm at most `C`, its Euclidean source response changes by
at most `sqrt(r) * C` times that section distance.  These are deterministic
finite-net ingredients only: providing the response envelope in the relevant
conditional experiment and the nodewise five-minor certificates remains the
probabilistic entry-shell gap.

Those ingredients are now assembled at the literal finite-index type needed
by the existing five-minor finite-net interface.  On full entry, every
compactified endpoint is covered by a subtype of the endpoint grid, of exact
cardinality `(N + 1)^2`, with source-amplitude response error at most
`sqrt(r) * C * (B + T) * (4 / N)`, provided that every relevant hidden
response coordinate obeys the displayed pathwise `L²` envelope `C`.  This is
an exact `forall endpoint, forall amplitude environment, exists grid point`
cover, not an assertion that the envelope is true for unconditioned Gaussian
amplitudes.  Consequently the remaining first-kick obstruction is now
localized to that conditional response envelope together with the uniform
nodewise five-minor lower certificate and its probability accounting.

There is an essential limitation on that source-linear interface.  Its
section is `(outputBias - target) * compactifiedChord`; full entry supplies no
positive lower bound for it.  For example, if `target = 0` and the initialized
output bias is zero, every such source section and every associated
five-minor is zero.  Therefore no theorem of the form `fullEntryEvent ->
source-linear five-minor floor` can close the manuscript's entry shell.  The
amplitude-tail-restricted finite-net theorem is retained as a correct
conditional reduction, but the actual next provider must instead use the
manuscript's amplitude-dependent compressed surrogate and its independent
Gaussian complement.  Its required uniform covariance approximation and
fifth-margin transfer are separate, presently unformalized analytic work.

The score-to-energy splice is also exact on this event.  The literal
compactified score row is its source-linear Euclidean response plus the
quadratic-remainder row.  Since the entry event supplies a coordinate bound
`E = n^2 * A^2 * W`, its row-norm error is `sqrt(r) * E`, not `E`.  Therefore
a source row-norm margin `sqrt(r) * L` gives exact score root energy at least
`sqrt(r) * (L - E)` and score energy at least `r * (L - E)^2` when the margin
is nonnegative.  A uniform source margin and the full-chart finite cover are
still required before this deterministic splice can produce the entry shell.

The exact geometric handoff is now available on the same compactified chart.
The physical hidden-coordinate first-kick displacement is defined relative to
its initialized value, and its quotient off the diagonal or derivative on the
diagonal is exactly `-sqrt(r) * expansion` times the compactified score.  The
diagonal statement is obtained by transporting the dominated point-score
derivative through the exact simultaneous-update identity, rather than by
assuming a derivative of the gradient step.  Thus any future compactified
score-energy lower bound has a literal physical divided-difference target.

Two deterministic pieces of the eventual finite-covariance comparison are
also compiled.  A three-factor operator product has the explicit telescoping
operator-norm perturbation estimate used for `Kc^(1/2) * M_v * Ks^(1/2)`.
And a positive, explicitly continuous scalar fifth singular value has a
uniform positive lower bound on a nonempty compact set.  The crucial bridge
from operator convergence to that scalar continuity/stability remains open:
Mathlib supplies neither a singular-value perturbation theorem nor the
needed infinite-dimensional `L²` statement.  A sound source closure must
therefore establish a fixed finite `5 x 5` coercivity/minor certificate (or
develop the missing approximation-number theory); this gap is now explicit.

There is now an economical finite alternative to that unavailable
singular-value API.  For a finite-dimensional source map `H` and five bounded
test covectors, the formalization identifies the `5 x 5` Gram matrix of their
adjoint images exactly with the corresponding entries of `H H^*`.  A checked
diagonalized (or whitened) equality for this finite matrix, together with a
positive diagonal floor, feeds the existing five-coordinate Gaussian
small-ball estimate directly.  It avoids all singular-value continuity and
does not add a probabilistic union over coordinate choices.  What remains is
the hard source-specific certificate: construct the chart-selected covectors,
prove the displayed Gram equality and diagonal floor uniformly, and relate
them to the actual residual-weighted compactified source map.

The finite-minor route is now also connected to the actual source-amplitude
hidden-response field: for any normalized `L²` section `v`, the rescaled map
`sqrt(1/3) * sectionPostcompose(v) * sourceMap` has exactly the covariance
Gram required by the minor theorem.  Thus a diagonal finite-minor certificate
for the residual-weighted compactified section feeds a norm small-ball bound
for the literal Euclidean source response with no singular-value premise.
The still-open part is only the construction and uniform verification of that
certificate over the chart.

The probabilistic finite-mesh step no longer needs a singular-value theorem
either.  A finite family of source sections with nodewise diagonal-minor
certificates has the literal sum of its fifth-power bounds, and an arbitrary
section family inherits that estimate from a deterministic pointwise
`delta`-cover at radius `u + delta`.  Certificates are required only at mesh
nodes.  The remaining analytic obligation is now fully localized: exhibit a
finite compactified-chart cover with its deterministic source-response error
and certify the five minors at those finitely many nodes.

At the scalar level, the literal normal matrix response in every frozen
environment is now identified pointwise with the already formalized
fixed-subspace normal surrogate.  Pushing the actual phase-exposed conditional
fiber through that equality now gives its exact, phase-independent variance:
`outerWeightVariance * sum d_k^2 * ||P_normal u||^2`.  This exact rewriting
still gives no positive lower bound: establishing one uniformly for five
chart-selected responses is the unresolved covariance theorem.

The corresponding fixed-subspace cross-covariance is now exact for arbitrary
two row-weight and test-vector pairs: it is `outerWeightVariance` times the
row-weight inner product times the inner product of their normal projections.
Thus orthogonal row weights or orthogonal projected test vectors genuinely
give zero covariance, rather than an assumed decorrelation.  Transporting
this formula through the actual phase-exposed conditional fiber is now also
compiled, with no dependence on the exposed phase.  Hence the literal normal
response kernel has zero off-diagonal covariance whenever either displayed
deterministic orthogonality holds.  The uniform positive margin is still the
source-specific analytic step.

The formula is now assembled for every pair of coordinates of every finite
normal-response kernel.  In particular, a proposed five-coordinate response
has its complete conditional covariance matrix as an explicit finite product
of row-weight Gram entries and normal-projected test-vector Gram entries.
Joint Gaussianity was already proved for this same kernel, so the remaining
small-ball provider is only the choice of five deterministic coefficient
pairs whose displayed diagonal factors have a uniform positive lower bound.

The literal `q = 5` conditional box bound now consumes exactly those finite
factors: each off-diagonal covariance vanishes if either Gram factor is zero,
and lower bounds for the five displayed diagonal products give the explicit
fifth-power probability estimate.  No conditional covariance hypothesis is
left unnamed.  Constructing coefficient pairs from the manuscript's
point/chord charts with a uniform positive diagonal margin remains open.

The economical small-ball continuation is now fixed: do not develop a
multivariate Gaussian density.  It suffices for the covariance provider to
produce five orthogonal response coordinates with independent Gaussian laws
and variances at least `s^2`; the scalar Gaussian interval-density bound and
finite product independence then give the required five-coordinate box bound
of order `(u / s)^5`.  The scalar closed-ball bound is now compiled with the
explicit constant `(sqrt(2*pi) * s)^(-1) * (2*u)`, both for `gaussianReal`
and for a scalar `HasGaussianLaw`; the `Fin 5` product theorem is also
compiled from `iIndepFun`.  Mathlib's jointly-Gaussian zero-covariance theorem
now closes the remaining generic connector, so diagonal covariance data alone
feeds that box bound.  What remains is source-specific: no ready theorem
converts the manuscript's `H^* H` singular-value margin into those five
codomain covariance coordinates.

The phase-exposed normal-response kernel now consumes this generic result
directly at `q = 5`: supplied zero off-diagonal response covariances and a
common coordinate variance floor imply its literal conditional box
small-ball estimate.  Its joint Gaussian-law premise is already discharged
by the raw-sample conditional kernel.  Thus the only unproved hypotheses in
this probabilistic step are exactly the five response covariance identities
and their uniform positive lower bound.

The remaining conditional-law identification for the **frozen hidden-Taylor
candidate** is now also exact.  A generic deterministic-extension fiber lemma
reduces `((kappa ⊗ deterministic F).snd) ep` to the pushforward of `kappa ep`
by `y ↦ F (ep, y)`.  For continuous target and test sections, the scalar
phase-dependent frozen normal action is therefore exactly the singleton
normal-response fiber followed by its sole-coordinate evaluation.  Its
fiber is Gaussian and has the displayed projected-row variance.  More
generally, a finite family of test sections has a measurable conditional law;
at every exposed fiber it is exactly the existing `q`-coordinate
normal-response kernel, hence jointly Gaussian with the compiled coordinate
covariance formula.  In particular this activates the existing `q = 5`
small-ball interface for a dynamic frozen coefficient array.  It does **not**
prove any covariance floor, fifth minor, chart uniformity, or comparison with
the exact nonlinear score.

The resulting dynamic `q = 5` wrapper now states the literal conditional box
bound under exactly the frozen row-Gram/projection-Gram orthogonality and
diagonal-floor hypotheses consumed by the static response theorem.  Thus no
conditional-kernel transport remains between such a finite certificate and
the frozen candidate's small-ball bound; constructing those hypotheses
uniformly remains the analytic gap.

The generic finite Gaussian box estimate now also has a deterministic
translation wrapper: a jointly Gaussian five-vector plus any fixed five-vector
has the same covariance and coordinate variances, and the density argument is
uniform in its mean.  This is the economical bridge needed to add the exposed
tangential component to the frozen normal family; it still cannot manufacture
the five covariance certificates.

That translation has now been applied to the **full frozen candidate** itself.
The exposed tangential family is measurable, its coordinate is exactly the
frozen tangential score, and it is added to the conditioned normal family.
At an initialization sample the resulting finite family is exactly the
frozen hidden-Taylor candidate score family, with a stated conditional law.
Each exposed fiber is the static normal-response kernel translated by that
tangential vector, hence is jointly Gaussian with the same explicit
coordinate covariance and variance.  The dynamic `q = 5` box bound now
consumes precisely the same frozen Gram-factor certificates as its normal
summand.  This remains a result about the frozen candidate: no
surrogate-to-exact nonlinear-score comparison, uniform fifth minor, or
unconditional chart estimate has been asserted.

The finite surrogate-to-exact comparison is now also available at the
correct deterministic boundary.  For five continuous score sections and
selected output coordinates, the literal exact initialized hidden-kick score
family differs coordinatewise from the full frozen hidden-Taylor candidate by
the already proved factorial-good-event Taylor budget.  Consequently, on any
specified good event on which that budget is at most `delta`, the radius-`t`
exact five-score box is contained in the frozen-candidate radius-`t + delta`
box; measure monotonicity gives the corresponding upper bound for the
intersection with that good event.  This is deliberately an
anti-concentration transfer only.  It does not make the exact nonlinear score
conditionally Gaussian, bound the comparison budget uniformly, provide the
good event's probability, construct the five covariance factors, or give the
uniform fifth-minor/chart certificate still required for an entry-shell
probability estimate.

That finite transfer now has its economical probability splice.  Continuous
targets and continuous finite score sections automatically discharge the two
compact-interval integrability premises.  Full entry replaces the realized
output-amplitude `l1` norm in the Taylor budget by one explicit scalar
envelope.  The five-box transfer and a good-event/complement split therefore
give a literal initialized-score estimate: its radius-`t` box probability is
at most the complement probability of the factorial good event plus any
radius-`t + error` frozen-candidate box bound.  Separately, the existing
fiberwise frozen-candidate Gaussian estimate is now integrated through its
actual conditional distribution, so uniform frozen Gram-factor certificates
provide exactly that candidate term.  This still has two genuine quantitative
inputs: a useful probability bound for the factorial-good complement at the
chosen thresholds and the uniform five covariance-factor/fifth-minor
certificate.  The result does not assert either input, nor an unconditional
entry-shell lower bound.

The final deterministic shell handoff is now named at the exact score-energy
level: either a point or a compactified-chord lower section `q` implies that
the corresponding squared simultaneous hidden displacement is at least
`r * expansion^2 * q`.  These predicates make the later uniform
anti-concentration target explicit, but neither supplies it nor asserts a
probability law for the quadratic score.

The complementary reverse-triangle splice is now compiled as well.  If the
initialized hidden chord has squared energy at most `initialBound`, the exact
chord-score lower section gives a post-kick chord norm at least
`sqrt(r * expansion^2 * q) - sqrt(initialBound)`.  Squaring is available only
under the explicit nonnegative-margin (kick-dominance) hypothesis.  This is
the deterministic triangle-inequality step used by the shell argument; it
does not establish the score lower bound, the margin, or any event
probability.

The full-entry specialization now supplies both old-energy hypotheses without
new analysis: the initialized hidden-point and hidden-chord squared energies
are bounded respectively by `r * ((n + 1) * H)^2` and
`r * (n * H * |x-y|)^2`.  Thus the point and chord reverse-triangle bounds
produce the literal post-kick lower energies once their corresponding score
section and kick-dominance margin are provided.  These are deterministic
shell interfaces only; the adaptive uniform score lower bound and its
quantitative margin remain the open entry provider.

The old--new point separation used for renewal is now the same explicit
interface: a point kick at `x`, against the old hidden vector at an arbitrary
`y`, has squared energy at least the square of
`sqrt(r * expansion^2 * q) - 2 * sqrt(r * ((n + 1) * H)^2)` whenever that
margin is nonnegative.  The two old-vector penalties are not hidden in a
notation change.  Establishing its uniform positive margin still requires
the unproved adaptive point-score anti-concentration estimate.

The exact score sections now have the compact regularity needed before a
finite-net argument: at every fixed environment and output-amplitude block,
continuous targets give continuous point-score energy in the section and
jointly continuous chord-score energy in its endpoints.  The proof uses only
compact-source parametric integration.  It supplies no anti-concentration or
lower energy, but removes regularity as an obstruction to a future surrogate
net comparison.

The generic conditional-probability transport is now available at the right
boundary: an almost-everywhere fiber small-ball bound for a Markov kernel, or
for a `HasCondDistrib` pair, integrates to the joint bad-event bound.  It
cannot be applied directly to `initialHiddenKickScore`, whose residual and
response factors make it quadratic in the output amplitudes rather than
conditionally Gaussian.  The future fiber theorem must instead concern the
manuscript's compressed Gaussian surrogate, followed by weighted covariance,
independent complement-norm, uniform-net, and surrogate-to-exact arguments.

At the parameter-coordinate level, the hidden bias and hidden weights have
the sharper exact-step movement ceiling `|eta| (n A W) (B + n A +
coefficientSum)`.  This is separate from the hidden-curve bound and is the
right interface for keeping a full trainable block inside a later stopped
ball.

The exact trainable-distance identity now packages all four blocks into one
time-one squared-distance bound: `eta^2` times the finite gradient-norm
envelope.  It is a concrete movement budget for the actual first update, but
cannot by itself prove the multi-step stopped-ball radius required later.

Combining the output-coordinate movements with their entry bounds now gives
post-kick output-bias and amplitude envelopes.  This is the economical
precondition for later time-one residual regularity: no network expansion or
new integration theorem is needed to carry the output block across the kick.

That observation has now been discharged directly: the post-kick network and
residual have finite pointwise envelopes obtained by substituting the output
coordinate bounds into the existing network and trigonometric-residual
envelopes.  The diagonal tangent kernel has an equally direct post-kick upper
bound from the amplitude envelope and the unchanged outer weights.  These
are stopped-ball regularity inputs only.  They do not imply a lower spectrum:
the next theorem-facing bridge must use the normalized population tangent
operator and a low-spectral-residual estimate at the learned entry iterate.

The same parameter ceilings, together with the unchanged unit inner-frequency
support, now give deterministic source-chord envelopes after the kick for both
the network and residual.  The network coefficient is
`n² r (A + |eta| S) W (H + |eta| n A W S)`, with
`S = B + n A + coefficientSum`; the residual adds the target Lipschitz
envelope.  This is still only an upper regularity bound, and therefore cannot
supply the adaptive lower shell or the covariance low-spectral estimate.

The exact entry algebra and normalization required by that bridge are now
isolated without adding any analytic assumption.  The residual after the
simultaneous kick has the source's four-term output-block split: the old
output field evaluated on the new features, followed by the bias and
amplitude corrections.  Separately, the residual is represented in the
actual Mathlib normalized `L²` space and its inner square is exactly twice
the population loss.  The finite tangent energy is now normalized as
`n⁻¹ J J*`, with its exact factor of `n` relative to the concrete gradient
norm.  The actual finite-rank normalized `L²` operator is now the positive,
self-adjoint sum of the four tangent-coordinate rank-one operators; its
quadratic form at the actual residual is exactly the normalized tangent
energy, and its lower energy bound implies the concrete PL inequality.
The remaining missing conclusion is therefore sharply mathematical, not
notational: prove the manuscript's shell/parametrix/conditional-Gaussian
low-spectral-residual estimate that supplies this operator-energy lower
bound.  No current coordinate event supplies that coercivity.

The four-term kick identity has now been lifted itself to that normalized
`L²` space.  It retains the old amplitude vector on the updated features and
expresses the last two terms as the exact bias and amplitude gradient
corrections.  Consequently the low-filter input is an equality of actual
Hilbert-space vectors, not merely a pointwise mnemonic; its required
low-spectral bound remains wholly unproved.

The finite reduction immediately before that estimate is now compiler-checked:
the tangent-coordinate Gram matrix is PSD, the normalized operator has range
inside the span of its finite coordinate features, and the trigonometric
target has an exact Parseval identity in the same normalized `L²` Hilbert
space.  This is the economical handoff to a finite covariance/spectral
argument.  It intentionally states no eigenvalue lower bound and no target
projection estimate; those are the analytic content still required from the
source's parametrix and shell mechanisms.

The coefficient-side form is now equally explicit: every tangent Gram
quadratic form is the `L²` norm square of its synthesized coordinate vector,
and every tangent-operator quadratic energy is `n⁻¹` times the sum of squares
of its finite analysis coordinates.  The source target space has been
realized literally as `span {1,g}` in that same Hilbert space.  Thus an
economic next theorem must add a quantitative comparison for these exact
finite data (from the target parametrix and dependent Gaussian split), rather
than reproduce the already-proved positivity algebra.

The target geometry is now fully finite at the deterministic level: the two
generators are a concrete `Fin 2` family, their range is exactly `{1,g}`, and
their span has `finrank ≤ 2` even when the target is constant.  Mathlib's
orthogonal projection then gives the exact normalized-`L²` target projector,
its range, and its fixed-point identities.  The next step remains genuinely
quantitative: a population covariance/profile parametrix and then its uniform
empirical ridge comparison; neither follows from this finite geometry.

The concrete target projector is now also recorded as contractive in
normalized `L²`, directly reusing Mathlib's orthogonal-projection theorem.
This supplies the upper factor needed when an explicit target-projection
residual is converted into a covariance lower form; it is an upper bound only
and does not supply the missing residual or target-space ridge.

For the nonconstant branch, the centered-coordinate synthesis now has an
explicit a.e. pointwise representative and a checked finite-dimensional
`L²`-to-`C⁰` squared envelope.  With centered energy `E > 0` and coefficient
envelope `C`, it is bounded by `(2 + 2 C²/E) ||f||²` pointwise a.e.  This is
only the fixed-target norm-equivalence ingredient used by a future cutoff
parametrix; it provides neither a derivative bound nor a covariance, shell,
or ridge estimate.

The direct-Taylor high-sector output Gram has now been restricted exactly to
those two target coordinates.  Its target quadratic form is a concrete
weighted `2 × 2` Gram matrix (the Gram of the adjoint high map on `1` and the
centered target), and any lower bound for that matrix transfers to the high
covariance on the target subspace.  This is the correct finite reduction:
a finite-rank high map cannot have the overstrong global `L²` lower bound.
The explicit weighted matrix lower bound remains the unresolved analytic
parametrix/provider.

That finite reduction is now sharpened without adding a spectral claim.  The
high target matrix is positive semidefinite, and Mathlib identifies both its
positive-definiteness and its nonzero determinant with linear independence of
the two adjoint high-feature target vectors.  More quantitatively, a supplied
certificate `0 ≤ d ≤ det G`, `tr G ≤ T`, and `0 < T` gives the checked lower
form
`d / (T * max 1 E) * (a0² + E*a1²) ≤ aᵀ G a`, where `E` is the centered
target energy.  The proof is the exact two-by-two determinant/trace identity,
not a new analytic estimate.  Hence the prospective provider has been
economically reduced to determinant and trace bounds for this literal Gram.
No positive determinant is asserted: in particular, a constant target has
zero centered coordinate and needs a rank-one treatment rather than an
invented two-coordinate gap.

The qualitative determinant branch is now explicit as well: because the high
target Gram is positive semidefinite, any supplied nonzero determinant is
strictly positive by Mathlib's positive-definiteness criterion.  This can
consume a future linear-independence proof through the existing determinant
equivalence, but remains nonquantitative and therefore cannot replace the
uniform determinant lower bound required for the theorem.

The trace premise is now discharged economically for the direct-Taylor high
Gram.  The initialized output covariance has norm at most one, and its existing
direct-Taylor approximation transfers this to
`||C_high|| <= (1 + (delta + tau))^2`; testing the two target coordinates gives
`tr G <= (1 + (delta + tau))^2 * (1 + E)`.  The determinant-to-coercivity and
high-covariance wrappers now consume this explicit bound directly, rather than
a separate trace certificate.  This does not provide `d <= det G`, a positive
determinant, or a lower spectrum: the fifth-minor/parametrix provider remains
the actual covariance gap.

At a raw initialization, that target-only matrix lower form now transfers
through the high-source covariance approximation to the actual output
covariance, with loss `2 (delta + tau) + (delta + tau)²` on every vector in
the target subspace.  This preserves the correct scope of the finite-rank
argument.  Extending it to the actual residual still requires the manuscript's
low-spectral-residual/shell mechanism; the residual is not automatically a
target-space vector.

The determinant/trace interface has now been composed through this transfer:
at nonzero width, a supplied high-Gram certificate yields the literal
initialized-covariance coefficient
`d / (T * max 1 E) - (2 (delta + tau) + (delta + tau)²)` on the target
subspace.  This closes only a repeated deterministic handoff.  Establishing
positive `d`, a controlled `T`, and a Taylor error small enough to retain a
positive coefficient is still the unresolved analytic certificate.

The required deterministic extension is now isolated generically: for a
positive self-adjoint operator of norm at most one, a lower form at a vector
`g` implies a lower form at any `f` after the explicit loss
`2 ||g|| ||f-g||`.  This is an auxiliary target-subspace coercivity
interface; it does not identify the manuscript's low-spectral filter or
assert that target-projection distance alone is sufficient.  No such
closeness is claimed by this algebraic lemma.

Composing this with the high-sector target Gram now yields the literal
initialized-covariance lower form at any residual: use its orthogonal target
projection, lose `2 (delta + tau) + (delta + tau)²` in the target coefficient,
and lose the cross term `2 ||P f|| ||f-P f||`.  The formula makes the remaining
target-projection route quantitative and testable, while deliberately not
asserting the unproved bound on `||f-P f||`.  The manuscript's actual entry
argument instead controls a covariance-resolvent low-spectral filter of the
entry residual, so this auxiliary route cannot replace the missing resolvent
domination, target parametrix, empirical ridge, and conditional Gaussian
split.

For any explicitly supplied unit residual class, the target-projection formula
now has a scalar lower-form corollary: if its high-Gram coefficient `alpha` is
nonnegative and `||f - P f|| <= epsilon < 1`, then the initialized output
covariance is at least `alpha * (1 - epsilon)^2 - 2 * epsilon`.  The proof uses
only target-projector contraction and the triangle inequality.  It does not
produce the residual class, positivity of `alpha`, a target parametrix, or the
source's distinct covariance-resolvent estimate.

The same target-residual lower form now eliminates the high-Gram trace premise:
the existing covariance-norm calculation supplies it from the direct-Taylor
error.  The remaining finite-dimensional covariance input is an explicit
nonnegative determinant lower bound for the two-coordinate high Gram, together
with the displayed scalar positivity and target-projection residual hypotheses.
This is a reduction of the certificate, not a determinant proof or a closure
of the manuscript's resolvent route.

There is now also a qualitative specialization with no separately chosen
determinant constant: a nonzero high-Gram determinant supplies the exact
strictly positive determinant through the PSD fact.  Its covariance lower form
still assumes the resulting scalar coefficient is nonnegative and retains the
explicit projection residual.  Thus it can consume a future independence
proof, but does not replace the uniform quantitative determinant certificate.

The target-projection route is now homogeneous, so it applies directly to a
non-unit residual: a relative error
`||f - P f|| <= epsilon ||f||`, with `0 <= epsilon < 1`, gives the covariance
coefficient `alpha (1 - epsilon)^2 - 2 epsilon` times `||f||^2`.  The
determinant/trace reduction consumes this form, and at the literal initialized
residual it now feeds the existing output-covariance-to-PL bridge with
coefficient `n * 2 * (alpha (1 - epsilon)^2 - 2 epsilon)`.  This is only
algebraic composition: it does not prove a relative residual estimate, a
quantitative determinant lower bound, or the manuscript's different
covariance-resolvent/stopped-shell closure.

The row-energy direct-Taylor initialization route has the corresponding
probability-to-PL handoff.  Its literal finite failure ledger, together with a
supplied global lower form for the high-sector covariance on that event, now
yields the initialized population-gradient PL inequality on every accepted
sample, with loss `2 (delta + tau) + (delta + tau)^2`.  This retains the
global high-sector lower form as an explicit analytic premise; it does not
establish a target parametrix, empirical lower ridge, or a post-entry/stopped
trajectory estimate.

The exact raw output-covariance ridge resolvent now has the complete elementary
real-Hilbert energy interface: its shift and inverse are self-adjoint, its
quadratic form is nonnegative, `mu <R f,f> <= ||f||^2`, and it contracts the
covariance-range energy.  In particular the half-ridge and range-energy
premises of the existing parametrix-resolvent lemma are no longer analytic
assumptions for this concrete raw covariance.  What remains is the genuinely
analytic target reconstruction, the empirical/population ridge comparison,
and the low-spectral residual/trajectory argument.

Consequently, any explicit reconstruction
`v = B_raw h + remainder` now immediately gives the raw resolvent quadratic
bound with no further operator assumptions.  This packages the exact point at
which a future target parametrix enters the low-spectral argument; it does not
construct that reconstruction or bound its remainder.

The corresponding full normalized tangent ridge is now concrete as well.
At every decoded initialization coordinate its positive shift has an exact
inverse, and the already proved output-block quadratic domination feeds the
real-Hilbert inverse-order lemma to give
`<R_tangent f, f> <= <R_output f, f>`.  Hence the same supplied output
reconstruction bounds the full-tangent resolvent energy directly.  This is
the noncommutative deterministic half of the manuscript's displayed
resolvent domination; it does not define the spectral cutoff, compare the
post-kick/reference covariances, or prove the adaptive Gaussian field bound.

The direct-Taylor bridge now reaches that same full tangent resolvent.  The
reusable finite-rank covariance ridge API supplies self-adjointness, scalar
ridge coercivity, and the exact resolvent identity.  With the already proved
raw-to-high covariance error at most `mu / 2`, real-Hilbert inverse order gives
`<R_output(mu) f,f> <= <R_high(mu/2) f,f>` and hence
`<R_tangent(mu) f,f> <= <R_high(mu/2) f,f>`.  This is conditional only on the
displayed, existing direct-Taylor error bound; it neither establishes the
high-sector target parametrix/remainder nor identifies this raw covariance
comparison with the post-kick reference-field comparison from the paper.

The high-sector endpoint is now explicit rather than an abstract operator
placeholder.  A generic finite-rank covariance-resolvent energy module proves
both inverse identities, self-adjointness, nonnegative and sharp ridge energy,
covariance-range contraction, and the half-ridge parametrix estimate.  Thus a
literal identity `v = B_high h + remainder` gives the full normalized tangent
resolvent bound with coefficient `mu` after the raw-to-high comparison.  This
does not supply that identity or its remainder estimate, so it does not prove
the target parametrix, spectral cutoff, conditional Gaussian field estimate,
or any PL inequality by itself.

The exact initialization run now has a distinct entry-PL handoff.  A raw
output-covariance lower form and a uniform outer-feature `L²` displacement
from raw initialization to the literal first gradient iterate imply the PL
inequality for that post-entry iterate.  This uses the recursive run, rather
than an abstract parameter pair, but keeps the first-kick displacement and
raw covariance lower form as visible hypotheses.  Uniform PL on the
subsequent stopped trajectory, as well as the requisite high-probability
event, remains unproved.

The first-kick displacement premise has now been discharged on the existing
full-entry event.  The exact hidden-coordinate kick bound is transferred
through the fixed outer row and the standard one-Lipschitz sine estimate, then
from its uniform pointwise form into normalized source `L²`.  Thus the literal
post-entry iterate satisfies the PL handoff under full entry and the raw
covariance lower form with the explicit loss `r W [2 n |etaKick| (n A W)
(B + n A + coefficientSum)]`.  This removes only a deterministic upper
movement obligation: establishing that raw covariance lower form, its
probability, and every later stopped-path estimate remain open.

The literal residual now also has an explicit first-kick normalized-`L²`
movement bound.  The exact output-block split separates the old-amplitude
moving-feature term from the bias and amplitude gradient corrections; their
respective bounds are `n A E`, `|etaKick| R`, and `n |etaKick| R`, where
`R = B + n A + coefficientSum` and
`E = r W [2 n |etaKick| (n A W) R]`.  This is the valid local replacement for
the impossible global covariance coercivity route: it can transport a lower
form at the raw residual to the post-kick residual, but no such analytic
lower form or high-probability guarantee is claimed here.

That local transport is now compiled.  A lower output-covariance energy bound
only at the raw residual first loses `2 E` under the outer-feature covariance
perturbation, then loses `2 ||residual_0|| D` under the actual residual move.
The post-kick covariance itself has an unconditional norm cap of one from its
bounded finite feature expansion, so this use of the nearby-vector estimate is
valid after the update.  The result deliberately does not assume, or pretend
to prove, a positive lower form on all of ambient `L²`; the next task is to
supply a raw-residual lower certificate and convert this local energy to the
full gradient norm.

The final deterministic conversion is now also explicit: width times any
output-covariance energy at the actual residual is bounded by the full
population-gradient squared norm.  Combining it with the local first-kick
transport gives a direct lower bound for the gradient at the literal post-kick
iterate from a raw-residual covariance certificate, with no all-`L²`
coercivity premise.  What remains is to provide that raw-residual certificate
from the high-Gram/target-projection analysis on an event of controlled
probability, and then to extend control beyond the first update.

That high-Gram handoff is now compiled at the raw residual.  On full entry,
the direct-Taylor error bound, positive regularization scale, Gram determinant
lower bound, nonnegative high-Gram margin, and the *raw residual's* relative
target-projection bound yield the explicit full gradient-energy lower bound
at the literal first simultaneous update.  These hypotheses remain visible:
the formalization has not produced their probability estimate, proved the
relative projection residual, or established a second-step/trajectory bound.

A generic relative-residual transport is also available for the next PL
conversion: if the first kick moves a residual by at most `rho` times its raw
norm, then the old quadratic energy bound transfers to the post-kick residual
with a loss of exactly `2 * rho` in its margin.  The theorem is
denominator-free and does not claim that this relative movement condition
holds; deriving it with a useful positive margin is the next analytic task.

The transport now has the literal full-entry population-loss form.  Any raw
first-kick energy certificate with the already compiled absolute residual
movement envelope gives a post-kick PL inequality after supplying only the
displayed relative comparison of that envelope to the raw residual norm.  In
particular, the determinant/target-projection certificate can be fed into this
theorem without redoing covariance algebra.  Positivity of the resulting
margin and proof of the relative comparison remain open analytic inputs.

The determinant/target-projection route has now been composed all the way to
that literal post-kick PL statement.  Its named margin `q` is definitionally
the exact high-Gram margin minus the output-feature perturbation loss, and the
only additional conditions are `q - 2 * rho >= 0` and the visible relative
residual-movement comparison.  Thus no global finite-rank coercivity or
unproved trajectory assertion is hidden in the handoff; obtaining those two
conditions with a useful probability bound is still the active analytic gap.

The relative-movement condition now has the correct first-hitting alternative:
if the explicit absolute first-kick residual envelope is at most
`rho / (1 + rho)` times the target residual scale, then either the literal
post-kick loss has already reached that target or the transported PL bound
holds.  This turns the relative condition into a deterministic scalar ledger
condition, rather than a new random analytic estimate.  The high-Gram margin,
the target-projection certificate, and the target-scale scalar comparison
still need quantitative verification on the required good event.

The determinant/high-Gram target-projection route has been composed through
this capture-or-PL alternative.  Thus its first-kick output is now exactly the
entry bifurcation needed for the main proof: immediate target capture, or a
quantified post-entry PL inequality.  The target-projection residual,
high-Gram determinant/margin, and the scalar small-step condition remain
explicit hypotheses; no probability claim or stopped-trajectory extension has
been inferred from this deterministic composition.

The scaled first-kick PL inequality can now be normalized into the exact
`nmu * loss <= gradientSq` trajectory format whenever the explicit scalar
identity `nmu * (1 + rho)^2 = 2 * n * (q - 2 * rho)` is supplied.  The same
conversion preserves the capture-or-PL disjunction.  This is pure scalar
bookkeeping, not a choice of `nmu`; proving that identity with a positive
usable `nmu` is part of the remaining exponent and high-Gram ledger.

The normalized first-kick alternative is now reindexed to time zero of the
actual recursively defined initialized post-entry run.  This is the precise
entry interface consumed by the first-hitting certificate: either its initial
post-entry loss is already below the target, or it has the standard trajectory
PL form.  It adds no tail estimate; uniform PL, Taylor descent, and stopping
control for later post-entry times remain the decisive unresolved inputs.

The determinant/high-Gram target-projection route now reaches that exact
initialized post-entry interface.  Under its explicit raw-residual,
determinant, scalar-margin, and target-scale conditions, time zero of the
actual post-entry run either already meets the loss target or satisfies
`nmu * loss <= gradientSq`.  This is the strongest compiled entry input to
the main certificate so far; it does not establish any of those analytic
conditions probabilistically and gives no PL control for later times.

The main reduction now separates that compiled time-zero alternative from the
actual tail obligation.  A `ScheduledTrajectoryTailConditions` certificate
contains all schedule, nonnegativity, stability, descent, and strictly-later
PL fields; adding the entry PL branch recovers the original trajectory
conditions, while the capture branch closes immediately.  This makes the
remaining global gap exact: establish the tail certificate on a high-
probability stopped event, rather than repeat the first-kick argument.

That tail reduction is now specialized to each sample of the exact initialized
MMNN run.  Given the compiled time-zero entry alternative and a later-time
tail certificate, Lean derives the precise paper-horizon `HitsBy` statement
for that sample.  Only the eventwise probability assembly remains around this
deterministic endpoint; the tail certificate itself is still unconstructed.

The final initialized probability bridge now accepts exactly those separated
inputs.  `InitializedMMNNEntryTailCertificate` records one good event, its
failure budget, the compiled time-zero capture-or-PL alternative, and the
strictly-later tail certificate; its theorem gives the literal paper-horizon
hitting event for the actual initialization law.  This is an end-to-end
conditional reduction, not the main theorem: construction and probability
control of that good event are still the outstanding analytic work.

One analytic entry premise is now discharged on full entry.  The existing
radius-two Cauchy estimate selects an explicit logarithmic direct-Taylor
degree and supplies the exact source-error bound `delta` required by the
high-Gram certificate.  This removes no determinant, target-projection, or
probability requirement, and its fixed-envelope degree has not been shown to
match the manuscript's economical width-dependent schedule.

The output-feature covariance used by that comparison is now isolated from
the full tangent operator: it is the width-normalized finite-rank covariance
of the direct outer-feature `L²` vectors, with exact PSD, self-adjoint, and
correlation-square identities.  The residual itself is exactly
`networkL2 - targetL2`.  Thus the next source-facing obligation is specific:
derive the shell-uniform empirical covariance comparison and target-ridge
estimate for this operator; neither statement follows from finite-rank
positivity alone.

The coefficient-side ridge algebra is now also compiled economically: adding
`mu • 1` to the width-normalized output-feature Gram matrix is positive
definite for `mu > 0`, hence its nonsingular inverse solves the finite normal
equations exactly.  This is preparation for the source's ridge argument, not
its missing target parametrix, empirical comparison, or target-space
resolvent estimate.

The scalar cutoff calculation behind resolvent domination is also now
available in an assumption-explicit finite-Hilbert form.  If `x` is a
`K`-eigenvector with eigenvalue at most `2 mu`, a supplied resolvent identity
`K (R x) + mu R x = x`, and nonnegative resolvent quadratic form give
`||x||² ≤ 3 mu <R x,x>`.  This is exactly the one-eigenvector algebra behind
the source cutoff factor three.  It does not construct the resolvent or sum
over the low spectral projector, and it does not establish the required
comparison from the full tangent operator to output covariance.

The finite-basis summation is now compiled as well.  For a supplied
orthonormal eigenbasis, positive `K`, shifted resolvent identity, and scalar
multiplier bound `chi_i² ≤ C mu / (kappa_i + mu)`, the diagonal cutoff obeys
`||chi(K) f||² ≤ C mu <R f,f>`.  The proof derives the diagonal resolvent
action from positivity rather than silently assuming commutation.  It still
does not construct the MMNN cutoff/resolvent, prove `K ≥ B`, provide the
operator-order comparison, or address any empirical/random input.

That aggregate lemma is now attached to one concrete source-side object: the
direct-Taylor Euclidean Gram plus `mu I` is invertible for `mu > 0`, its unit
inverse satisfies the exact shifted-resolvent identity, and Mathlib's
eigenvector basis gives the cutoff estimate with the literal direct-Taylor
eigenvalues.  The remaining scalar multiplier premise is visible.  The
existing named high/small threshold projectors are iSup-eigenspace projections;
the project has no equality yet between them and this eigenbasis selector, so
this does not identify an existing projector or prove a covariance statement.

The named high, small, and null direct-Taylor projectors now nevertheless
have exact finite-orthonormal-subspace cutoff formulas.  This is enough to
represent each literal projector by a finite sum over its selected spectral
subspace.  It is not yet the sorted-global-eigenbasis indicator required by
the diagonal resolvent theorem: Mathlib exposes the latter basis but has no
public theorem equating its predicate-selected span with the corresponding
iSup of eigenspaces.  That finite spectral-decomposition lemma remains open.

There is now also a separate target-parametrix-to-covariance-ridge transfer.
On a subspace, a defect `||f - C(Q f)|| ≤ epsilon ||f||` and the explicit
dual-energy bound `<C(Q f),f> ≤ A <C f,f>` imply
`((1-epsilon)/A) ||f||² ≤ <C f,f>`.  The target-space specialization keeps
both provider hypotheses visible.  It can consume a future population
parametrix only after that construction supplies the dual-energy comparison;
it is not the manuscript's output-covariance resolvent estimate and does not
close the low-filter, empirical-ridge, or conditional-Gaussian steps.

The manuscript's different resolvent calculation is now separately compiled.
Given only an explicit reconstruction `v = C h + r`, a positive self-adjoint
resolvent, and the two stated functional-calculus inequalities
`C R C ≤ C` and `(mu/2) R ≤ I` in quadratic form, it yields
`mu <R v,v> ≤ 2 mu ||h|| (||v|| + ||r||) + 4 ||r||²`.
This is precisely the algebra following the empirical-to-population order
comparison, with the population parametrix, uniform covariance concentration,
and Loewner comparison deliberately retained as hypotheses.  It neither
constructs the population operator nor proves the empirical ridge estimate.

The preceding empirical-order step is now also explicit: an operator-norm
error `||C_emp - C_pop|| ≤ epsilon ≤ mu/2` yields the exact shifted quadratic
order `C_pop + (mu/2) I ≤ C_emp + mu I`.  The remaining inversion-order step
is now proved directly over a real Hilbert space: positivity and
self-adjointness of the smaller shift, its quadratic-form order, and the two
right-inverse identities imply the reverse quadratic order of their
resolvents.  Thus the empirical parametrix estimate now consumes these
concrete shifted-order/inverse inputs rather than a separate
empirical-resolvent-order hypothesis.  The population parametrix and uniform
covariance concentration are still distinct, unproved analytic providers.

The exact output field is now also `bias • 1 + outerFeatureSynthesis amplitude`
in normalized `L²`, and the output covariance maps into the span of those
features.  Consequently the source's low-residual mechanism cannot be
replaced by a global covariance lower bound: finite rank leaves an ambient
orthogonal complement.  The economic next formal step is a certificate for
the target-space component of this concrete covariance, not further generic
range algebra.

The deterministic identities are now in their source-ready form: outer Gram
entries are normalized sine-feature integrals, the covariance action is the
finite correlation-weighted outer synthesis, and the residual is
`bias • 1 + synthesis - target`.  The next proof cannot avoid the
conditional phase/Gaussian calculation, because the entry curve depends on
the same initialization used by the output features.

The exact finite-product conditioning primitive is now available economically:
one chosen coordinate is independent of every measurable statistic of the
tuple of all remaining coordinates.  It is a prerequisite, not a shortcut.
Fubini now also gives the corresponding full-period sine covariance whenever
the offsets are measurable functions of an independent base factor.  These
two small interfaces will be reused rather than re-proving product-measure
algebra in the eventual conditional calculation.
The exact finite-product version is now proved for a chosen initialized outer
bias: offsets may be arbitrary measurable functions of *all* remaining
coordinates, and averaging that bias replaces the sine product by one half
the cosine of their difference.  This is the legitimate non-adaptive phase
step toward a population kernel.  It does not apply to an offset selected
using that phase through training, nor does it supply the shell-uniform or
quantitative profile bounds.
The actual initialized outer phase is now factored through this interface:
its offset excluding row `k`'s own bias is a measurable explicit finite sum,
so the same-row raw output-feature correlation is exactly the expectation of
one half the cosine of the two offset difference.  This removes the last
scalar phase-average shortcut from the population-kernel route.  Averaging
the remaining weights and proving the shell-localized Gaussian profile are
still separate analytic work.

For that next average, the initialized outer-weight row now has an exact
conditional Gaussian cosine formula.  With any measurable complementary-row
coefficient vector `a`, its conditional row-linear phase contributes
`exp(-(outerWeightVariance * sum_i a_i²)/2) * cos(b)` pointwise in the
environment.  This is the exact Gaussian characteristic calculation, not a
population lower bound.  It remains to specialize `a` to hidden-curve chord
differences, integrate the complementary environment, and obtain the
shell-uniform localized profile required by the manuscript.

That specialization is now exact as well.  The difference of two initial
outer phases cancels its row bias and is the row-linear functional whose
coefficients are the corresponding hidden-coordinate chord differences.
Its conditional law and cosine moment therefore have the literal damping
`exp(-(outerWeightVariance * sum_i (h_i(x)-h_i(y))²)/2)`.  Composing this
with Mathlib's standard conditional-law and composition-product integral
identities now gives the exact raw same-row population covariance: it is one
half the complementary-row-environment integral of that literal Gaussian
hidden-chord damping factor.  This identifies the initialization population
kernel, but gives neither a shell chord bound nor a lower profile, parametrix,
or empirical-ridge estimate.

The matching hidden-row identity is now also exact.  After conditioning on
the complete complement of one hidden-weight row, an initial hidden-coordinate
chord is a centered Gaussian with literal variance
`trainableVariance * sum_j (innerFeature_j(x) - innerFeature_j(y))^2`.
The hidden bias cancels before this conditioning.  This records the second
raw Gaussian layer needed to study the damping factor above, but it supplies
no lower bound on that inner-feature chord energy, no small-ball or shell
event, and no adaptive conditional assertion.

As a separate upper-tail consequence, every one-row initial hidden-coordinate
chord at fixed source points has a proved unconditional two-sided tail with
variance proxy `4/3` (for positive input width).  It comes from the exact
conditional row law and `|sin u - sin v| ≤ 2`.  This is useful for coarse
initial-curve envelopes, but it is neither a finite-union shell event nor the
lower chord/small-ball estimate that drives the first kick.
The same fixed-pair upper tail has now been unioned across the `r` hidden
rows, with literal prefactor `2*r`.  No source mesh or interpolation is
present yet, so this still does not control all source pairs or establish any
shell geometry.
For any prescribed finite source set, the ordered site-pair version is also
checked, with the explicit `2*r*sites.card^2` prefactor.  This is a literal
grid union only; passing from those sites to an interval needs a deterministic
interpolation event and remains open.
The same certificate is specialized to the existing `N + 1` unit-interval
mesh with its exact squared cardinality cost.  It is still only a nodewise
upper-tail statement, not a mesh-to-continuum result.

The relevant joint conditioning interface is now compiled as well: given the
uniform fixed block, the entire hidden-weight matrix retains its exact
finite-product law, and the vector of all fixed-pair hidden-coordinate chords
is its explicit measurable image.  This makes the later row-by-row Gaussian
calculation well scoped.  It does not yet prove a product kernel for that
vector, a joint covariance formula, a Gaussian-square collapse, or any shell
estimate.

The scalar Gaussian-square average needed for a later row-by-row collapse is
also proved exactly: for a centered `gaussianReal` of variance `v` and
nonnegative `c`, the integral of `exp(-c*x^2/2)` is
`(sqrt (1 + c*v))^{-1}`, including the zero-variance endpoint.  This is only
the one-dimensional analytic identity; it does not supply the joint
conditioning, independence, or chord lower bound needed for a population
profile.
Its deterministic one-hidden-row specialization is now compiled with the
literal row-linear variance `trainableVariance * sum_j a_j^2`.
That finite-row multiplication is now proved for deterministic coefficients:
the actual row sums are jointly independent, established from their joint
Gaussian linear image and vanishing cross-row covariance, and their quadratic
Laplace average is the literal product of the row factors.  This product has
now been transported through the exact kernel conditioned on the uniform
fixed block: the entire hidden-chord vector is the pushforward of the
unchanged hidden-matrix law, and its conditional quadratic average is the
same literal product with the fixed sine-chord coefficient vector.  The
remaining fixed-block averaging has now also been identified exactly with the
raw same-row outer-feature covariance: it is the fixed-block integral of that
product, divided by two.  This closes the inexpensive initial population
profile reduction, but neither a chord lower bound, a shell event, nor an
empirical or adaptive estimate follows from the identity.
For its local analytic side, the fixed-block sine-chord coefficient energy is
now bounded deterministically by `n * (x-y)^2` under the unit-frequency
support.  This is the reusable near-diagonal regularity input for that product;
the corresponding conditional finite-row product is therefore bounded below
by the same constant-energy product.  It does not supply the entry curve's
lower chord geometry or a covariance ridge.  Averaging this a.e. comparison
now yields the corresponding same-row *initial* population covariance lower
bound.  It is deliberately too coarse to serve as the manuscript's
localized entry-shell kernel or target-space ridge.
The output-amplitude block is additionally packaged as its exact finite
joint Gaussian vector, while the real Gaussian characteristic identities give
the sine/cosine moments required after a valid split.  We will use Mathlib's
Gaussian image/zero-covariance independence results only for deterministic
or already-exposed orthogonal projectors; formalizing a generic projector
theorem before the source compression exists would cost roughly 150--250
lines without yet advancing the adaptive theorem.
The entire amplitude vector is now independent of the full non-amplitude
tuple, and the decoder proves that the fixed parameters and the other three
trainable blocks factor through that tuple.  This completes the inexpensive
conditioning infrastructure.  The next economical source module must define
and compress the two initial amplitude fields; only then can its singular
projectors be treated as fixed while the residual Gaussian component is
integrated.
The initial hidden coordinates and outer features now have direct measurable
formulas on that finite environment tuple, and a zero-amplitude raw lift
recovers the same fixed/non-amplitude decoded data.  This avoids adding
measurable-space instances to parameter records.  It is the exact point at
which the source's environment-dependent finite coefficient map can be
introduced.

For the subsequent spectral step, Mathlib has finite-dimensional symmetric
eigenbases and orthogonal projections but no turnkey threshold-SVD projector
package.  The economical faithful route is therefore to prove the analytic
Legendre compression first, yielding a finite coefficient map, then take
threshold spans of its finite-domain adjoint-composition.  Applying spectral
machinery directly to the source's infinite Sobolev codomain would be both
more expensive and outside the available finite-dimensional API.

The raw-amplitude version of the two initial source fields is now exact:
`initialOutputAmplitudeLinearMap` is the initial sine synthesis and
`initialHiddenResponseLinearMap` is the coordinatewise cosine--outer-weight
response.  Their residual-offset factorization and the already proved finite
inner-kernel kick identity give the coordinatewise simultaneous update in the
form `-eta * integral ((offset + X A) * (Y A) * kernel)`.  This is the
economical endpoint for algebra: the field maps are linear in `A`, but the
kicked curve is quadratic in `A`, so no environment-measurability or
conditional-Gaussian conclusion may be inferred yet.  The manuscript's
standardized variable `xi` was deliberately deferred while Lean's initialized
vector stayed in physical `A_0` coordinates, avoiding unnecessary square-root
and nonzero-width bookkeeping before compression was available.

The output half of this pair now also has an environment-first normalized
`L²` realization, built by reusing `outerFeatureSynthesis` at the canonical
zero-amplitude lift.  Its a.e. pointwise representative is exactly the direct
initial sine field, and on a raw sample it is the existing decoded finite
outer-feature synthesis.  This reuses the already established `Lp` layer
instead of introducing a duplicate function-space quotient.  The response
field is still only coordinatewise pointwise, so this is not yet the source
map `L_0 : R^n -> H^10 ⊕ (H^10)^r` and gives no spectral statement.

The response half is now represented in the same way, coordinate by
coordinate: each feature `W_ki cos(Omega_k)` is continuous and has a
normalized `L²` representative, its amplitude synthesis is linear, and the
finite family over hidden coordinates is an explicit vector-valued linear
map.  On an initialized sample it is exactly the existing hidden-bias tangent
feature.  Keeping the finite family as `Fin r -> Lp` avoids a premature
Pi-L2/H10 equivalence; that conversion is needed only if the analytic
compression reaches a norm estimate requiring it.

The two maps are now paired as one environment-first continuous linear map
from amplitudes into `L² × (Fin r -> L²)`, with exact decoded-sample
specialization.  This is the appropriate algebraic `L²` precursor of the
source pair `L_0`.  A deliberate library boundary remains: the `Lp` product
does not carry the measurable/Borel instances required by Mathlib's
`HasGaussianLaw` API.  It would be both incorrect and uneconomical to add
ad-hoc instances merely to state Gaussianity here.  The faithful next use of
the existing Gaussian-image theorem is after analytic Legendre compression,
whose codomain is a finite Euclidean coefficient space with standard Borel
structure.

For the implemented trigonometric targets, the initial residual is now also
an exact affine normalized-`L²` field: the environment-only bias/target
offset plus the initial output synthesis equals `residualL2` at every raw
initialization sample.  This is the literal `d + X_0 A_0` part of the source
entry formula.  It contributes no smallness estimate and does not turn the
quadratic hidden-kick integrand `(d + X_0 A_0) Y_0 A_0` into a linear field.

At the exact first rate `etaKick = sqrt r * Lambda / n`, the normalized
kernel form of the first hidden update now cancels its width factor and has
coefficient `sqrt r * Lambda`, under the necessary `n != 0` hypothesis.  It
is rewritten through the two amplitude fields, matching the source's
conditional entry-map normalization.  This is algebra only: the integral is
still quadratic in the amplitudes and has no claimed `H^10` or shell bound.

The probability-compatible finite stage is now available abstractly: against
any deterministic finite normalized-`L²` output and response test families,
the paired initial field has a finite Euclidean linear coefficient map, hence
a jointly Gaussian image by Mathlib.  This is exactly the interface that
analytic Legendre compression will instantiate.  It intentionally supplies
no projection/reconstruction error, rank improvement, or claim for a family
selected by the same amplitudes.
Its ambient rank bookkeeping is now exact as well: with `m` tests for the
output field and `m` tests for each of the `r` response fields, Mathlib's
finite-dimensional submodule theorem gives rank at most `m (r + 1)`.  This is
the right cheap finite-rank interface for a later compressed operator.  It is
not a claim that the source's analytic map has this rank, nor a substitute for
the required compression error or positive singular-value estimate.
The first such test family is now implemented from Mathlib's `Polynomial.shiftedLegendre`: after mapping its integer coefficients to `ℝ`, evaluation at `(x + 1) / 2` gives continuous tests on the manuscript's source interval `[-1,1]`. Their normalized-`L²` representatives instantiate the finite Gaussian-analysis interface componentwise. This is economical reuse of the available polynomial library, but Mathlib's basic shifted-Legendre API is not being misrepresented as an `L²` orthogonality, projection-tail, or Sobolev approximation theorem; each of those estimates is still an explicit later obligation.

The actual finite `L²` projector is now available in the correct geometry.
The original product `L² × (Fin r → L²)` has a sup-product norm and no Borel
or inner-product instance suitable for this step, so the amplitude field is
re-realized in Mathlib's `PiLp 2` direct sum over `Option (Fin r)`. Its
componentwise shifted-Legendre span has at most `(r + 1)(M + 1)` generators;
the standard orthogonal projector defines a physical-amplitude finite
compression into that Borel finite Hilbert subspace, whose image is jointly
Gaussian by the existing continuous-linear image theorem. This is the
economical `L²` precursor of `S_0`, but not yet the source's standardized
`L_0`, its `H^10` compression error, a threshold SVD, or the conditional
Gaussian split. Those distinctions are essential because an SVD of the
previous unnormalised coefficient map would have the wrong right singular
subspaces.

The normalization needed for the exact source operator is now proved rather
than left implicit: for `n != 0`, `xi = sqrt n A_0` has literal finite product
law `N(0, I / 3)`, and the source Hilbert maps `L_0` and `S_0` are defined as
`(sqrt n)^(-1)` times the physical field and physical Legendre compression.
The reconstruction lemma shows that feeding `sqrt n A_0` to `L_0` returns the
physical field exactly.  This is the economical point to pay the scaling cost:
it preserves the correct Hilbert geometry for the later finite-domain spectral
step, but asserts neither an `H^10` error nor a singular threshold projector.

That spectral step also requires changing the amplitude *domain* geometry.
Lean's raw coordinate type `Fin n -> R` uses the product norm, not the
Euclidean norm of the manuscript's `R^n`, so it has no compatible inner-product
instance.  The source-normalized field and compression are now transported to
`EuclideanSpace R (Fin n)` through Mathlib's standard continuous linear
equivalence.  On this exact Euclidean map, Mathlib supplies an ordered,
nonnegative singular-value sequence; its positive support is proved to have
cardinality at most `(r + 1)(M + 1)` and its later values are zero.  This
reuses the library spectral ledger without pretending that it has supplied a
threshold singular subspace, singular vectors, or a conditional Gaussian
factorization.  Those remain the next spectral module; the analytic `H^10`
tail is an independent prerequisite for transferring this finite split to the
source theorem.

The exact Gram operator `S_0^* S_0` is now formalized on that Euclidean domain.
Its Mathlib-derived symmetry, identity
`inner (S_0^* S_0 xi) xi = ||S_0 xi||^2`, kernel equality, and finite-rank
bound provide the common source-independent algebra for a threshold split.
All threshold spaces are now built from this one operator, without a duplicate
matrix representation: the high and small spaces are suprema of the
appropriate eigenspaces and the null space is the zero eigenspace.  Gram
positivity and Mathlib's finite-dimensional self-adjoint spectral theorem
prove their subspace sum is top; their standard orthogonal projectors and the
active-rank bound are also compiled.  The null projector is already shown to
satisfy `S_0 P_0 = 0`.  The threshold spaces are now proved pairwise
orthogonal, and Mathlib's finite orthogonal-family projection-sum theorem
gives `P_h + P_s + P_0 = I`.  A finite orthogonal eigenspace-sum calculation
now proves the restricted small-piece norm `||S_0 P_s||_op <= tau` from the
Gram quadratic-form identity.  The finite deterministic spectral split is
therefore complete; it does not by itself transfer the split to the source's
`H^10` fields or establish conditional Gaussian independence.

The null-sector transfer is now isolated without adding an analytic
assumption.  In the current ambient `L²` realization, after coercing the
finite compression into the ambient field, the exact identity
`L_0 P_0 = (L_0-S_0)P_0` gives an operator-norm null bound from any supplied
ambient compression-error bound.  This is the economic interface at which a
future `H^10` Hilbert--Schmidt tail will enter; it is not a claim that the
source tail has been proved in `L²` or `H^10`.

The next entry-field use of this split is now formalized at the generic
operator-algebra level in `InitializationAdaptiveFeatureMapThreeWaySplit`.
For feature maps `X_actual`, `X_s`, and `X_ref`, and
`xi = xi_h + xi_s + xi_0`, it proves the exact identity
`(X_actual-X_ref) xi = (X_s-X_ref)(xi_h+xi_s) +
(X_s-X_ref)xi_0 + (X_actual-X_s)xi`.  This is the economical route that
avoids multiplying a Hilbert--Schmidt map error by the full `sqrt n` amplitude
norm.  The module now also defines the literal high-plus-small post-kick
candidate, proves that freezing the full standardized amplitude reconstructs
the original initialization sample, and specializes the identity to the
existing high/small/null source threshold projectors.  Thus its maps are the
literal `X_actual`, `X_s`, and `X_ref` of the manuscript, not only abstract
operator variables.  It creates no quantitative tail: the small-sector
transport, null-sector Gaussian estimate, and actual-versus-high-plus-small
comparison remain the three analytic tasks.

For the middle term, the module now reuses the repository's standard
Hilbert--Schmidt second-moment/Markov lemma instead of reproving Gaussian
integration: at each fixed environment and exposed high/small pair, a bound
on `(X_s-X_ref) P_0` gives the dimension-free tail
`P(||(X_s-X_ref) xi_0|| >= radius) <= rho^2/(3 radius^2)`.  This is only the
correct fibre estimate.  Moving it into the initialization probability space
still needs joint measurability of the hard high/small/null projector pair,
which is deliberately not claimed here.

`InitializationPostKickFeatureMapSplitComparison.lean` removes one remaining
deterministic specialization gap.  Its width-correct Hilbert--Schmidt bound
now works for **any** exact high/complement split of the standardized
amplitude, by reusing the generic first-kick score comparison.  In particular,
apply it to the frozen high-plus-small sample with `complement = xi_s` to
obtain the required `X_s-X_ref` map estimate.  Converting that map estimate
to the first field bound and proving the small-source and row envelopes are
still separate tasks; no probability conclusion is claimed.

That specialization is now an exported theorem: under the residual-offset,
high-source, small-source, and outer-row envelopes, the Hilbert--Schmidt norm
of the literal high-plus-small map minus the high-only candidate is bounded by
`rowEnvelope * sqrt(r) * |expansion| *
2 * smallRadius * (offsetRadius + 2 * highRadius + smallRadius)`.  It is the
exact width-normalized deterministic map bound needed for the first term of
the three-way identity.  The new reusable finite Cauchy--Schwarz lemma turns
coordinate Hilbert--Schmidt mass into a pointwise field bound, and the
high-plus-small active field now receives this explicit product bound.  The
only outstanding inputs for this first term are the probability envelopes for
its displayed radii and row sum.

The same split comparison and Cauchy--Schwarz conversion now bound the third
field `(X_actual-X_s) xi` with the full standardized-source norm times the
same expression using the *negligible* source radius.  This is the valid
place to use `||xi|| = O(sqrt n)`: the null-sector source estimate must first
make the map error substantially smaller.  Thus both deterministic terms of
the three-way split are formalized; the middle conditional Gaussian term and
the envelope probabilities remain.

The complementary `L²` best-approximation interface is now proved too: the
ambient finite compression is no farther from `L_0 xi` than any member of the
finite componentwise shifted-Legendre subspace.  This uses Mathlib's
orthogonal-projection minimum directly and gives the economic handoff for a
future Taylor or ellipse candidate.  The unresolved work is deliberately
kept separate: componentwise field membership, an analytic norm estimate, the
full weak interval `H^10` completion, and the inverse inequality are not
supplied by this `L²` lemma.

The smooth-core interval realization is now present economically: a `C^10`
function maps to the finite `PiLp 2` jet of derivative orders `0` through
`10`, whose squared norm is exactly the sum of its normalized-`L²` derivative
norms.  The same construction supplies the finite-column square-sum quantity
needed for a Hilbert--Schmidt estimate.  It deliberately is not yet a weak
Sobolev completion, and it does not prove the source's Legendre inverse or
Bernstein-ellipse tail; those are now isolated scalar analytic obligations
rather than implicit representation gaps.

The direct Taylor route now reaches this smooth-core norm as well.  A
pointwise envelope for each of the first eleven derivatives of the actual
Taylor remainder controls its corresponding normalized-`L²` coordinate, and
the `PiLp` jet norm is bounded by the Euclidean sum of those envelopes.  Thus
the next analytic work is specifically to derive useful nested-sine derivative
envelopes and compare the direct polynomial candidate with the required
Legendre compression; no `H^10` conclusion is being inferred from the earlier
scalar `L²` tail alone.

The candidate itself is now an explicit environment-first continuous linear
map of the amplitude vector: it assembles the output and response Taylor
polynomials directly into the existing finite degree-`≤ M` Hilbert subspace.
Its source-normalized form has rank at most `(r + 1)(M + 1)`.  This is the
economical substitute for the internal compression construction once the
direct `H^10` error is assembled; it is not identified with the orthogonal
Legendre projector, so no projector-tail or spectral-measurability conclusion
is being imported by notation.

The missing derivative calculation for this alternative has now been closed
at the scalar-column level.  Differentiating an order-`M` Taylor polynomial
lowers its degree and shifts the source derivative; Taylor's standard
remainder theorem then gives the `m`th rescaled error a factor
`1 / (M - m)!`.  The affine change back to `[-1,1]` contributes `2^-m`.
Applied to the existing Faà di Bruno envelopes, this proves a concrete
smooth-core `H^10` bound for every initialized output and cosine-response
column when `10 ≤ M`.  What remains is to assemble these random column bounds
into a high-probability Hilbert--Schmidt/operator estimate and choose `M` for
the required rate; no Legendre-tail conclusion is being substituted.

The same column bounds are now deterministic on the existing full entry
event: its outer-weight and hidden-weight thresholds dominate the concrete
Faà di Bruno envelope, yielding threshold-only `H^10` direct-Taylor bounds
for every output and response column.  This removes the coefficient-level
randomness from the scalar estimate.  The next distinct step is a finite
component/column Hilbert--Schmidt assembly, followed by an asymptotic choice
of thresholds and Taylor degree; neither is hidden in this event transfer.

The finite Hilbert--Schmidt geometry is now compiled independently of that
event transfer.  The output and response direct-Taylor remainders form actual
smooth-core `H^10` jets, and the exact source scaling by `n⁻¹ᐟ²` is carried
through the jet norm before summing all component/column squares.  The result
is an explicit deterministic source-column HS-envelope inequality.  The
remaining join is precise: substitute the full-entry envelopes into this
finite HS sum, then prove the threshold/degree asymptotics; it does not
require a new infinite-dimensional operator theory.

That substitution is now itself compiled. On full entry, the complete
source-normalized direct-Taylor `H^10` HS remainder is bounded by one finite,
threshold-only expression. A compiled atomic-partition audit proves that this
*certificate* is at least `(2 n r W H)^(M+1) / M!` in its outer-column
zeroth-derivative contribution. Thus, for the probability-useful coordinate
thresholds and `M = O(log n)`, this full-entry route cannot establish the
required `n^-20` bound. This is not a lower bound on the true Taylor error.

The economic repair is a different event, not a larger full-entry threshold:
prove a high-probability complex analytic-envelope event for the initialized
columns, retain the already compiled direct finite Taylor compression, and
use the Taylor series directly. Under a disk bound for the rescaled source
`g(t)=f(2t-1)` on `|t| ≤ 5/4` (which stays inside the manuscript's `|x|<4`
domain), geometric coefficient bounds would give an `H^10` direct-Taylor
tail of order `A (M+1)^10 (5/4)^(-M)`. Summing the finite column envelopes
and taking `M = ceil(c log n)` can then yield `n^-20`. The missing theorem is
therefore the high-probability analytic-envelope event and its coefficient
decay, not a Legendre inverse inequality; this plan makes no claim that event
is currently formalized.

The deterministic analytic handoff is now compiled: a rescaled Cauchy-style
derivative envelope `A ell! q^ell` gives the smooth-core direct-Taylor tail
with its exact `q^(M+1)` factor separated from the finite derivative loss.
Consequently, the only source-specific analytic theorem needed by this route
is to establish that envelope with `q < 1` on a high-probability initialization
event and then sum its finite column prefactors. No new Legendre orthogonality
or inverse estimate is required.

The analytic handoff now uses Mathlib's actual higher-order Cauchy estimate,
not a bespoke coefficient theorem: an entire complex extension of a real
source column, together with a uniform circle bound of radius `R` around each
rescaled interval point, gives the compiled envelope with `q = R⁻¹`.  This
makes the remaining analytic target fully concrete: construct the MMNN
complex extension and prove its high-probability disk/circle bound with a
fixed `R > 1`.  It does not yet provide either premise.

At the hidden layer, the complex-extension premise is now closed: the finite
inner sine sum has an explicit entire complex continuation, and rescaling it
has exactly the real source restriction used by the direct Taylor machinery.
Consequently, the remaining Cauchy premise for a hidden coordinate is only a
uniform circle bound.  The outer affine/sine continuation and its bound still
need to be propagated separately.

The outer affine phase and outer sine feature now have the analogous entire
continuations and exact source-rescaled real restrictions.  Thus the Cauchy
route reaches the actual initialized output columns without any continuation
assumption.  The response-column continuation and, decisively, a useful
uniform complex-circle bound for these nested functions remain open.

The cosine--outer-weight response columns now have the same continuation and
restriction bridge.  Thus every output/response column entering the direct
finite Taylor compression has the required entire extension.  The sole
remaining Cauchy-side issue is quantitative: establish a simultaneous useful
circle bound, then turn it into the finite-order coefficient event.

That final analytic handoff is now specialized to the actual outer sine and
cosine-response columns: any source-rescaled circle bound immediately
instantiates their geometric Taylor envelopes.  Consequently a later
probability event does not need another custom differentiation proof or a
Legendre comparison; it must only provide the stated circle bounds with a
radius that yields the required degree rate.

The finite-order conclusion is now itself specialized: for `R > 1`, the
circle bound for either actual outer column directly yields the compiled
degree-`M` `H^10` tail.  The proof derives the harmless nonnegative envelope
constant from a nonempty circle, avoiding an additional analytic hypothesis.
Thus the only missing tail work is genuinely quantitative and simultaneous.

The hidden circle bound is now explicit and deterministic: it costs the
hidden bias plus a finite hidden-row `ℓ¹` sum weighted by
`exp(|frequency · Im z|)`, with exactly the factor-two imaginary stretch
under source rescaling.  This validates the complex-growth propagation but
also shows why a coordinatewise envelope alone is not an economic rate proof;
the remaining event must exploit sharper row-level Gaussian control.

That row-level calculation is now formalized at one deterministic complex
point after removing the hidden bias.  Its real and imaginary parts are each
explicit Gaussian row functionals with exact variance proxies, and their
finite union gives a complex-norm tail.  This is intentionally not a circle
supremum or a net argument, and it has not yet been transported across the
randomized uniform fixed block.

The requisite conditional-law bridge is now compiled.  The uniform
frequencies, phases, and outer biases are a measurable fixed block, the
relevant row-linear coefficient functional is jointly measurable with a
hidden-weight row, and that row has its unconditional law as a constant
conditional distribution given the block.  The functional consequently has
its explicit parameter-dependent conditional kernel.  This conditional-law
module alone did not express the fixed-block variance proxy or transport the
displayed tail; those obligations are addressed separately below.

The first numerical part of that transport is now exact: on unit-frequency
support and at nonzero width, the source-rescaled order-`m` hidden Taylor
functional has variance proxy at most `4^m / 3`.  This is an economical finite
sum estimate, rather than a new concentration layer.  It identifies the
uniform conditional tail scale but does not itself apply the conditional
kernel, union over orders or a circle net, or propagate through outer columns.

The same scale has now been transferred to the decoded initialization law:
the unit-frequency support event makes it hold almost everywhere for every
fixed Taylor order.  This removes a support bookkeeping step from the future
transport, but an almost-everywhere variance bound is not a conditional tail
inequality and supplies none of the required simultaneous control.

The conditional-kernel transport is now itself compiled at one row and one
positive order: evaluating the named kernel at a fixed uniform block is the
pushforward of the original Gaussian row, so its exact two-sided tail follows
without a new probability theorem.  This establishes a genuine regular
conditional-kernel tail, but it does not yet combine the support variance
envelope with that kernel, integrate over the random block, or union over the
selected orders and rows.

The standard integration mechanism is now available as a small reusable
interface: a `HasCondDistrib` kernel bound on a measurable conditioning set
gives the simultaneous event measure as a restricted kernel integral and an
immediate measure bound.  Thus the next hidden-tail theorem needs only the
MMNN-specific support-uniform kernel estimate; it does not require another
regular-conditional-probability development.

The zero-proxy branch required by that estimate is now explicit: for nonzero
width, a vanishing exact variance proxy forces every corresponding hidden
Taylor coefficient and derivative to be zero, so every strictly positive tail
event is null.  A quantitative uniform-tail proof may therefore split on the
proxy without losing the zero case to a vacuous sub-Gaussian denominator.

That split now gives the exact useful deterministic conclusion: on
unit-frequency support, every fixed-block positive-order hidden derivative
has the one-row tail with variance scale `4^m / 3`.  This is the first tail
whose right-hand side is uniform in the fixed block; the conditional-kernel
and integration interfaces isolate the remaining probability transport.

That conditional specialization is now compiled: on the measurable
unit-frequency subset of the uniform fixed block, the named conditional
kernel has precisely the same one-row/order `4^m / 3` tail.  The next
probability step is purely measure-theoretic integration of this kernel bound;
only then does the selected finite order/row union need a conditional version.

That integration is now completed for one row and one positive order: the
simultaneous initialization event consisting of the unit-frequency block
support and the tail exceedance has the explicit ENNReal probability bound.
The almost-sure support has now removed that intersection, yielding the
unconditional one-row, one-order initialization tail.  The remaining discrete
tail task is its finite union over the selected orders and rows.

The one-row tail is now also attached to the genuine object: the uniform
fixed-block linear functional is exactly the positive-order source-rescaled
derivative of the decoded initialized hidden coordinate.  This removes the
last semantic surrogate on the hidden Taylor branch before its finite union.

The functional-level finite union is now also unconditional: all rows and a
selected finite family of positive orders have the stated initialization-law
tail sum.  The already-proved derivative bridge is sufficient to transfer it
to the actual hidden Taylor event without further probability work.

That transfer is now compiled.  Thus the finite selected-order/all-row tail
statement controls the actual positive-order hidden derivatives of the
initialized network.  It is the completed discrete hidden-Taylor input for a
later complex-circle or direct outer-composition argument, not either closure
itself.

The same finite event now permits a positive threshold depending on the
selected derivative order.  Its compiled bound retains each individual
Gaussian exponent `-τ_m^2 / (2 (4^m / 3))`, rather than discarding the growth
of the variance proxy under a common threshold.  An economical continuation
must choose a summable finite/order truncation or derive a circle argument;
this result itself neither takes an infinite union nor controls the outer
composition.

For a common positive threshold the finite tail now also has its exact
measurable complement: every selected actual derivative in every hidden row
is strictly below that threshold, with probability at least one minus the
compiled Gaussian sum.  This is useful as a finite good-event component, but
it should not be conflated with a uniform analytic event: a circle bound,
infinite-order summation, outer-column transfer, and field synthesis remain
separate.

The all-positive-order union is now formalized as well.  For every strictly
positive threshold schedule it gives exactly the countable product-indexed
Gaussian `tsum` bound, using the standard measure union theorem rather than a
bespoke limiting argument.  The important unresolved quantitative step is now
visible rather than implicit: choose a schedule whose `tsum` has the desired
probability cost and whose derivative majorant yields a useful complex-disk
bound, then transfer it through the outer Gaussian rows.

The deterministic outer propagation is now an explicit compiled interface.
If the initialized hidden coordinates obey a uniform complex-disk bound, then
the outer affine phase has its exact outer-row `ℓ¹` envelope and the actual
outer sine and cosine-response columns inherit exponential pointwise bounds.
This closes no probability step: deriving a rate-useful hidden disk event and
handling the randomized outer rows are still the decisive missing estimates.

The Taylor-series step is now isolated with its correct hypothesis boundary.
A central Cauchy-scale derivative envelope gives coefficient bounds, and an
explicit exact Taylor-series recovery premise then gives the finite geometric
remainder.  The initialized sine continuations are mathematically entire, but
the formal bridge from those particular continuations to that recovery premise
is still required; central derivative tails alone are not silently treated as
a complex-disk bound.

The outer Gaussian layer now also has a reusable row-linear interface.
Conditioning outside one outer-weight row leaves the explicit Gaussian kernel
for every deterministic coefficient vector, together with its exact
two-sided tail.  This is the correct second-stage mechanism from the source
proof; the remaining work is to construct the hidden Taylor coefficient
vector as a measurable conditioning environment and control it on the hidden
analytic event.

The entire-continuation gap at the hidden layer is now closed.  Mathlib's
complex Taylor-series theorem, together with the existing real/complex
derivative identification, proves exact central Taylor recovery for every
source-rescaled hidden coordinate on `[0,1]`.  Thus the majorant's remaining
hidden-side obligation is quantitative: turn the all-order Gaussian tail
schedule into the Cauchy-scale derivative envelope needed for a useful disk
or direct remainder estimate.

A first all-order schedule is now compiled: the threshold matched to the
variance scale `4^m / 3` makes the `m`th Gaussian exponent exactly `-m`, and
the positive-order numerical tail series is finite.  It proves countable
probability summability economically, but it deliberately does not solve the
analytic tradeoff: the Cauchy majorant needs a factorial times subunit
geometric envelope, together with a quantitatively small failure budget.

The deterministic hidden remainder step is now compiled with no implicit
analytic assumption.  On the complement of the all-positive factorial Cauchy
tail, an explicit zeroth-derivative bound completes the all-order envelope;
the recovered complex Taylor series then gives the actual hidden-coordinate
geometric `taylorWithinEval` remainder.  Thus the remaining hidden analytic
tail work is exactly the probability of this factorial schedule and the
zeroth-order event, before any outer-row or field aggregation.

The factorial schedule's numerical core is now compiled as well.  For the
fixed threshold `m! 2^-m`, its exact Gaussian exponent is
`(3/2) (m!)^2 / 16^m`; Mathlib's factorial-versus-power theorem makes this
eventually dominate `m`, so the full-order numerical tail is summable.  The
remaining transfer through the positive-order subtype and the separate
zeroth-order hidden-coordinate event are finite bookkeeping obligations, not
a new analytic growth estimate.

The positive-order restriction is now compiled too, by transporting the
numerical NNReal series through its real coercion and Mathlib's standard
subtype summability theorem.  Thus the exact derivative-order index used by
the hidden event is covered; only its finite row product and the zeroth-order
component still stand between this schedule and one complete hidden analytic
good event.

The finite-row package is now complete.  Reindexing the Gaussian `tsum` by
`Fin r × {m : Nat | 0 < m}` and applying Mathlib's product/Fintype sum rules
shows the exact actual hidden derivative event has a finite tail series across
all rows and orders.  The sole hidden-event gap is now the zeroth coefficient
(together with an explicit small, rather than merely finite, failure budget).

The full-entry event now supplies that zeroth coefficient deterministically.
Its existing coordinate bounds and `|sin| ≤ 1` give the actual source-rescaled
hidden value at the Taylor center the bound `((n : ℝ) + 1) H`.  Therefore the
hidden majorant can be instantiated on the intersection of full entry and the
factorial positive-order event; proving a useful probability lower bound for
that intersection is the remaining probability bookkeeping.

That deterministic intersection has now been compiled.  Provided
`1 ≤ ((n : ℝ) + 1) H`, full entry and avoidance of the factorial derivative
tail give the exact geometric `taylorWithinEval` remainder for every actual
hidden coordinate.  This is the completed hidden analytic-tail *implication*;
what remains is its small-failure probability and propagation through the
random outer rows and finite field assembly.

The probability composition itself is now a reusable finite-measure lemma:
an entry-event lower bound minus a tail-event upper bound controls the
intersection with the tail complement, with no fictitious independence
assumption.  Supplying its two MMNN inputs is the next narrow task.

The all-order factorial tail is now supplied in real-measure form as well:
its finite Gaussian `tsum` upper-bounds the actual derivative event under the
initialization law.  The existing full-entry lower bound is the only remaining
input to the compiled intersection lemma.

That assembly is now complete at the hidden-coordinate level.  Full entry
intersected with the factorial all-positive derivative complement is a named
good event with its exact lower-bound interface, and every one of its hidden
coordinates has the compiled geometric Taylor remainder.  This is not the
manuscript's full analytic tail: the randomized outer-row coefficient step,
finite field synthesis, useful failure-rate calibration, and all target and
stopped-trajectory certificates remain distinct work.

The same hidden remainder is now written at actual source points against the
implemented `sourceTaylorPolynomial`.  This removes the last affine-coordinate
translation before outer affine-map propagation, but it makes no uniform
supremum, outer sine, response-column, or Hilbert-field assertion.

The source tail is now uniformized economically: the rescaled radius `1/2`
and denominator lower bound yield the explicit factor
`2 ((n : ℝ) + 1) H 2^(-(M+1))` throughout `[-1,1]`.  The next analytic layer
is therefore a finite outer-affine summation, followed by the nonlinear outer
sine rather than another hidden-coordinate estimate.

The same scale now survives the finite combinatorial step: all hidden rows
and any selected finite set of positive orders have the corresponding
explicit deterministic-block union bound.  This is the maximal finite
closure before conditioning; only the random-block transport and then the
complex-continuum and outer-column steps are still missing on this branch.

The finite combinatorial endpoint is now also available for a deterministic
block: all rows and any selected finite set of positive orders are unioned
with their exact variance-proxy tails.  It deliberately retains those exact
proxies rather than forcing a fragile simplified exponent.  The remaining
probability work is to transport this finite event through the random block,
then establish the needed complex-continuum and outer-column controls.

At a complex point, the corresponding real and imaginary hidden-row variance
proxies are now bounded by `exp (2 Ω R) / 3` on a radius-`R` disk with
frequency scale `Ω`.  This is the exact deterministic variance input for the
pointwise complex tail, but it neither improves that tail automatically nor
upgrades it to a net or circle-supremum event.

The deterministic growth input for such a bound is now also explicit:
`‖sin z‖ ≤ exp |Im z|`, with a finite weighted-sum corollary.  This is the
economical replacement for a new complex-analysis library layer.  It leaves
open the high-probability control of the hidden and outer imaginary parts
that would make the resulting circle bound polynomially useful.

More economically, the eventual direct `H^10` remainder proof consumes that
estimate only at derivative order `M + 1`.  A separate compiled interface now
accepts precisely this finite-order envelope.  Thus the random analytic event
for a chosen `M = O(log n)` need not establish a single universal all-orders
statement; it need only supply the selected finite coefficient order for
each column.  The complex Cauchy bridge remains available when it is the
shorter way to prove that bound.

The first genuine probabilistic component of that event is now explicit.  At
every positive Taylor order, a rescaled hidden-coordinate derivative is a
finite linear functional of exactly one hidden-weight row.  That row is
independent of its complementary finite environment, jointly Gaussian, and
has its unconditional law as a constant conditional distribution.  Thus a
later coefficientwise tail may condition before applying a standard Gaussian
linear-image estimate.  What is still missing is the simultaneous all-order
summation, its radius-uniform complex version, and the propagation through
the nonlinear outer weights and sine.

For a deterministic fixed inner block, this has now become a concrete tail:
each positive derivative order has the exact proxy
`trainableVariance n * sum_j coefficient_j^2` and a two-sided sub-Gaussian
bound.  This is sufficient raw material for a finite union over selected
orders and hidden rows once the fixed-block conditioning is transported.
It does not itself condition on the randomized uniform fixed block, take that
union, or reach the nonlinear outer feature.

The corresponding outer-weight row now has the same exact conditional
Gaussian package against its full complement.  This supplies the second
independence layer needed to expose a single outer column after the hidden
row has been handled.  It is deliberately only a row law: the coefficient
map through the nonlinear hidden/outer composition and its tail bound still
must be constructed.

The direct finite compression is also now tied exactly to the actual source
operator: componentwise, `L₀ ξ - T_M ξ` is the finite sum of standardized
amplitudes times the concrete direct-Taylor remainder columns, and those
coordinate identities assemble in the source `L²` field.  This is the correct
algebraic handoff for an eventual synthesis/HS inequality.  It does not yet
assert an `H^10` norm of the amplitude synthesis; that needs a separate
finite-column argument rather than a coordinate rewrite.

The same direct compression now has a finite Euclidean spectral package:
after the canonical amplitude-coordinate equivalence, its `T†T` Gram is
symmetric and positive, has exactly the same kernel as the compression, and
has rank at most `(r + 1)(M + 1)`.  Mathlib then supplies ordered nonnegative
singular values with that support bound.  This is sufficient finite algebra
for a future direct-Taylor threshold split; it does not create threshold
projectors, prove their environment measurability, or compare them with the
existing shifted-Legendre spectral construction.

That threshold split is now constructed deterministically from the symmetric
Gram eigenspaces.  The high (`τ² ≤ s`), small (`0 < s < τ²`), and null (`s=0`)
subspaces cover the amplitude space; the active high-plus-small space lies in
the Gram range and has rank at most `(r + 1)(M + 1)`.  Their orthogonal
projectors are available, and the null projector is annihilated by the direct
compression.  The next spectral obligation is specifically environment
measurability of these projectors (then a Gaussian split); no tail rate or
Legendre comparison was introduced to obtain this algebraic closure.

For each scalar component, the degree-span bridge now also instantiates that
minimum directly: the shifted-Legendre star-projection error is bounded by
the error of any affine degree-`≤ M` polynomial candidate.  This avoids a
second projection proof when the analytic candidate is eventually available;
it does not determine the source-specific simultaneous output/response
candidate required by the source.

The accompanying finite assembly is now compiled: canonical linear component
injections map scalar shifted-Legendre members to the Hilbert subspace, and a
finite sum of degree-bounded polynomial components is therefore in the exact
compression subspace.  The remaining analytic task is to construct those
polynomials from the actual source field and prove their norm error.

The final algebraic handoff is now explicit: the Hilbert shifted-Legendre
star projection has error at most that assembled polynomial candidate's
error.  Consequently, a genuine source-specific degree-`M` analytic estimate
will attach directly to the actual compression, without another projection
argument.

The scalar measure-theoretic handoff is now explicit as well: an everywhere
or a.e. uniform bound between an `L²` source component and its affine
polynomial candidate gives the same normalized-`L²` error.  It uses the unit
mass of the source measure and Mathlib's standard `Lp` bound, so Taylor or
ellipse work need only establish the genuine pointwise analytic estimate.
This does not construct that estimate or replace the missing `H^10` tail.

The real-variable Taylor route now has its complete algebraic and
measure-theoretic endpoint in Lean.  The candidate is defined directly as a
degree-`≤ M` polynomial in the affine source coordinate; if the rescaled
component has an `(M+1)`-st derivative bound `C` on `[0,1]`, Mathlib's Taylor
theorem yields normalized-`L²` error at most `C / M!`.  Thus the nested-sine
analytic module need only prove an explicit derivative envelope.  This is an
economical `L²` compression route, not a claim that the stronger source
`H^10` tail or its downstream shell consequences have been proved.

The inner affine-sine case is now discharged exactly: after source rescaling,
Mathlib's iterated-derivative calculation gives the envelope
`|2 omega|^m`, hence the direct degree-`M` candidate error
`|2 omega|^(M+1) / M!` in normalized `L²`.  This confirms the Taylor route
on the source's elementary inner features.  The remaining analytic task is
to bound derivatives of the outer sine after its finite, environment-dependent
linear combination of these features; this milestone does not claim that
composition envelope.

The finite linear combination itself is now also formalized economically.
For arbitrary coefficients and affine frequencies, Mathlib's iterated-
derivative-of-a-finite-sum rule and the triangle inequality give the exact
coarse envelope `sum_j |a_j| |2 omega_j|^m` after rescaling.  The generic
Taylor bridge therefore gives its factorial normalized-`L²` error with the
same weighted sum at order `M + 1`.  This is the deterministic varying part
of a hidden coordinate.  The next real analytic step is a controlled Faà di
Bruno bound for the outer sine; no outer composition, random environment
event, conditional split, or `H^10` estimate is being inferred here.

This generic calculation is now connected directly to the MMNN architecture:
the hidden bias disappears from each positive-order derivative, while the
remaining literal hidden-coordinate envelope is
`sum_j |hiddenWeight i j| |2 innerFrequency j|^m`.  It gives the same direct
factorial `L²` Taylor error for each actual hidden coordinate.  The next
module should sum these bounds through the fixed outer map, before applying a
coarse Faà di Bruno estimate to `sin (outerPhase)`.

The outer affine-map summation is now proved as well.  For each positive
order, the exact coarse bound is
`sum_i |outerWeight k i| sum_j |hiddenWeight i j|
|2 innerFrequency j|^m`, and the generic Taylor bridge turns it into a
direct factorial normalized-`L²` approximation for the literal `outerPhase`.
This completes the linear analytic layers.  The next, genuinely new task is
to apply Mathlib's Faà di Bruno theorem to the final outer sine, and to bound
the resulting finite partition sum economically.

That Faà di Bruno step is now compiled.  Mathlib expresses every rescaled
outer-feature derivative as a finite ordered-partition sum; bounding the
sine derivative by one and each factor by the named outer-phase envelope
gives an exact, finite derivative envelope and hence a direct factorial
normalized-`L²` Taylor bound for every literal `outerFeature`.  The remaining
analytic work is quantitative rather than structural: bound this envelope on
the actual initialization event, do the same for cosine-weighted response
columns, and assemble the simultaneous Hilbert--Schmidt compression tail.

The cosine-weighted response columns are now covered economically as well.
A common outer-bias shift by `pi/2` identifies `cos (outerPhase)` with the
already-treated sine feature, and multiplying by the fixed outer weight just
scales its envelope.  Both source column families therefore have explicit
componentwise Taylor remainders.  The next analytic module must turn the
random coefficient bounds into a joint finite-field/Hilbert--Schmidt tail;
it should not redo the nested-sine derivative calculation.

The componentwise Taylor remainders are now transferred directly to the
actual scalar shifted-Legendre star projections using the existing Mathlib
projection-minimum theorem.  Thus the remaining compression task has a
sharp boundary: assemble these verified scalar tails into the project’s
finite `L²` Hilbert field, then control the displayed envelope jointly on the
initialization event.  No new scalar approximation theorem is needed.

The required finite-field norm step is now available in a deliberately
economical form.  Any `PiLp 2` field is the finite sum of its single-component
injections, so the norm of its error from component candidates is bounded by
the sum of scalar errors.  The next task is to identify the components of the
actual initialized amplitude Hilbert field with the two newly bounded column
families and instantiate this lemma; only then should probability bounds be
applied to the resulting envelope.

That field-coordinate identification and the final deterministic assembly
are now completed with no new analytic machinery.  A finite amplitude-sum
lemma converts scalar errors to the explicit `sum_k |a_k| C_k` bound.  It
applies directly to the output outer-feature synthesis and, after an `Lp`
equality proof, to every actual hidden-bias tangent coordinate.  The finite
`Option (Fin r)` candidate is now assembled, degree-checked, and proved to
belong to the exact shifted-Legendre Hilbert subspace; the component injection
inequality yields its full initialized-field tail.  The next analytic task is
therefore quantitative: bound the one displayed random envelope on the
initialization event.  That task is discharged immediately below.  This
remains an `L²` compression route and does not substitute for the manuscript's
stronger `H^10`/Hilbert--Schmidt tail wherever that is required downstream.

That coefficient-event bound is now discharged for the existing full-entry
event.  Its compact frequency support, outer-weight threshold, hidden-weight
threshold, and amplitude threshold yield the deterministic phase envelope
`r W (n H 2^m)`.  Feeding it termwise through the already formalized finite
ordered-partition expression gives a deterministic outer-feature envelope;
we retain that finite expression instead of spending lines on a loose closed
form for its cardinality.  The actual Hilbert star projection is then no
farther than the assembled polynomial candidate, so its normalized-`L²` tail
is bounded on full entry by one threshold-only scalar.  The full-entry event
already has its explicit finite Gaussian-union lower probability bound.
That transfer is now exported explicitly as
`initialization_initializedAmplitudeL2TaylorTailGoodEvent_measure_lower_bound`,
by full-entry containment and `measureReal_mono`; it is not merely an
informal probabilistic corollary.  This still does not show that the direct
envelope has the manuscript's `n^-20` scale.
The remaining analytic question is not this direct `L²` tail, but any
stronger `H^10`/Hilbert--Schmidt transfer demanded by later manuscript steps.

For every fixed non-amplitude environment, the Gaussian part of the displayed
finite split is now a direct Mathlib consequence rather than a new
probability development.  The standardized Euclidean vector has covariance
`I/3`; the joint Gaussian law of its three fixed projector images and the
orthogonality of their ranges give mutual independence and the projected
covariance formula.  The remaining source statement is conditional on a
random exposed environment, so this fixed-parameter result must not be
presented as its regular-conditional upgrade.

The fixed-environment split now also has the exact form used by a reference
construction: every measurable selection of the high projected amplitude is
independent of the paired small/null projected Gaussian remainder.  This
uses Mathlib's finite independent-family composition rather than an informal
conditioning argument.  It still cannot be applied to a random
environment-dependent spectral projector until joint measurability of that
projector field and the corresponding conditional transport are established.

The standardized Euclidean amplitude vector is now also proved independent
of the entire complementary tuple, by composing the existing raw-block
independence with the deterministic standardization and Euclidean equivalence.
This establishes the required conditioning order at the unconditional
finite-product level, but it does not by itself construct the conditional law
of projectors whose coefficients are random functions of that tuple.

That raw statement is now expressed as an actual regular conditional law:
given the complete complementary tuple, the standardized Euclidean amplitude
vector has a constant kernel equal to its marginal law.  It is the exact
non-adaptive foundation for the source's conditioning order.  It deliberately
does not cover the threshold-projected vector: proving its kernel requires
joint measurability of the environment-indexed spectral projectors, which is
not supplied by the current finite-eigenspace construction.

The generic conditional-transport step is now compiled: an arbitrary jointly
measurable map of an exposed environment and an independent input has the
explicit conditional kernel obtained by mapping the constant input law.  Thus
the remaining gap is no longer conditional-probability algebra.  It is the
concrete measurability of the environment-to-Gram field and of the threshold
spectral map `(e, xi) ↦ P_i(e) xi`; threshold projectors can jump at eigenvalue
crossings, so ordinary continuity cannot replace that proof.

The first concrete Gram-field layer is now present: the normalized pointwise
source columns give an unprojected finite coordinate Gram matrix whose entries
and raw matrix action are jointly measurable.  The next required identification
is with the *shifted-Legendre compressed* source Gram used by the existing
threshold subspaces.  This unprojected result does not by itself make those
subspaces or their projectors measurable.

That unprojected source-coordinate matrix is now also certified as the
literal Hilbert Gram of a finite direct sum of normalized `L²` source columns.
Its positive ridge therefore has a total measurable inverse action and an
exact finite linear-system identity, with no hard spectral selector.  This is
an economical conditional-law input for a source-coordinate approximation,
but it deliberately makes no identification with the direct-Taylor Euclidean
Gram, the shifted-Legendre compressed Hilbert Gram, empirical covariance, or
the manuscript's `P_low` resolvent.  In particular, it does not eliminate the
finite-jet/environment-measurability lemma still needed for the direct-Taylor
field.

The fixed-test analysis layer is now also measurable: integrating every
standardized source column against each concrete shifted-Legendre test yields
a finite coefficient matrix `C`, and its coordinate `CᵀC` Gram and raw action
are jointly measurable in the environment and amplitude input.  This narrows
the missing identification to the exact Hilbert projection normalization and
the measurable spectral construction.  It does not conflate a test-analysis
Gram with `S₀† S₀`, nor does it select eigenspaces at eigenvalue crossings.

An economical measurable regularization is now compiled for that same
fixed-test matrix: `CᵀC + μ I` is positive definite when `μ > 0`, and its
total finite-matrix inverse, applied to a raw amplitude vector, is jointly
measurable in the environment and input; the positive-definiteness proof also
now verifies the exact finite linear-system identity.  This avoids a
discontinuous hard threshold selection for the analysis Gram, using Mathlib's
adjugate formula for the everywhere-defined matrix inverse.  It is only a
regularized analysis-matrix candidate: no identification with `S₀†S₀`, covariance
comparison, source parametrix, empirical ridge estimate, or actual `P_low`
resolvent conclusion is asserted.

An audit of the missing identification fixes its exact normalization.  The raw
shifted-Legendre tests are orthogonal but not orthonormal for the normalized
interval measure: their expected diagonal squared norm is `(2j + 1)⁻¹`.
Thus the true projection-compression Gram should be the *weighted* matrix
`Cᵀ D C` with `D[j,j] = 2j + 1`, not the unweighted `CᵀC` above.  Mathlib's
shifted-Legendre library exposes the polynomials and their algebraic
properties but not this interval integral theorem.  The next economic bridge
is therefore a bespoke finite orthogonality/norm proof, followed by its
componentwise lift to `S₀†S₀`; claiming the existing analysis Gram is the
Hilbert Gram would be false.  The requisite new Rodrigues/change-of-variables,
repeated-integration-by-parts, endpoint-vanishing, and factorial-normalization
library is estimated at 2.5--5k Lean lines, followed by roughly 0.6--1.2k
lines for the weighted `Cᵀ D C` transport and true-Gram measurability.  It is
a genuine analytic/combinatorial block, not a short Mathlib reuse.

The finite-dimensional algebra after that analytic input is already available
generically.  Given an orthonormal basis of a projected subspace and identities
expressing its coordinates as weighted raw coefficients, Lean reconstructs the
orthogonal projection and proves its column Gram is exactly `Cᵀ D C`.  Thus the
eventual Legendre proof need only provide the concrete basis and coordinate
formula; it will not need a second projection/Gram calculation.

The conditional-law transport for the regularized *analysis* action is now
also packaged.  Given the complete non-amplitude environment, its law is the
pushforward of the unchanged standardized output-amplitude Gaussian through
the jointly measurable ridge map.  This reuses the already proved product
independence and does not furnish a high/small/null projected Gaussian split,
the Hilbert-Gram identification, or a covariance/ridge bound.

The direct analytic prerequisite is more costly: Mathlib has the
shifted-Legendre definitions but no bounded-interval `H^10` projection-tail
or Bernstein-ellipse theorem.  The source-faithful Legendre proof must thus
be developed locally.  As an economic alternative to evaluate before that
large development, Mathlib's complex Taylor-series geometric approximation
and Cauchy derivative bounds could yield a finite degree-`M` compression with
the same `(r + 1)(M + 1)` dimension.  It can enter the proof only after a
formal bridge proves the exact approximation interface needed here.  In
particular, both polynomial degree membership and the affine evaluation-to-`L²`
bridge are now compiled; the `L²` best-approximation bridge then still needs
componentwise field membership and an inverse inequality to yield the
exact Legendre `H^10` tail.  It is a plan, not a replacement claim for the manuscript's
Legendre projector.  Mathlib has the reusable `L²` best-approximation,
degree-span, Taylor-remainder, and geometric-tail APIs, but no interval
Sobolev norm, Legendre approximation theorem, or inverse inequality.  The
economic analytic route is therefore to combine those existing pieces with
one bespoke inverse inequality, keeping the nested-sine envelope event as its
own probabilistic module.
To use it at entry we must first prove the relevant reference curve/operator
factors through the complementary tuple.  The manuscript instead needs a
larger but source-faithful amplitude split: expose the non-amplitude
environment, compress the two initial amplitude fields, take fixed singular
projectors, and condition only on the high-singular amplitude component.  The
remaining projected Gaussian is then independent of the reference feature
operator.  This avoids the invalid and more expensive route of conditioning
directly on the adaptive entry curve or shell event.

All four trainable blocks are now packaged at time one: the output block uses
its entry threshold plus `|eta| S`, while the hidden block uses `H + |eta| T
S`.  This is the completed deterministic upper-envelope interface for the
first exact kick.  It still does not supply the source theorem's lower shell,
multi-step stability, or conditional Gaussian estimates.

Integrating the same pointwise envelope gives a deterministic population-loss
upper bound.  It is an exact entry-energy bookkeeping tool, not a proof that
the randomly initialized loss has the manuscript's desired small constant.

The Gaussian coordinates also have exact zero means and the stated variances
under the finite-product initialization law.  This removes basic moment
bookkeeping from the remaining probability work, but does not supply the
tail/concentration bounds or the conditional Gaussian split.

The same coordinate laws now transfer Mathlib's sub-Gaussian MGF and
one-sided tail bound to each representative initialized Gaussian coordinate.
The compact uniform coordinates have their exact almost-sure support, and the
full-period sine correlation has been transferred all the way to each actual
outer-bias coordinate.  The remaining probability layer is genuinely
multivariate and adaptive: it needs finite-dimensional concentration, the
shell event, and the conditional Gaussian split, not another scalar-tail or
one-coordinate phase wrapper.

The unit-frequency support is now also a simultaneous almost-sure event for
the whole finite inner-frequency block and transfers directly through the
decoder.  It supplies the hypotheses of the deterministic chord estimates on
actual samples, without contributing a failure-probability term.

The full compact fixed initialization block (frequencies, phases, and outer
biases) is now likewise a single almost-sure decoded event.  This records the
precise compact domain for the later uniform spatial estimates.

Consequently, the complete initialized network has its finite output-chord
bound almost surely, with the exact decoded parameter envelope retained.  A
quantitative bound on that random envelope remains part of the entry event.

Adding the fixed target envelope yields the corresponding almost-sure
initialized-residual chord bound.  It supplies regularity, but not the
conditional Gaussian smallness that the entry package needs.

A deterministic weighted row sum now has the exact summed Gaussian variance
proxy and its Chernoff tail bound.  This is the reusable finite-dimensional
input for the outer-row part of the entry event; it does not control the
adaptive fields.  The stopped-path energy calculation now also yields the
actual Euclidean ball-radius conclusion after its displayed scalar budget.

The initialized outer-row covariance has also been checked entrywise: distinct
entries have zero cross moment and the diagonal moment is the stated
variance.  On the deterministic target side, every positive sine/cosine mode
has its exact normalized energy `1/2` and mean zero, while the constant has
normalized integral one.  These are finite-dimensional inputs to the eventual
target parametrix, not that parametrix itself.

The remaining finite target-basis cross terms are now exact as well: distinct
positive cosine modes and distinct positive sine modes have zero normalized
inner product, and every sine--cosine pair does.  The implementation reuses
product-to-sum identities and shared symmetric-interval integrals, avoiding a
second finite-matrix orthogonality development.  This records target-space
bookkeeping only; it is not the target parametrix or its empirical ridge
bound.

Finite target mean bookkeeping is also exact: the normalized mean of the
implemented real trigonometric polynomial is its zero-frequency cosine
coefficient.  In particular, targets with vanishing constant coefficient
have zero normalized mean.  This is a direct finite-sum consequence of the
mode identities, not a normalization or parametrix hypothesis.

Likewise, exact pairing with each positive target sine or cosine mode now
recovers one half of the corresponding coefficient.  This uses a single
finite expansion and the existing mode identities, avoiding an expensive
double-sum Parseval detour.  It provides target-space coordinates for later
parametrix work but does not establish the required covariance inversion.

Expanding only the second target factor then yields the exact finite
population-norm identity: the constant coefficient is squared with weight
one, and every positive sine/cosine coefficient is squared with weight one
half.  This formalizes the source's fixed-target normalization bookkeeping;
it still does not control the random MMNN covariance on that target space.

The target population norm is now also bounded directly by its finite
coefficient `ℓ¹` envelope.  This is useful deterministic input for entry-loss
bookkeeping but does not impose the source theorem's separate normalization
assumption on the target structure.

The fixed trigonometric target now also has a finite explicit source-chord
envelope, obtained directly from Mathlib's sine and cosine Lipschitz bounds.
It will combine with the MMNN chord estimates in spatial regularity work; it
does not address target-space parametrix invertibility.

The residual now inherits this explicit source-chord envelope under the
unit-frequency condition.  It is the deterministic spatial regularity input
for later discretization and field estimates, not an empirical ridge or
conditional Gaussian result.

The outer-row Gaussian bookkeeping now includes an exact variance equality
for every deterministic linear functional and a finite maximum-tail event
for one row.  These are source-faithful finite-dimensional estimates.  A
simultaneous all-row/all-block event and the adaptive Gaussian split still
need their own careful probability accounting.

The corresponding finite double union bound now controls the whole
initialized outer-weight matrix.  It deliberately covers only that `n × r`
block; combining parameter families and proving the adaptive good event are
still separate tasks.

The initialized output-amplitude block now has the matching finite
two-sided maximum tail.  It is a direct finite-product consequence of the
implemented Gaussian law, not a substitute for the conditional Gaussian
split in the entry argument.

Those two concrete Gaussian block events are now combined with their exact
finite union bound.  The resulting event is useful entry bookkeeping, but it
does not yet include hidden trainable blocks, spatial nets, or adaptivity.

The output bias, hidden biases, and hidden weights now also have exact
two-sided coordinate tails and a finite aggregate event.  Together with the
separate output-amplitude block this completes elementary finite-coordinate
tail bookkeeping; it still does not prove the manuscript's adaptive field
concentration.

The separate output-amplitude and remaining-trainable events are now joined
with independent thresholds into one finite complete-trainable-block event.
This is an economical bookkeeping interface for entry bounds, not a claim of
joint concentration beyond the union bound.

Finally, the generic certificate-to-hitting theorem is specialized to the
actual finite-product initialization and recursively defined population-GD
run.  Hence completing the source theorem can only mean constructing its
specific certificate on this exact experiment; no abstract outcome model is
left in the final logical bridge.

## Current verified boundary

The first milestone establishes the scalar recurrence, the exact logarithmic
horizon in `main explicit horizon`, and the event-to-probability bridge as
*axiom-free generic theorems*.  It is deliberately conditional only at the
boundary where the manuscript still needs model-specific
analytic/probabilistic work.  The formal statement records the required
`good` event, its probability lower bound, positive target/rate, and the
one-step GD contraction.  Lean derives the terminal scalar inequality from
the displayed horizon.  A separate uniform-horizon certificate records the
last `M_T` bound needed for the headline result.

The concrete model now supplies an exact pointwise parameter derivative and
the source ceiling/index bookkeeping.  The remaining gradient step is not a
new analytic conjecture: it is the explicit compact-domination and
integral-coordinate calculation demanded by Mathlib's standard
differentiate-under-the-integral theorem.  The high-probability shell,
operator, and stopped-trajectory estimates remain the genuinely large
analytic component.

This is stronger documentation than an informal ``remaining work'' note:
the final theorem can only be obtained by constructing those exact fields.

On the full-entry factorial hidden analytic good event, the uniform hidden
source-Taylor error now propagates through the literal finite outer affine
phase with exactly the finite `r W` factor.  This is the economical direct
finite-sum route: no auxiliary operator layer or independent outer-tail event
is introduced.  The next nonlinear step is a sine-Lipschitz transfer from
that candidate phase; it still does not turn the sine of a polynomial into a
finite polynomial, so the outer analytic approximation and field-level
closure remain genuine obligations.

That sine-Lipschitz transfer is now compiled, using Mathlib's
`Real.abs_sin_sub_sin_le` directly.  It gives a sourcewise outer-feature tail
against the sine of the finite hidden-Taylor phase candidate, with no new
probability loss.  This is a useful nonlinear propagation step but not a
polynomial approximation: the remaining outer analytic Taylor/field route
cannot be omitted.

The matching outer-weight cosine response is now also transferred directly:
the entry outer-weight cap multiplies Mathlib's cosine-Lipschitz phase error.
This supplies a concrete pointwise response-column comparison for the
tangent field, while carefully retaining the separate missing step from the
cosine of a hidden-polynomial phase to a finite outer approximation.

The same full-entry factorial hidden-analytic event now has a single explicit
initialization-time lower bound: the finite-coordinate Gaussian failure
budget plus the summable factorial Cauchy derivative tail.  This is only a
union/intersection calculation and assumes no independence.  The genuine
remaining probability work is to choose dimension-dependent thresholds that
make that bound adequate and then establish a stopped-path analogue.

On the target side, centering a target against the constant direction now
gives an exact diagonal two-coordinate normalized-`L²` Gram matrix and an
explicit inverse action when the centered energy is nonzero.  It is an
economical finite-dimensional coordinate interface for a later parametrix;
it does not identify that Gram matrix with the MMNN population covariance,
prove an energy lower bound, or establish an empirical ridge.

The analytic-tail branch now has an actual full-entry closure for one outer
sine feature.  A radius-two source circle maps inside the radius-seven
complex input disk; the existing complex hidden and outer envelopes then give
the explicit bound `exp (pi + r W (H + n H exp 7))`, and Mathlib's Cauchy
bridge yields a geometric `H^10` Taylor tail with ratio `1/2`.  This removes
the missing *existence* of an outer analytic tail, but its amplitude is far
too coarse to settle the manuscript's economical degree/rate or the field
aggregation; those remain separate, quantified obligations.

The same shared phase disk bound now supplies the actual cosine--outer-weight
response Cauchy tail as well.  Thus both output and response columns have a
radius-two, factor-`1/2` full-entry analytic tail, without duplicating the
hidden-disk proof.  The next analytic module should aggregate these finite
columnwise bounds into the tangent field and expose exactly how the coarse
amplitudes determine the required Taylor degree.

That finite column aggregation is now complete: the standardized output and
response direct-Taylor remainders form one explicit Hilbert--Schmidt `H^10`
envelope with Cauchy ratio `1/2`.  This closes the analytic-tail assembly
itself.  The economic unresolved question is now quantitative: make the
degree dominate the displayed coarse amplitude and transport the resulting
field tail through the target compression/ridge argument.

The field-to-`L²` representation step is now exact as well: every concrete
direct-Taylor `L²` remainder is the zero derivative component of its compiled
smooth-core jet, including the source normalization.  Consequently the
remaining analytic compression problem is a finite operator/projection rate,
not an ambiguity between the pointwise, `H^10`, and Hilbert-field models.

Finite Cauchy--Schwarz now converts the exact direct-compression column
identity into a squared Hilbert--Schmidt error bound: Euclidean input energy
times the sum of the standardized concrete `L²` column errors.  This is the
right economical interface for the compiled Cauchy field.  The next step is
substitution of that field envelope, followed by degree/projection-rate
calibration; neither is being hidden in this finite inequality.

The first substitution is now compiled without changing environments: the
same finite compression error is bounded by Euclidean input energy times the
squared standardized smooth-core `H^10` jet Hilbert--Schmidt norm at the
canonical non-amplitude environment lift.  This is deliberately the
smallest valid bridge from the concrete `L²` columns to the analytic field.
It does not assert that the lift satisfies full entry, nor identify its jets
with those of an arbitrary initialized sample; that invariance transfer and
the ensuing degree/rate calibration are the next distinct work.

Two small independent interfaces further reduce bookkeeping without
pretending to close analytic or dynamical gaps.  The centered target has an
explicit normalized continuous coordinate functional (zero on constants and
one on the centered target under nonzero energy), ready for a genuine
covariance comparison.  Separately, a supplied factorial-series upper bound
now gives the full-entry hidden-analytic event an exact exponential-form
lower bound.  It remains conditional on the tail comparison and makes no
independence or dimension-dependent threshold assertion.

The target coordinate layer now also reconstructs the actual target exactly:
its `L²` space is the span of the constant and centered target, and the
centered Riesz functional reads off the second coordinate.  In parallel, the
actual factorial Cauchy summand has an honest exponential comparison whenever
its exact normalized exponent has a stated lower bound.  This exposes the
real remaining probability work: a uniform finite-prefix/factorial-growth
estimate or a different summable schedule, rather than an invalid inference
from eventual geometric decay.

The analytic and finite-compression branches now meet at the right semantic
level.  Direct Taylor remainders use only fixed data and hidden
bias/weight coordinates, so the raw initialization and canonical
non-amplitude lift have literally equal remainder functions, H10 jets, and
finite Hilbert--Schmidt norm.  The next theorem can therefore substitute the
raw full-entry Cauchy field envelope into the lifted compression inequality
without assuming that the lift itself is a full-entry sample.

That substitution is now compiled.  On literal full entry, the exact source
direct-Taylor compression error is at most Euclidean amplitude energy times
the squared finite complex-Cauchy H10 Hilbert--Schmidt envelope.  Thus the
missing analytic tail is no longer a representation or field-assembly gap;
the remaining analytic question is whether a concrete degree and threshold
choice makes this displayed envelope small enough for the source theorem.

The resulting finite quantities are now in their economical normal forms.
The Cauchy field is exactly the square root of `n` output-column energy plus
`r n` response-column energy; the target's centered two-coordinate synthesis
has the corresponding weighted Pythagorean identity.  On the probability
side, any explicit summable per-order exponential majorant composes directly
with the finite full-entry budget.  These reductions identify the unproved
work precisely: construct a useful majorant and degree schedule, then prove
the actual population/empirical ridge and stopped-trajectory conditions.

The direct compression is now an actual continuous Euclidean operator, not
only a raw-coordinate formula.  Its full-entry operator norm is bounded by
the same finite Cauchy envelope as every fixed vector.  Moreover both output
and response envelopes factor exactly as `(1/2)^(M+1)` times an explicit
finite derivative/factorial expression.  This is the right economical
input for a degree calibration; no logarithmic choice is asserted until the
remaining expression and threshold dependence are controlled.

The factorization and spectral handoff are now complete at finite level.  The
whole Hilbert--Schmidt envelope factors as `(1/2)^(M+1)` times one explicit
residual, and the source operator on the direct-Taylor null projection is
bounded by that envelope on full entry.  On the target side the relevant
space is literally represented by two centered coordinates and has rank at
most two.  The proof still needs a quantitative residual/degree estimate and
the genuinely new covariance and stopped-dynamics arguments.

The same factor is now attached directly to the Euclidean source-error
operator.  Hence any later residual estimate and numerical degree schedule
can plug into one exact operator inequality, without repeating coordinate or
projection arguments.  The missing work is exactly the residual estimate and
the subsequent covariance/stopped-trajectory theorem, not an operator-model
conversion.

The direct null sector has the same factored operator bound.  On the target
side, the centered Riesz coordinate of any `L²` field is bounded by its norm
at the reciprocal centered-energy scale.  These exact inequalities are the
right inputs to a covariance/ridge comparison, but they do not supply that
comparison or the missing residual/degree estimate.

The degree choice is now isolated as one transparent scalar certificate:
`10 <= M` and the explicit product of `(1/2)^(M+1)` with the residual field
is at most the desired tolerance.  This single certificate yields both the
full direct-error and direct-null operator estimates on full entry.  Thus a
future quantitative argument need only establish this scalar condition; it
cannot be confused with an already-proved covariance or GD condition.

The geometric part of that certificate is now monotone: increasing `M`
decreases `(1/2)^(M+1)`, and any degree inequality continues to hold at a
larger degree if an independently proved residual bound is uniform there.
This does not turn the residual into a uniform quantity; proving precisely
that analytic estimate is still the next missing tail step.

The residual itself is now reduced to elementary component data.  For each
of the eleven derivative orders, the displayed factorial ratio is a
descending factorial bounded by the corresponding power of `M + 1`; the
response amplitude is exactly the outer-weight scale times the output
amplitude; and component residual bounds lift monotonically to the complete
Hilbert--Schmidt residual.  The remaining analytic task is now a concrete
polynomial envelope for those two components and a threshold/degree choice,
not a hidden finite-sum or factorial identity.

The concrete component envelope is now proved.  At every derivative order
through ten and every `M >= 10`, each residual component is at most its
actual complex Cauchy amplitude times
`|sqrt(n)^(-1)| sqrt(11) (M+1)^11`; the output/response square-root
aggregation factors exactly by `sqrt(n)`.  Thus the remaining tail work is
strictly the final substitution/cancellation and its threshold-aware degree
calibration, not a missing derivative or finite-sum estimate.

Those component estimates are now substituted into the literal full
Hilbert--Schmidt residual.  The result is exactly `sqrt(n) sqrt(U^2+r V^2)`
with the displayed explicit output and response polynomial envelopes.  The
remaining simplifications are scalar source-normalization cancellation and
the known response/output amplitude relation; only after them can a concrete
threshold-dependent degree schedule be assessed.

Those scalar simplifications are now compiled.  For nonzero width the source
normalization cancels `sqrt(n)` exactly, any common nonnegative component
factor exits the square root, and the response amplitude is exactly `W`
times the output amplitude.  What remains is the one explicit polynomial
residual envelope containing `sqrt(1 + r W^2)`, followed by a genuinely
quantitative threshold/degree selection.

That residual envelope is now proved: for `n != 0`, `M >= 10`, and
nonnegative `W`, the full source-normalized residual is bounded by
`sqrt(11) A_out (M+1)^11 sqrt(1+r W^2)`.  Hence the missing analytic tail is
now an explicit scalar product of this polynomial term and the previously
compiled `(1/2)^(M+1)` factor.  The only analytic task left on this branch is
to choose thresholds and a degree making that scalar product sufficiently
small for the source theorem.

That product now bounds actual operators, not just a residual envelope: on
full entry it controls both the Euclidean direct-compression error and the
source restricted to the direct-Taylor null sector.  Thus the missing
analytic tail is fully formalized as
`2^{-(M+1)} sqrt(11) A_out (M+1)^11 sqrt(1+rW^2)`.  What remains is an honest
threshold-aware scalar degree calibration, then the entirely separate
covariance/ridge and stopped-trajectory arguments.

For fixed finite parameters and every positive tolerance, a degree satisfying
this explicit full-entry certificate now exists by Mathlib's standard fact
that a fixed polynomial times a geometric sequence tends to zero.  This is
only a nonquantitative inhabitation result.  In particular, it neither proves
the manuscript's logarithmic degree scale nor repairs the exponentially coarse
full-entry amplitude identified below.

The scalar calibration is now explicit as well.  The strictly positive
full-entry amplitude is inserted into the existing logarithmic
geometric-times-polynomial degree lemma, yielding a parameter-only degree at
every positive tolerance.  Its certificate feeds the actual Euclidean
direct-Taylor error and direct-Taylor null-sector operator bounds, rather
than merely producing an existential degree.  Because that degree still uses
the coarse full-entry amplitude, this is not a proof of the manuscript's
`O(log n)` schedule or its high-probability analytic-tail claim.

### Analytic-tail rate audit

The preceding statement closes the *deterministic full-entry implication*,
not the rate required by the manuscript.  Here
`A_out = exp (pi + r W (H + n H exp 7))` comes from taking absolute values in
both finite sums before bounding the complex sine.  For the usual
probability-useful coordinate scales (outer entries of order
`sqrt(log n / r)` and hidden entries of order `sqrt(log n / n)`), this
envelope already has an exponent growing like a positive power of `n`.
Accordingly, the displayed scalar certificate can require a degree much
larger than `O(log n)`.  This is a limitation of this certificate, not a
lower bound on the actual Taylor error.

The economical repair is therefore not to optimize the polynomial
`(M + 1)^11`.  It is to prove a high-probability complex analytic event at
row/field level *before* replacing Gaussian sums by coordinatewise absolute
values: first a simultaneous hidden complex-disk bound, then the conditional
outer-row Gaussian bound, and only then finite output/response assembly.
The existing generic Cauchy and direct-Taylor modules can consume precisely
such an event.  The first deterministic refinement is now compiled: the
radius-seven hidden envelope retains each literal hidden-row `l¹` sum, and
the outer phase retains its literal weighted outer-row sum.  This is the
right interface for a probabilistic row/field event, but is not yet that
event: it supplies neither a Gaussian probability bound for those sums nor a
response/field aggregation.  The eventual probability theorem must exploit
the Gaussian law rather than the full-entry coordinate maxima.  No
`M = O(log n)` schedule is claimed until that new event and its failure budget
are proved.

The deterministic rowwise endpoint is now field-ready: the actual output
circle amplitude, the actual outer-weight cosine response amplitude, and a
heterogeneous finite Hilbert--Schmidt sum can all retain separate output-row
and response-row bounds.  This removes the last forced common-amplitude
substitution before a probabilistic complex-field estimate.  The missing
step is still genuinely probabilistic: establish simultaneous useful row
amplitudes from the conditional Gaussian laws and insert them into this
finite aggregation.

The rowwise aggregate now also bounds the actual source direct-Taylor
compression error after the exact raw-to-environment lift.  Its right-hand
side is precisely Euclidean amplitude energy times the separate output and
response row sums.  Thus no additional representation or operator conversion
is needed before a probabilistic row-amplitude theorem; only the quantitative
row event and its degree calibration remain on this analytic branch.

One conditional-law interface now isolates the outer-row probability step
without assuming deterministic coefficients.  A coefficient vector may be a
measurable function of the complete complementary outer-row environment; the
formal kernel is the corresponding Gaussian row law pushed through that
linear functional, and its pointwise two-sided tail uses the literal
environment-evaluated variance proxy.  This is the economical interface for
the prospective hidden analytic field.  It does **not** establish that the
prospective coefficient field is measurable, complement-measurable, or
adapted along gradient descent; those are separate obligations and no
adaptive conclusion is drawn here.

For a deterministic coefficient vector, the corresponding finite union over
all `n` initialized outer-weight rows is also compiled, with the literal
finite row sum multiplying the unchanged one-row Gaussian tail.  This is a
useful bookkeeping endpoint for fixed coefficient tests, but it cannot by
itself replace the conditional parametric interface: a hidden-field
coefficient vector is random and its complement-measurability must first be
proved.

That complement-measurability has now been proved for the actual hidden
coordinate vector at one fixed real source point: removing outer-weight row
`k` leaves every hidden bias, hidden weight, and fixed sine coordinate needed
to reconstruct its coefficients.  Consequently the literal scalar
`sum_i hidden_i(x) * outerWeight_{k,i}` has the displayed conditional law and
pointwise variance-proxy tail.  This is a concrete use of the parametric
interface, but remains one row and one real point; uniform source, complex
circle, outer bias/sine, unconditional integration, and all-row steps are
still open.

The formal conditional-to-unconditional integration step is now generic as
well: any uniform extended-nonnegative-real tail cap for a measurable
parametric outer-row kernel transports to the literal initialized row
functional.  Hence the remaining probability input for the fixed-source
application is exactly a uniform variance/tail cap for its random hidden
coefficient field, rather than a missing conditional-law or integration
argument.  The resulting fixed-source, one-row unconditional tail has now
been stated with precisely that cap as its sole hypothesis, so this handoff
does not need to be rebuilt when the analytic field estimate is available.

The variance comparison needed to instantiate such a cap is now isolated:
a strictly positive pointwise proxy bounded by `v` gives the uniform kernel
tail with denominator `2v`.  The zero-proxy case is intentionally not folded
into the reciprocal-denominator argument.  Thus a future field bound must
either retain positivity or dispatch the degenerate rows separately.

The deterministic outer-row input for that comparison is also compiled: an
`l-infinity` coefficient bound `|a_i| ≤ H` yields the exact coarse proxy cap
`H^2 / 3` when the hidden width is nonzero.  This is directly composable with
the fixed-source hidden-coordinate kernel, but it is not yet a simultaneous
bound on those random coefficients.

The first missing hidden input has also been separated from the old full-entry
bound.  At Taylor order zero, a hidden coordinate is exactly one Gaussian
hidden bias plus a finite Gaussian hidden-weight row.  Lean now proves its
exact variance proxy
`trainableVariance n * (1 + sum_j sin(phase_j - frequency_j)^2)`, hence the
one-row bound `((n : ℝ) + 1) * trainableVariance n` and its two-sided tail.
This replaces the deterministic magnitude `((n : ℝ) + 1) H` as the correct
probabilistic starting point.  Conditional transport at order zero is now
also compiled: the uniform fixed block is integrated out, and a union at
half the threshold with the independent hidden bias gives an unconditional
one-hidden-row tail.  This deliberately uses a simple two-term bound rather
than an unproved joint Gaussian assertion.  The literal finite union over
all hidden rows is now compiled as well, including the explicit calibration
`sqrt((8/3) log(4r/delta))` with failure at most `delta` (and a separate
large-`delta` probability-one branch).  It is still only the zeroth order:
all positive orders, complex-circle control, a rate-calibrated *all-order*
simultaneous event, and outer propagation remain separate and are not being
inferred from this finite initialization statement.

For the positive-order branch, the factorial-Cauchy normalized Gaussian
exponent now has the dimension-free lower bound `3/512` at every order.  This
rules out an exponential-in-degree `16^M` calibration loss and leaves a
finite row/order union with only a logarithmic amplitude scale.  That actual
finite failure-budget theorem is now compiled for every nonempty finite set
of positive orders, including the large-`delta` probability-one branch.  Its
combination with the separately calibrated zeroth-order event is now compiled
as a literal two-event union with the two budgets added.  The all-order
extension and complex-circle control remain separate; no such conclusion
follows from this finite calibration alone.

The numerical scale is now fixed explicitly as
`sqrt((512/3) log(2 r s / delta))` for `r` rows and `s` selected positive
orders, and Lean proves that the resulting factorial-Cauchy threshold has
the required normalized exponent.  The corresponding selected-order finite
union event and its failure bound are compiled; this remains distinct from an
all-order or continuum event.

The positive-order fixed-source statement now holds at every deterministic
`t ∈ [0,1]`, not just at the Taylor origin.  The derivative is identified
exactly as a hidden-weight-row Gaussian functional with its phase-shifted
coefficient vector, and its variance is bounded by `4^m / 3` on the
unit-frequency support.  Consequently its two-sided tail has exactly the
same denominator as the origin tail.  This is pointwise only: it does not
form a source net, a complex circle event, or an outer-layer estimate.

Two small interfaces make the remaining continuum obligation explicit.  A
finite source grid costs precisely the finite sum of its pointwise labelled
failure probabilities.  Separately, a mesh whose nodes have an order-`m`
bound controls every `x ∈ [0,1]` up to
`delta * sum_j |hiddenWeight i j| * |2 innerFrequency j|^(m+1)`, by the
existing adjacent-derivative envelope.  Thus a finite set of calibrated
origin jets cannot by itself prove the uniform Taylor-remainder hypothesis:
one must additionally construct a useful probabilistic row-modulus event
and choose/count a concrete mesh.  The currently available row-max bound can
supply that modulus deterministically, but is the known rate-uneconomical
route; no logarithmic-degree conclusion is inferred from these interfaces.

The fixed-point tail is now also transported through the randomized uniform
fixed block.  For every deterministic `t ∈ [0,1]`, one positive hidden
derivative is represented by a measurable phase-shifted row functional; its
conditional kernel has the `4^m / 3` tail on unit-frequency support, and the
support is then integrated out.  Thus the actual initialized derivative has
the corresponding unconditional one-row, one-point tail.  A separate
fixed-block finite-grid theorem charges the literal sum over grid sites,
hidden rows, and selected positive orders.  The combined *random-fixed-block*
finite-grid event has not yet been packaged, and neither theorem controls the
intervening source points.

For the mesh modulus itself, Cauchy--Schwarz now replaces the forced hidden
row `l¹` expression by the product of hidden-row and frequency `l²` energies.
The missing row-energy tail has an economical finite-dimensional resolution:
if `sum_j hiddenWeight(i,j)^2 ≥ tau`, some coordinate has magnitude at least
`sqrt(tau / n)`.  Reusing the existing one-coordinate Gaussian tail therefore
gives, for positive width and `tau ≥ 0`, the compiled bound
`P(tau ≤ sum_j hiddenWeight(i,j)^2) ≤ 2 n exp(-3 tau / 2)`.  No chi-square MGF
library is needed, and the exponent has the natural linear dependence on
`tau` (the only loss is the literal finite prefactor `n`).

On the unit-frequency event the same `l²` interface now gives the deterministic
mesh modulus
`sqrt(tau) * sqrt(n * 4^(m + 1))` from that row-energy cap.  The finite union
over all hidden rows is now compiled with probability at most
`2 * r * n * exp (-(3 * tau / 2))`.  Its union with the actual source-grid
derivative event has the literal sum of the two ENNReal budgets, and their
joint complement now yields the actual initialized uniform real-interval
derivative envelope.  Thus no coordinate maximum is needed for this real
finite-event closure.  What remains is a concrete source mesh and cardinality
calibration together with the selected-order/node budgets; this does not yet
give a complex disk or outer-layer event.  The exact Markov fallback
`1 / (3 tau)` is retained only for coarse integrability bookkeeping.

The previously abstract real source mesh is now concrete.  For every positive
integer `N`, the finite set `{0, 1/N, ..., N/N}` has exactly `N + 1` sites in
`[0,1]` and covers that interval at radius `1/N`.  Substitution gives the
literal bad-event budget
`(N + 1) * r * sum_{m in orders} nodeTail(m) +
  2 * r * n * exp (-(3 * tau / 2))` and, off that single event on the
almost-sure unit-frequency support, the uniform order-`m` derivative bound
with interpolation term `sqrt(tau) * sqrt(n * 4^(m+1)) / N`.  This seals mesh
existence and cardinality, but not a rate-compatible choice of `N`, node
threshold, energy threshold, or orders.

This real closure is now packaged as a named initialization good event: the
almost-sure unit-frequency support intersected with the complement of the
concrete mesh/energy bad event.  Its real probability is at least one minus
the exact finite ledger, and membership supplies the displayed derivative
bound uniformly over the entire source interval.  Thus the remaining issue is
calibration of that explicit ledger and envelope, rather than an omitted
finite-event or support-to-probability step.

The random-fixed-block finite grid is now packaged as well.  Its literal
ENNReal failure sum runs over deterministic sites, hidden rows, and selected
positive orders, and each summand is the unconditional fixed-point Gaussian
tail.  The deterministic mesh-good event consumes the complement of the
fixed-block grid tail plus a separately supplied row-modulus bound, yielding
the uniform real-interval derivative envelope.  This precisely joins the
probabilistic finite-site and analytic interpolation interfaces, but its
modulus budget remains uncalibrated at the required rate; neither a complex
disk nor an outer response conclusion follows.

The analogous complex hidden fixed-point interface is now compiled.  On a
bounded complex disk, the existing real and imaginary variance-proxy bounds
are inserted into the centered hidden-coordinate tail, giving the common
explicit bound
`4 exp(-(eps/2)^2 / (2 (exp(2 Ω R)/3)))`.  A literal finite union over
deterministic complex sites and hidden rows is also available, retaining the
exact per-site real/imaginary proxies when desired.  These are fixed-block
statements only and do not include the hidden bias; they are not a complex
circle or disk supremum.

The centered one-point complex tail is now transported through the randomized
uniform fixed block as well.  Its measurable conditional kernel freezes the
uniform frequencies, applies the preceding disk-proxy bound on the
almost-sure unit-frequency event, and integrates that event out.  Hence the
actual initialized centered coordinate has the same unconditional one-site
tail.  This still omits the hidden bias, a finite complex net, a disk
supremum, and every outer-layer estimate.

A deterministic complex mesh bridge now states the missing analytic step
exactly: a genuine disk-covering hypothesis, per-inner-feature complex
moduli `L_j`, and the weighted row modulus `sum_j |w_ij| L_j` transfer node
bounds to all covered points.  The bridge intentionally leaves the choice of
`L_j`, the row-modulus probability event, and mesh cardinality to the future
complex-field proof.  It supplies no stochastic supremum, outer response,
or Cauchy/Taylor degree conclusion by itself.

The inner sine modulus is now specialized economically on a radius-`R` disk:
for `|omega_j| <= Omega`,
`|sin(omega_j zeta + beta_j) - sin(omega_j xi + beta_j)|` is at most
`Omega * exp (Omega * R) * |zeta - xi|`.  Substitution into the preceding
bridge yields the corresponding centered hidden-coordinate mesh envelope
with weighted row constant
`sum_j |hiddenWeight(i,j)| * (Omega * exp (Omega * R))`.  This is a purely
deterministic disk-cover statement: the hidden bias, a finite disk cover and
its cardinality, a useful row-modulus tail, and all outer propagation remain
open.

The same complex transfer now has an `l²` row-energy specialization:
the mesh interpolation term is at most
`sqrt(tau) * sqrt(n) * (Omega * exp (Omega * R)) * delta` under a
row squared-energy cap.  It reuses the real all-row energy event rather than
paying a coordinatewise or `l¹` maximum.  This improves the deterministic
complex handoff only; the unproved disk net and stochastic node/bias/outer
closures remain exactly as above.

The finite real mesh ledger now has an explicit scalar calibration.  For a
nonempty selected set of orders bounded by `M`, the common node threshold
`sqrt((2 * 4^M / 3) * log(4 (N + 1) r |orders| / delta))` makes every
node-row-order tail consume at most its equal share of `delta / 2`; the
independent all-row-energy threshold `(2 / 3) log(4 r n / delta)` makes its
tail exactly `delta / 2`.  Lean proves that the resulting *real* finite
ledger is at most `delta`, subject to the displayed positivity and logarithm
side conditions.  This deliberately does not assert an all-order or
rate-compatible selection of `M`, `N`, and `delta`, and it has not yet been
rewritten through the named good event's `ENNReal` budget.

The complex continuum branch now has a genuine same-disk finite geometry and
an actual initialization event.  The signed lattice filtered to the
radius-`R` disk has at most `4 (N + 1)^2` nodes, retains every node in that
disk, and covers it at radius `2 R / N`.  The lattice-node event is a literal
finite union over those nodes and hidden rows, combined with the existing
all-row `l²` energy event; its failure bound is exactly the corresponding
finite Gaussian node sum plus `2 r n exp(-3 tau / 2)`.  Off that single
actual event, the centred hidden coordinate is uniformly bounded on the disk
by the lattice node bound plus
`sqrt(tau) sqrt(n) Omega exp(Omega R) (2 R / N)`.  The raw finite sum is
retained rather than prematurely compressed by the cardinality bound.  This
is still a centred-hidden-coordinate result: hidden biases, a useful
dimension-dependent complex threshold, outer propagation, and the
all-order analytic rate remain open.

Both finite ledgers are now connected to their actual named good events.  On
the real branch, the `ENNReal` failure ledger converts exactly to the
calibrated real expression, so the existing interval event has probability at
least `1 - delta` under the finite-positive-order, cutoff, and strict
node-threshold hypotheses.  On the complex branch, the almost-sure
unit-frequency support is intersected with the complement of the explicit
disk-lattice/row-energy event, again with probability at least one minus its
literal `ENNReal` ledger; on that event it yields the stated *centred* hidden
disk envelope.  The complex node sum is also separately compressed to
`4 (N + 1)^2 r` times its common one-node tail, retaining the exact energy
term.  These are finite-event closures only: they do not give an all-order
complex analytic tail, include hidden biases, or supply an outer response.

The complex *centred* disk event now also has a logarithmic threshold
calibration after cardinality compression.  With
`K = 4 (N + 1)^2 r`, its node threshold is
`sqrt((8 / 3) exp(2 R) log(8 K / delta))` and its energy threshold is
`(2 / 3) log(4 r n / delta)`.  Lean verifies the exact real ledger is at
most `delta`, and transports this through the named `ENNReal` ledger to give
the centred event real probability at least `1 - delta`.  The disk dependence
`exp(2 R) / 3` is retained in the proof and has not been absorbed into a
fictional universal constant.

The hidden bias has now been restored separately.  A finite all-row bias
event costs exactly `2 r exp(-b^2 / (2 trainableVariance n))`; its complement
is intersected with the centred disk event.  On the resulting event Lean
proves a uniform bound for the actual `complexHiddenCoordinate`, equal to the
centred disk envelope plus `b`, and its failure budget is the centred ledger
plus that explicit bias tail.  Thus the previous complex result is no longer
merely centred, although allocating this additional bias term within a final
all-order budget and controlling the outer rows/field remain open.

The full hidden disk event itself is now calibrated at one total failure
budget.  The centred disk thresholds are evaluated at `delta / 2`, while the
all-hidden-bias threshold is
`sqrt(2 trainableVariance(n) log(4 r / delta))`; the two finite tails are
each at most `delta / 2`.  Under the explicit log side conditions, the actual
full-hidden event therefore has real probability at least `1 - delta` and a
uniform complex hidden-coordinate disk envelope.  This closes the hidden
complex-disk event, not the outer analytic event.

The deterministic and Gaussian outer interfaces now consume that event
without reverting to a coordinate maximum.  Given external bounds for one
outer bias and the corresponding outer-row `l¹` norm, the full hidden disk
envelope propagates to the complex outer phase, outer sine, and one
cosine--outer-weight response column on the same disk.  Separately, for a
deterministic complex coefficient vector, Lean proves a one-row complex
outer-weight Gaussian norm tail by splitting real and imaginary parts at
half the threshold and retaining their two exact variance proxies.  What is
still missing is the essential adaptation step: the complex hidden field
must be made complement-measurable and assigned a useful simultaneous
variance envelope before that row tail can be conditioned, unioned, and used
for the outer analytic field.

The complex conditional-law machinery is now available at the right
abstraction boundary.  A measurable complex coefficient map on a
complementary outer-row environment has an explicit complex conditional
kernel and a pointwise `epsilon / 2` real/imaginary norm-tail bound; a
deterministic family of such coefficient vectors also has the literal finite
union over all output rows.  Moreover, at one fixed complex point the actual
hidden-coordinate vector has been reconstructed from that complementary
environment and proved measurable, reusing the existing environment accessors
rather than duplicating them.  The next step is narrowly identified: apply
the generic kernel to this actual coefficient vector, then prove a uniform
complex-disk variance envelope before any finite mesh union.  No adaptive,
unconditional, or uniform complex-field tail has been claimed here.

That fixed-point specialization is now compiled as well: for every fixed
complex `zeta`, the literal sum of one initialized outer-weight row against
the actual complex hidden-coordinate vector has the stated conditional
distribution given the complementary row environment, and its conditional
complex norm tail is the `epsilon / 2` union of the two exact
environment-evaluated real/imaginary variance proxies.  This is a genuine
complex counterpart of the prior fixed-real-source conditional statement.
It remains pointwise and conditional: integrating a useful uniform proxy,
covering a complex disk, handling outer sine/response assembly, and all
adaptive GD uses are separate obligations.

The full generic tail ladder is now compiled.  If a complementary-environment
complex coefficient vector is bounded coordinatewise in norm by a positive
`H`, each real/imaginary outer-row variance proxy is at most `H^2 / 3` and
the conditional complex norm tail is at most
`4 exp(-(epsilon / 2)^2 / (2 (H^2 / 3)))`.  The proof treats a zero component
proxy correctly by widening its sub-Gaussian MGF to the positive envelope,
rather than substituting into a reciprocal denominator.  A generic
conditional-to-unconditional transport, and its fixed-complex-hidden-point
specialization, then convert any such uniform kernel cap to the literal
initialized outer-row sum.  This still leaves the key realization step:
translate the high-probability full-hidden disk event into a
complementary-environment uniform coefficient bound and make the bound
simultaneous over a disk before using a row or output union.

The fixed-point realization is now closed for one outer row.  There is a
measurable finite-row environment event asserting the uniform coefficient
bound, and membership in the actual full-hidden disk event implies membership
in it with the displayed hidden envelope.  Specializing the conditional kernel
integration lemma to that event gives the literal `FullGood ∩ Tail` event the
zero-safe cap
`4 exp(-(epsilon / 2)^2 / (2 (H^2 / 3)))`, with
`H` the full-hidden envelope.  Lean also converts this ENNReal estimate to a
real lower bound for `FullGood ∩ Tail^c`, subtracting exactly that cap from
the centred disk ledger and the all-hidden-bias tail.  The same closure now
extends over the actual finite complex disk lattice for that row: both the
raw node sum and its mesh-cardinality compression are compiled, followed by
the corresponding real full-hidden ledger.  It has also been unioned over all
output rows, with the exact finite charge
`n * |mesh| * 4 exp(-(epsilon / 2)^2 / (2 (H^2 / 3)))` and its real
full-hidden ledger.  A deterministic lattice-to-disk transfer is now compiled
as well.  The complex inner sine modulus induces a hidden-coordinate modulus,
which induces the exact weighted outer-row modulus.  Thus `FullGood`,
avoidance of the charged all-output lattice event, and the explicit two-layer
bound
`sum_i |outerWeight(k,i)| sum_j |hiddenWeight(i,j)| exp(R) <= M`
give every output row the disk bound `epsilon + M (2 R / N)`.  Crucially, no
unconditional outer-row tail is asserted: every charged event remains inside
`FullGood`.  An economical probability closure for the displayed modulus is
now compiled as well.  Intersecting the preceding event with the complement
of the existing maximum outer-weight-entry tail at threshold `W`, Cauchy--
Schwarz on each already-controlled hidden row gives
`M = r W sqrt(energyBound) sqrt(n) exp(R)`.  Its real ledger subtracts the
literal finite matrix-entry charge
`sum_k sum_i 2 exp(-W^2 / (2 outerWeightVariance(r)))` from the preceding
full-hidden/all-output lower bound; it assumes no independence and makes no
conditional product-tail claim.  This is deliberately a coarse
coordinatewise-outer event, rather than a rate-calibrated row/field Gaussian
estimate.  The probability-one compact support of the fixed block can now be
adjoined at no ledger cost.  Its outer-bias bound `|b_k| <= pi`, together with
the disk pairing bound `D`, yields on the same event the simultaneous phase,
sine, and response-column bounds `pi + D`, `exp(pi + D)`, and
`W exp(pi + D)`, respectively.  These are individual-column disk envelopes,
not an output-amplitude-weighted field sum or a Cauchy/Taylor rate.  Useful
threshold/degree calibration and every adaptive or stopped-trajectory
estimate remain open; no disk-uniform outer-field or main-theorem assertion
has been inferred.

The outer-coordinate maximum can now be avoided in the deterministic disk
modulus.  A finite coordinate union proves the simultaneous outer-row-energy
tail `2 n r exp(-3 sigma / 2)`, and two Cauchy--Schwarz steps combine it with
the existing hidden-row energy cap.  On the resulting event the two-layer
modulus is
`sqrt(sigma) sqrt(r) sqrt(energyBound) sqrt(n) exp(R)`, replacing the
previous `r W` factor; the exact real ledger appends only that row-energy
charge.  This is a valid finite-union refinement, not a chi-square theorem,
sharp simultaneous outer-row concentration, conditional row-field control,
or a calibrated analytic tail.

Its scalar finite-union charge is now calibrated as well: at
`(2/3) log(4 n r / delta)`, it is exactly `delta / 2` (with the explicit
nonnegative-threshold domain condition).  This is reusable probability
ledger algebra, not an assertion that this threshold is compatible with the
mesh, degree, covariance, or stopped-path selections.

That calibrated scalar charge has been substituted into the feature-level
row-energy disk ledger: only the row-energy term becomes `delta / 2`, while
the hidden, lattice, bias, and output charges remain literal.  It is not a
final `1 - delta` result or a mesh/degree compatibility selection.

The row-energy event now reaches the actual outer features rather than
stopping at the pairing.  After adjoining the probability-one compact fixed
support, it gives the complex phase and sine envelope at that same
`sqrt(sigma) sqrt(r)` modulus.  A nonnegative summand of a capped row also
gives the exact response-column coefficient bound `|w_{k i}| <= sqrt(sigma)`,
so the cosine-response disk envelope is `sqrt(sigma)` times the outer
envelope.  The compact-support intersection is almost surely equal to its
row-energy predecessor, so it retains that event's exact finite real
probability ledger without an independence assertion.  This support transfer
alone makes no Cauchy-field, all-order-tail, or training claim.

The row-energy disk envelope now also supplies the radius-two source-circle
premise used by the existing complex Cauchy theorem.  Thus every output and
response column has a geometric `H^10` direct-Taylor tail at amplitudes
`exp(phaseEnvelope)` and `sqrt(sigma) exp(phaseEnvelope)`, respectively.
Their standardized finite Hilbert--Schmidt aggregation is now compiled as
well, and it has been substituted into the actual source direct-Taylor
compression inequality with the exact input-energy factor.  Consequently the
direct error and direct-Taylor null sector have matching row-energy operator
bounds.  The common radius-two geometric factor is now extracted from this
envelope exactly, through reusable finite-sum lemmas shared with the earlier
Cauchy branches; its residual remains explicit.  Quantitative degree
calibration, covariance/ridge comparison, and stopped-path use for this
sharper branch remain unproved.

The sharper residual has now been simplified without losing its row-energy
gain: for nonzero width and `M >= 10`, it is at most
`sqrt(11) A_row (M+1)^11 sqrt(1 + r sigma)`, where `A_row` is the actual
row-energy circle amplitude.  Thus the branch has the same
geometric-times-polynomial scalar shape as the earlier Cauchy route, with
`sqrt(sigma)` rather than a coordinatewise outer-weight scale.  This is only
the analytic residual reduction; it does not yet select a degree or close a
probability, covariance, or stopped-path estimate.

The resulting scalar tail now has a named row-energy degree certificate.  On
the row-energy event it bounds both the Euclidean direct-Taylor error and the
null sector, and the generic geometric-times-polynomial theorem supplies an
existential certificate for each fixed positive tolerance.  This is still a
fixed-parameter existence result—not a logarithmic-width, mesh-compatible,
or probability-rate selection.

The existential witness has now been replaced by its literal scalar schedule:
`10 + ceil(4 log((4^11 11! C_row)/tolerance))`, with
`C_row = sqrt(11) A_row sqrt(1 + r sigma)`.  Under `sigma >= 0` it proves the
same certificate directly.  The word “logarithmic” here is only in that
fixed scalar amplitude; no width-uniform growth bound is claimed.

Instantiating the covariance bridge at this named degree now removes both the
existential degree witness and the residual premise from the fixed-parameter
row-energy covariance approximation.  The remaining covariance obstruction
is therefore precisely the high-sector lower form, not Taylor-tail algebra.

The Cauchy handoff from this event is now compiled as well.  A radius-two
source circle over `[0,1]` maps under `z |-> 2 z - 1` into the (deliberately
loose) radius-seven disk.  Consequently the preceding event gives every
outer-feature column the common circle amplitude
`exp(pi + epsilon + r W sqrt(energyBound) sqrt(n) exp(7) (14 / N))`, and
every response column `W` times that amplitude.  The existing Cauchy
implementation turns both bounds directly into per-column geometric `H^10`
Taylor tails with ratio `1/2`.  This remains a columnwise initialization
closure: an amplitude-weighted finite field, a useful degree schedule, and
all covariance and stopped-path claims remain separate.

The finite field aggregation is now available in the exact standardized
source coordinates used by the compression operator.  The output and all
response `H^10` remainder jets are combined by one finite Hilbert--Schmidt
square-root sum of their radius-two Cauchy envelopes; no additional analytic
or probabilistic estimate is used.  This is still only the field envelope:
substitution into the source compression inequality, quantitative degree
calibration, covariance, and stopped-path conclusions remain separate.

That field envelope is now substituted into the actual source direct-Taylor
compression inequality.  On the radius-seven event, the squared compression
error is at most the Euclidean input energy times the squared explicit
full-hidden Cauchy Hilbert--Schmidt envelope.  This is a deterministic
operator handoff, not a degree choice or a small-error claim; the remaining
analytic step is to simplify and calibrate that scalar envelope before the
separate covariance and trajectory work.

The same event now transfers that estimate to the actual Euclidean error
operator and to the source operator restricted to its direct-Taylor null
sector.  Both operator norms are bounded by the identical full-hidden Cauchy
Hilbert--Schmidt envelope.  This closes the initialization Cauchy-to-operator
handoff, but it neither chooses a degree nor proves that the envelope is
small; quantitative degree calibration, population/empirical ridge control,
and all adaptive stopped-trajectory claims remain open.

For the sharper outer-row-energy branch, the same factored residual has now
been carried one step further: on its literal good event, a displayed
residual inequality controls the Euclidean direct-Taylor error and hence both
the full source map and its output coordinate by their high-sector
approximations within `delta + tau`.  It is a deterministic conditional
bridge, not a degree selection, event probability, or covariance lower-ridge
result.

At the new explicit row-energy degree certificate, that residual premise is
now discharged automatically.  Thus the same literal event directly carries
raw covariance high-sector proximity at the certified tolerance and the
existing finite range-rank budget.  This removes a scalar handoff but still
does not furnish a lower form for the high covariance.

Applying the standard output-Gram perturbation on that same event now gives
the raw initialized covariance a high-sector covariance approximation with
loss `2 (delta + tau) + (delta + tau)^2`, together with the familiar
`(r + 1) (M + 1)` range-rank budget.  This is still conditional on the
displayed row-energy residual inequality; no spectral lower form is inferred.

The corresponding lower-form handoff is now compiled as well: an explicit
lower quadratic form for that row-energy high covariance transfers to the raw
initialized covariance with exactly the same perturbative loss.  The reference
lower form remains a hypothesis, so this isolates rather than resolves the
population/empirical ridge provider.

Finally, that conditional lower-form statement is paired with the exact
feature-level row-energy event ledger: the original finite probability lower
bound and the pointwise raw-covariance conclusion now occur in one theorem.
Both the factored-residual inequality and the high-sector lower form are still
displayed hypotheses, so it is an honest provider interface rather than a
new probability or spectral estimate.

The radius-seven event's probability ledger is now partially calibrated at
the same semantic boundary.  The existing node, hidden-row-energy, and
hidden-bias thresholds are instantiated from one positive failure budget
`delta`; the output-row `epsilon` and outer-entry `W` charges are retained as
their literal finite union-bound terms.  Hence this is an honest initialized
outer-feature event with a calibrated hidden core, not a selection of the
remaining thresholds or a high-probability main-theorem estimate.

Those two remaining finite charges now have named logarithmic thresholds as
well.  The radius-seven output-lattice tail and the outer-weight entry tail
each equal `delta / 2` at their displayed thresholds, so together with the
calibrated hidden core the actual outer-feature event has probability at
least `1 - 2 delta`.  All logarithm-domain and finite-cardinality conditions
remain explicit.  This is a finite initialization ledger, not yet a choice
of `delta`, mesh size, or width exponents compatible with the final theorem.

The radius-seven Cauchy field now has its complete deterministic scalar tail:
the Hilbert--Schmidt envelope factors exactly as `(1/2)^(M+1)` times a
residual, and the residual is at most
`sqrt(11) A_out (M+1)^11 sqrt(1 + r W^2)`, where `A_out` is the already
displayed radius-seven outer-feature amplitude.  This expression bounds both
the Euclidean direct-Taylor error operator and its direct-Taylor null sector.
For fixed scalar parameters it also has a nonquantitative degree witness at
every positive tolerance.  Its generic scalar factor now additionally has
the explicit choice `10 + ceil(4 log((4^11 11! C)/tolerance))`, where `C` is
the positive residual amplitude, obtained by a library exponential-over-
polynomial bound.  This still does not establish the manuscript rate:
choosing the mesh and remaining thresholds so that the residual is compatible
with the probability ledger, and then proving ridge and stopped-path
estimates, remain open.

The mesh dependency in this tail is now exposed rather than absorbed in an
unnamed constant.  A certificate
`r W sqrt(energyBound) sqrt(n) exp(7) (14/N) <= D` replaces the radius-seven
amplitude by `exp(pi + epsilon + D)` in the field, direct error, and null
operator bounds.  It is only a deterministic substitution; choosing an
integer mesh size `N` compatible with the calibrated finite-node probability
cost remains a separate scalar closure.

There is now an explicit deterministic integer choice for that certificate:
take one plus the natural ceiling of
`r W sqrt(energyBound) sqrt(n) exp(7) 14 / D`.  Lean proves this positive
choice satisfies the mesh-resolution inequality for `D > 0` and `W >= 0`.
It resolves only the interpolation denominator; its induced mesh cardinality
has not been reconciled with the probability-budget logarithms.

After that substitution, the direct error and null-sector operators share a
single mesh-resolved degree certificate with amplitude
`exp(pi + epsilon + D)`.  That certificate now has an explicit logarithmic
degree obtained by instantiating the scalar residual schedule, for every
positive tolerance.  It remains a fixed-parameter deterministic selection:
it does not select `N`, relate `D` to the probability thresholds, or prove
the manuscript's width-uniform logarithmic scale.

The probability and deterministic sides are now joined on one literal event.
At the calibrated node, energy, bias, output, and outer-weight thresholds it
has probability at least `1 - 2 delta`; under the separately displayed mesh
and degree certificates, every sample in that event satisfies both source
direct-Taylor operator bounds at the stated tolerance.  This is an exact
high-probability conditional approximation interface, not yet the scalar
selection that would make its conditions rate-compatible.

The direct-Taylor small-singular sector is now controlled by its own named
spectral threshold.  The actual finite source compression contracts the
small-sector orthogonal projection in norm, and hence has operator norm at
most that threshold after composition with that projection.  Together with
the already controlled null-sector tail and active-rank bookkeeping, this is
only finite-dimensional spectral algebra: it supplies neither a high-sector
population covariance estimate nor a shell or dynamics conclusion.

That finite spectral algebra is now available as one exact three-sector
interface: the high, small, and null direct-Taylor projections sum to the
identity; the combined high/small sector has the established polynomial rank
budget; the small sector contracts at its threshold; and the finite
compression annihilates the null sector.  The separate random Cauchy null
tail still needs its initialization event, while lower covariance and all
trajectory estimates remain outside this decomposition.

The decomposition now yields its intended low-rank source-operator bridge.
If the ambient direct-Taylor error has norm at most `delta`, retaining only
the high sector approximates the actual source map in operator norm by
`delta + tau`; the approximation itself has range rank at most
`(r + 1) (M + 1)`.  This is the finite compact-approximation input for a
later covariance argument, but supplies neither that covariance argument nor
an initialization probability estimate on its own.

The calibrated event can now use the canonical ceiling-plus-one mesh directly:
for positive interpolation slack `D`, its chosen mesh supplies the
mesh-resolution premise internally, while preserving the literal `1 - 2
delta` event probability and the two direct-Taylor operator conclusions.
For every `0 < delta <= 1`, nonzero widths and nonemptiness of that canonical
mesh now discharge all five node, energy, bias, output, and outer finite
union-budget inequalities automatically.  This is still not a compatible
width-rate selection of `delta`, mesh cardinality, and degree.

For a deliberately constant-probability specialization, Lean now fixes
`delta = 1/4`: nonzero widths and nonemptiness of the canonical radius-seven
mesh discharge all five node, energy, bias, output, and outer finite-budget
side conditions.  Conditional on the same mesh-resolved degree certificate,
the resulting literal event has probability at least `1/2` and controls both
direct-Taylor operators.  This removes finite ledger bookkeeping only; it
does not prove an asymptotic failure rate or select a degree compatible with
the manuscript exponents.

The remaining degree premise in that constant-probability statement is now
existentially discharged at every fixed positive tolerance.  Thus Lean has a
literal canonical-mesh event of probability at least `1/2` and some degree
with both direct-Taylor operator bounds, for each fixed nonzero width and
positive slack.  That preceding existence witness is deliberately
nonquantitative, so by itself it does not establish a logarithmic degree or
width-uniform tail rate.

That same constant-probability event now has the displayed mesh-resolved
logarithmic degree as a concrete witness: at every positive tolerance its
canonical `delta = 1/4` mesh event has probability at least `1/2` and both
operator bounds at that named degree.  This closes fixed-parameter degree
selection, but neither the half-probability level nor the degree's dependence
on mesh-dependent thresholds is the manuscript's final width-rate closure.

The logarithmic-degree event has also been stated at an arbitrary positive
failure budget: retaining its five displayed finite budget conditions yields
probability at least `1 - 2 delta` and both operator bounds at the canonical
mesh's named degree.  This keeps the general probability/degree interface
reusable; turning it into a width-dependent failure rate remains a separate
scalar calibration.

Those five premises are now discharged in that logarithmic-degree theorem
whenever `0 < delta <= 1`: nonzero widths, positive interpolation slack, and
positive tolerance directly yield the canonical event with probability
`1 - 2 delta` and both source tail bounds.  The remaining issue is not finite
union algebra, but selecting `delta`, `D`, and the resulting mesh-dependent
degree within the manuscript's simultaneous width-rate ledger.

As a concrete width-indexed specialization, setting `delta = 1/n` now gives
the canonical event probability `1 - 2/n` and both operator tail bounds at
the resulting named degree, for every nonzero width.  This is only a
first-order failure rate: it does not select the manuscript's sharper failure
exponent, bound mesh-dependent degree growth, or provide covariance and
trajectory estimates.

The same interface is now parameterized by every natural polynomial exponent:
with `delta = n^(-q)`, nonzero width gives positivity and `delta <= 1`, hence
probability `1 - 2 n^(-q)` and both named-degree tail bounds.  This exposes
the failure exponent cleanly, but still does not prove that a chosen `q` is
compatible with the mesh-dependent degree, ridge, or stopped-path budgets.

On the same inverse-polynomial event, the actual source operator has the
named high-sector approximation with residual `tolerance + tau` and range
rank at most `(r + 1) (M + 1)`.  This is an explicit polynomial-probability
compactness statement, not yet a covariance approximation or a training
certificate.

The current quantified interfaces do not imply an `O(log n)` upper bound for
that named degree.  The scalar slack `D` and tolerance are only constrained
to be positive, while the canonical mesh has no formal upper bound in the
width parameters and its cardinality enters the output threshold.  A genuine
logarithmic-width theorem will need explicit hypotheses controlling `q` and
`r`, a tolerance floor, two-sided slack bounds (in particular an upper bound
on `D` and a lower bound sufficient for polynomial mesh size), and a mesh-
cardinality upper estimate.  Until then, the explicit degree formula is the
correct fixed-parameter conclusion.

At that same general-`delta` degree, the event also carries the high-sector
source approximation: for any positive spectral threshold `tau`, its residual
is at most `tolerance + tau` and its range rank is at most
`(r + 1) (M + 1)`.  This now uses the budget-free `0 < delta <= 1` ledger,
and no covariance lower bound or dynamics claim follows.

Combining that event with the direct-Taylor three-sector calculation now gives
a literal high-probability low-rank source approximation: on the same event,
the actual source map is within `2 tolerance` in operator norm of its named
high-sector approximation, whose range rank is at most `(r + 1) (M + 1)` at
the explicit degree.  This is a fixed-parameter compactness input only; it
does not identify a covariance ridge or control the training trajectory.

The deterministic stopped-path reduction is now uniform in time: a single
post-entry weighted-gradient-energy budget through horizon `N`, together with
the manuscript radius inequality, puts every iterate through `N` in the same
Euclidean/Frobenius ball around the entry point.  Thus that future energy
estimate will yield the required stopping invariant without redoing path
bookkeeping.  The analytic energy bound, ball-uniform Hessian control, and
PL inequality themselves are still not supplied.

Composing that invariant with the existing stopped-ball estimate now bounds
the tangent-kernel diagonal at every post-entry iterate through the horizon,
uniformly in the source input.  This is the exact deterministic input a later
Hessian comparison can reuse; it does not estimate that Hessian or establish
descent on its own.

The same stopped-path budget consequently controls absolute off-diagonal
tangent-kernel values by the same envelope at every iterate.  This is just
the finite positive-semidefinite cross-kernel inequality applied after the
diagonal bound, so it adds no analytic Hessian or adaptive estimate.

The stopped-path kernel envelope now also gives a normalized finite empirical
Gram upper bound: at every certified post-entry iterate, any nonempty finite
sample and coefficient vector has normalized tangent Gram quadratic form at
most the stopped-ball diagonal envelope times its coefficient energy.  This
is an upper finite-matrix consequence of the uniform cross bound, not an
empirical lower spectrum, Hessian bound, or descent estimate.

Three independent finite closures now make the remaining large steps more
specific.  The full-entry Gaussian budget is bounded by its exact charged
coordinate count times a common tail cap; a nonzero positive target Fourier
coefficient supplies the centered Gram parametrix's energy hypothesis; and a
genuine Euclidean/Frobenius stopped ball supplies a uniform tangent-kernel
diagonal envelope.  None substitutes for threshold calibration, the
population/empirical ridge, or the uniform Hessian and descent estimates that
must complete the dynamical certificate.

There is also now a direct deterministic PL handoff: the normalized covariance
quadratic form of the output-amplitude feature block is bounded by the full
normalized tangent quadratic form.  Consequently any population lower bound
for that output covariance at the residual yields the exact
population-gradient PL inequality used by the trajectory certificate.  The
missing population shell/parametrix lower bound and its empirical/stopped-path
comparison are unchanged; this bridge only removes duplicate tangent-energy
algebra from that future proof.

The same normalized output covariance now has the complementary elementary
upper bound `⟪C f,f⟫ <= ||f||²`: every outer sine feature has normalized
`L²` norm at most one, and finite Cauchy--Schwarz averages its correlations.
This supplies a reusable perturbation scale for a future covariance
comparison, but cannot furnish the missing lower ridge estimate.

The output coordinate of the source-normalized Euclidean initial-amplitude
map is now identified exactly with normalized outer-feature synthesis at the
canonical non-amplitude lift.  Its map-adjoint Gram is therefore the actual
normalized output covariance there.  This is the representation bridge by
which a future source low-rank approximation can inform covariance work; it
does not by itself approximate the Gram or prove a lower ridge.

That covariance is also invariant under passing from an actual initialization
sample to the canonical lift of its complementary non-amplitude environment:
the output-feature columns agree pointwise, hence their normalized `L²`
representatives and covariance agree exactly.  Combining this transport with
the preceding source-Gram identity now formally identifies the source
covariance exposed by any raw initialization sample with that sample's
normalized output covariance, without conditioning or probability claims.  A
low-rank approximation of that source map now has the first of those
transports: the normalized output coordinate is contractive from the
Euclidean source-amplitude space to `L²`, by finite Cauchy--Schwarz and the
unit outer-feature bound.  Projecting the existing direct-Taylor high-sector
approximation consequently preserves its operator residual and transports
its rank bound `(r + 1) (M + 1)` to the output map.  A covariance perturbation
estimate and, crucially, a population or empirical lower ridge are still
required before this can address the theorem's covariance provider.

The positive-ridge inverse now has its exact finite-source form.  For every
finite Hilbert-space map `T`, Lean proves
`(T T† + mu I)⁻¹ = mu⁻¹ (I - T (T† T + mu I)⁻¹ T†)` when `mu > 0`; the
initialized normalized output covariance is instantiated as `T T†` for its
actual source-amplitude map.  Thus its ridge resolvent is exactly a finite
source-Gram Woodbury resolvent, including at a raw initialization sample.
The raw-sample interface now also names that covariance shift and proves that
the transported resolvent is its selected positive-ridge inverse, before
identifying it with the same finite-source Woodbury formula.  This makes the
raw covariance available to subsequent conditional arguments without a
definitional detour.
Its elementary quadratic form is also now recorded explicitly: the ridged
raw covariance dominates `mu * ||f||^2`; when `mu > 0` this is precisely the
regularization coercivity used by the inverse interface.  Separately, the
raw high-sector covariance now has a named conditional approximation and
range-rank package, avoiding repeated source-environment substitutions in a
future ridge proof.
Positive regularization now also transports that approximation to the actual
resolvents: both raw and high-sector resolvents have norm at most `mu^-1`,
and their difference is bounded by `mu^-1` times the covariance-Gram loss
times `mu^-1`.  This is the ordinary exact resolvent identity and coercivity,
not an unregularized lower ridge or a proof of `P_low`.
This is algebraic, not the missing identification with the direct-Taylor
analysis Gram, a post-kick covariance comparison, a target lower ridge, or
the manuscript's `P_low` conclusion.

The same source factorization now gives the stronger operator statement that
the raw initialized normalized output covariance has norm at most one at
nonzero width.  It is just the product of the contractive output map and its
adjoint, and will control cross terms when a future low-spectral-residual
argument extends target-space coercivity.  It remains an upper bound only.

The needed operator comparison is now available in a reusable Hilbert-space
form: if an operator of norm at most one is within `epsilon` of another, their
output Grams differ in operator norm by at most `2 epsilon + epsilon²`.  The
proof is the two-term adjoint expansion and Mathlib's norm-preserving adjoint,
so it adds no MMNN-specific analytic assumption.  It does not itself provide
a lower bound for a finite-rank reference Gram; compactness alone cannot
yield that ridge.

That application is now formal: at every nonzero-width raw initialization,
the normalized output covariance is within
`2 (delta + tau) + (delta + tau)²` of the direct-Taylor high-sector output
Gram whenever the existing source error is at most `delta`.  The reference
Gram has range rank at most `(r + 1) (M + 1)`.  This is an exact
finite-rank covariance approximation, but it remains one-sided information:
without a lower spectral estimate for that high-sector Gram on the relevant
target/residual space, it cannot supply the needed PL ridge.

The same conclusion is now carried by the literal canonical initialization
event at every `0 < delta <= 1`: with probability at least `1 - 2 delta`, the
raw initialized output covariance has that high-sector Gram approximation at
the selected mesh-resolved degree and the stated rank bound.  Thus the tail
ledger and covariance approximation are synchronized on one event.  This
still gives no lower spectrum for the random finite-rank Gram, no
width-uniform degree calibration, and no stopped-path comparison.

The exact conditional ridge handoff is now also in place: any lower quadratic
bound `kappa` for that high-sector output Gram transfers to the raw
initialized covariance with loss
`2 (delta + tau) + (delta + tau)²`.  This reuses the generic
operator-perturbation lower-form lemma rather than reproving covariance
algebra.  The high-sector lower bound is still an explicit hypothesis—the
substantial population/empirical parametrix step, not a consequence of the
finite-rank approximation.

This conditional handoff has now been packaged on the same general-delta
event: a uniform eventwise high-sector lower form implies the degraded lower
form for every raw initialized covariance on an event of probability at least
`1 - 2 delta`.  It is the exact interface a future population/empirical
ridge provider must discharge, and it adds neither an unproved lower-spectrum
claim nor a trajectory conclusion.

Specializing that interface to `delta = n^(-q)` gives the same conditional
initialized-covariance lower form at every polynomial inverse-width failure
budget, with probability at least `1 - 2 n^(-q)`.  This exposes the
probability exponent without claiming that the reference lower form or the
mesh-dependent degree has the final manuscript rate.

That comparison now has a deterministic operator-norm stability lemma.  Two
bounded finite `L²` feature families with coordinatewise error at most
`epsilon` have normalized covariance operators within `2 B epsilon`; for
the actual outer sine features this becomes `2 epsilon`, since each feature
has norm at most one.  It is a finite feature-family estimate only: no random
approximation event, population lower ridge, or stopped-path comparison has
yet been supplied.

Conversely, a reference covariance lower quadratic form now transfers across
an operator perturbation with exactly the expected additive loss.  In
particular, coordinatewise outer-feature `L²` error `epsilon` changes a
reference output-covariance ridge to a lower bound with ridge loss
`2 epsilon`.  This is the conditional deterministic bridge a future
population/empirical comparison will use; the reference ridge and the random
feature approximation are still the central missing inputs.

Composing that transfer with the existing output-covariance PL lemma now
gives the actual population-gradient PL inequality at the residual, with
coefficient `n * 2 * (kappa - 2 epsilon)`.  No positivity of the degraded
coefficient is assumed or hidden: establishing a useful positive ridge still
requires the missing population lower bound and a sufficiently small random
feature error.

On the frozen hidden-Taylor side, the amplitude-weighted cosine rows now have
literal normalized-source `L²` representatives.  Their finite-rank energy at
the residual-times-section test is exactly the sum of squared frozen
coefficients, with no extra amplitude square because that convention is already
inside each coefficient.  This supplies the quadratic identity needed before a
compressed-surrogate entry margin can be formulated; it does not prove a
positive energy, a shell event, or a five-score covariance minor.

The same quantity now has its exact probabilistic role in each exposed fiber:
the conditional variance of the frozen normal response is `outerWeightVariance`
times this weighted `L²` energy times the squared normal-projection norm of
the chosen covector.  This joins the compressed surrogate's coefficient-energy
calculation to its independent Gaussian complement without a new covariance
assumption.  A uniform positive energy lower bound and covectors with a
uniform nonzero normal component are still the missing entry-margin inputs.

The same energy now has its complete finite Gram realization: the bilinear
form on any two continuous frozen sections is the literal inner product of
their coefficient rows.  Thus a finite point/chord mesh has exactly the
positive coefficient Gram required by the surrogate argument, without a
second expansion.  In the amplitude coordinates used by the manuscript, the
normalized frozen covariance `R_xi = n^-1 sum_k xi_k^2 c_k tensor c_k` is
also compiled, and at `xi = sqrt(n) A_0` its quadratic form is precisely this
amplitude-weighted energy.  This is an identity, not a concentration bound.

Finally, independent standardized output amplitudes now have the exact
product Laplace transform for every nonnegative weighted sum of squares:
each factor is `(1 + c * weight_k / 3)^(-1/2)`.  It is the reusable scalar
input for the manuscript's truncation/Chernoff treatment of `R_xi`, but that
operator concentration, its recentering error, and the required uniform
fifth-singular/chart margin are not yet formalized.  Moreover the existing
frozen outer environment already contains the amplitudes, so the missing
small-ball provider must expose phases without exposing `xi`; this conditioning
interface cannot be replaced by the present deterministic identities.

The exact non-adaptive amplitude factorization is now compiled at the raw
sample level.  A measurable lift reconstructs every initialization sample
from its complete non-amplitude environment and its physical amplitude vector,
and both physical and standardized amplitude vectors have their unchanged
constant conditional kernels given that environment.  This is the correct
base exposure for amplitude randomness, but it still retains the complete
outer-weight matrix; it does not construct the measurable random
`G_parallel/G_perp` projector split required by the compressed surrogate.

Choosing any nonnegative Laplace parameter now turns that exact product into a
compiled measure-real lower-tail Chernoff bound for one fixed nonnegative
weighted amplitude quadratic form.  This is the correct scalar small-ball
primitive for a future truncation argument, but it is neither an operator
concentration result nor a truncation/recentering estimate or a union over a
chart.

The product bound also now has a quantitative support-floor specialization.
If a specified finite set of amplitude coordinates has weights at least
`lower`, its contribution alone bounds the product by the corresponding
constant factor to the support cardinality, and hence gives the same explicit
scalar Chernoff tail.  A cardinality or upper cap alone is insufficient (all
weights could vanish), and no present theorem supplies this support-floor
certificate uniformly over a covariance chart.

An economical deterministic provider for that support floor is now compiled.
If the total weight is at least `mass`, every coordinate is at most `upper`,
and `m * upper + n * lower < mass`, then at least `m` coordinates have weight
at least `lower`; composing this count with the existing product theorem gives
the corresponding `m`-power Chernoff factor.  This is intentionally only an
energy-and-cap reduction: it proves neither of those deterministic bounds for
the cosine covariance, nor a net, operator concentration, or fifth-minor
margin.

The same reduction is now wired directly to one frozen cosine-covariance
direction: total squared feature-overlap energy, a coordinatewise squared
overlap cap, and the same strict separation produce the explicit `m`-power
tail for `n * <R_xi f, f>`.  Thus a future covariance proof can provide
energy-and-cap estimates instead of a manually selected support.  It is still
one fixed direction and does not prove these estimates, a covering argument,
or any operator lower bound.

For a frozen cosine row, its coordinate cap is no longer an input: its
normalized `L²` norm is at most one by the pointwise cosine bound and the
probability normalization, so Cauchy--Schwarz gives each squared overlap at
most `||f||²`.  Consequently the fixed-direction tail now needs only a total
overlap-energy lower bound and the resulting separation
`m * ||f||² + n * lower < mass`.  The energy lower bound itself, its uniform
version, and all net/operator steps remain open.

That support-floor tail is now transported to a fixed quadratic direction of
the frozen standardized cosine covariance.  Its hypothesis is exactly a
lower floor for the squared cosine-feature overlaps on the named support, so
there is no unspoken spectral claim.  It remains a one-direction estimate and
does not provide the support certificate, a finite net, or an operator bound.

The same bound is now specialized to one fixed `L²` direction of the frozen
standardized cosine covariance: the event for
`n * <R_xi f, f>` is literally the weighted-square event whose weights are
the squared cosine-feature overlaps with `f`.  This supplies the exact
fixed-direction lower tail required before a net or matrix argument, but no
uniform direction, covariance-operator concentration, or fifth-minor margin.

An arbitrary finite external family of such directions can now be unioned
with its literal sum of fixed-direction Chernoff bounds.  This completes the
probability bookkeeping a deterministic finite net will need, but does not
construct a net, establish its covering/Lipschitz property, or control the
covariance outside the supplied family.

That finite-union ledger now also accepts uniform mass-and-cap data across
the supplied directions.  If every direction has the same total overlap
energy lower bound, coordinate cap, and strict separation, its bad event is
bounded by the literal finite sum of the common `m`-power Chernoff factor.
This is the economical route from uniform deterministic overlap estimates to
a net failure budget; no such net or uniform overlap estimates have been
proved.

For an external finite family in the `L²` unit ball, the finite-union theorem
now removes that cap as well.  The common separation simplifies to
`m + n * lower < mass`, and a uniform total overlap-energy lower bound yields
the literal sum of `m`-power tails.  This is the form a normalized finite net
would consume, but the net and the required uniform energy lower bound are
still absent.

The standardized frozen cosine covariance is now compiled as a positive,
self-adjoint finite-rank operator.  Hence the existing nearby-vector lower
form can be used without reproving its quadratic algebra once a finite cover,
net lower margin, and an operator-norm cap are supplied.  Those three inputs
are not produced by positivity and self-adjointness alone.

The standard nearby-vector theorem is now lifted to a finite unit net: a
positive self-adjoint contraction with quadratic form at least `kappa` on the
net has lower form at least `kappa - 2 * delta` on its covered unit sphere.
This exact deterministic cover-to-operator step is compiled, while the
particular net, its covariance margin, and the contraction estimate remain
separate obligations.

The probability and deterministic net ledgers are now connected at the
literal frozen covariance.  Outside the finite bad event at threshold
`n * kappa`, a supplied unit-net cover and contraction bound give
`<R_xi g, g> >= kappa - 2 * delta` for every unit direction.  The finite
tail controls that bad event; constructing the cover, proving the contraction,
and establishing the uniform energy margin needed for a useful tail remain
the unresolved covariance closure.

The missing deterministic norm hypothesis is now made explicit: if every
standardized amplitude obeys `|xi_k| <= B`, then the frozen covariance has
operator norm at most `B^2`, by the existing unit `L²` row bound and the norm
of a rank-one operator.  This is an exact reusable cap, not a Gaussian event.
In particular the previously compiled contraction input follows only in the
special case `B <= 1`; realistic simultaneous Gaussian caps have `B > 1`.
The next deterministic bridge must therefore generalize the finite-net loss
to an operator cap `B^2` (or rescale the operator), and a probabilistic
amplitude-cap event is still absent.

The underlying nearby-vector estimate is now generalized at the same level of
generality: a positive self-adjoint operator of norm at most `L` loses
`2 * L * ||g|| * ||f - g||` when a quadratic lower form is moved from `g` to
`f`.  The former contraction lemma is its compiled `L = 1` specialization.
This is the deterministic algebra needed for a `B^2`-aware net lift, but it
does not construct the net, lower its bad-event probability, or produce the
missing overlap-energy margin.

That general nearby bound is now lifted to a finite unit net: an operator of
norm at most `L` with net lower form `kappa` has sphere lower form
`kappa - 2 * L * delta`.  The original contraction-net theorem remains the
compiled `L = 1` specialization.  Thus the deterministic finite-net layer can
now consume the exact `B^2` covariance cap, but no concrete net, cap event,
or uniform lower margin has yet been supplied.

The literal complement-of-bad-event bridge is likewise now parameterized by
an external covariance norm cap `L`: the finite-net event at threshold
`n * kappa` yields the unit-sphere lower form `kappa - 2 * L * delta`.
The earlier contraction interface is its `L = 1` wrapper, so no probability
bookkeeping was duplicated.  This is ready to accept the deterministic
`B^2` cap, but it still assumes an external amplitude cap and leaves the
finite net and energy-lower certificate open.

The amplitude cap is now plugged into that bridge exactly: on the finite
covariance bad-event complement and under `|xi_k| <= B` for every row, Lean
proves the unit-sphere lower form `kappa - 2 * B^2 * delta`.  This uses the
compiled rank-one norm cap rather than a fictitious contraction.  It remains
conditional on the simultaneous cap, a finite unit cover, and the uniform
overlap-energy lower bound needed to make the bad-event tail effective.

The simultaneous-cap input is now a literal Gaussian event.  Each standardized
amplitude has the compiled `N(0, 1 / 3)` law, so its two-sided tail is at most
`2 * exp(-B^2 / (2 * (1 / 3)))`; a finite union gives the corresponding sum
over `Fin n`.  Outside that event, Lean recovers every inequality
`|xi_k| <= B`, exactly matching the deterministic covariance cap.  This
supplies a usable probability ledger for the cap, although its usefulness
still depends on selecting `B` against the net and covariance bad-event costs.

Those two ledgers are now combined in one finite bad event: failure of either
the covariance-net inequalities or the simultaneous standardized-amplitude
cap.  Its measure is at most the supplied covariance failure budget plus the
literal amplitude union tail, and its complement yields
`kappa - 2 * B^2 * delta` on the supplied unit cover.  No new covariance tail
or net has been assumed implicitly; the required finite-net energy certificate
is still the principal remaining input to this joint event.

The joint event now has an explicit energy-specialized failure bound.  For a
supplied finite unit-ball family with uniform total cosine-overlap energy and
the strict Chernoff separation, its probability is bounded by the finite sum
of covariance Chernoff factors plus the finite standardized-amplitude tail.
This is the exact probabilistic input for the compiled `B^2` net lower form;
constructing the finite cover and proving the stated uniform energy certificate
remain open and are not represented as established facts.

The finite-net route has now been moved off the infinite-dimensional ambient
`L²` sphere, which cannot admit the required finite cover.  Lean proves, via
Mathlib compactness, existence of a finite unit `delta`-net for every
finite-dimensional Hilbert space and hence for the scalar shifted-Legendre
subspace.  This corrects the geometric domain of the net argument.  The result
has no cardinality/entropy estimate and is not yet transferred through the
subspace inclusion or an analytic projection-tail bound, so it does not yet
feed the covariance probability ledger.

The deterministic quadratic-form extension now accepts precisely such a
subspace net while retaining the frozen covariance as an ambient operator.
No false invariance of the shifted-Legendre subspace is required: positivity,
self-adjointness, and the ambient norm cap transfer the lower form to every
unit vector in the subspace with loss `2 * L * delta`.  The remaining work is
to instantiate this restricted statement with the actual finite net and to
control the complementary projection tail.

The frozen-covariance bad-event transfer is now also restricted to a subtype
net: its finite bad event tests the coerced net directions in ambient `L²`,
and its conclusion gives the lower form on every unit vector of the supplied
subspace under an ambient norm cap `L`.  This connects the correct geometric
domain of the finite shifted-Legendre net to the literal covariance event;
the cap event, Chernoff budget, net lower-energy certificate, and projection
tail still need to be assembled on this restricted statement.

The standardized amplitude cap has now been instantiated in the restricted
statement: `|xi_k| <= B` and the finite covariance bad-event complement give
`kappa - 2 * B^2 * delta` for every unit vector of the supplied subspace.
Thus the finite shifted-Legendre net can consume the exact rank-one norm cap
without an ambient cover.  The next bridge is the joint cap-and-covariance
event on this subtype net, followed by a cardinality estimate and analytic
projection-tail control.

The same joint finite bad event now directly yields the restricted conclusion:
outside the covariance-net or amplitude-cap union, the lower form is
`kappa - 2 * B^2 * delta` on every unit vector of the supplied subspace.
This makes the finite shifted-Legendre route use one honest event throughout.
The failure budget still needs to be specialized to the subtype net's overlap
energy, and a projection-tail argument is still needed before any ambient
unit-sphere conclusion can follow.

The joint Chernoff ledger is now specialized to subtype-valued unit nets.  The
coerced net directions satisfy the existing unit-ball input automatically, so
the exact covariance Chernoff sum plus amplitude-tail sum bounds the very
event used by the restricted lower-form theorem.  The only covariance-specific
probabilistic hypothesis left in this ledger is the uniform overlap-energy
lower bound on those finite net directions; no such lower bound has yet been
derived for the shifted-Legendre net.

The projection route now has its exact deterministic closure interface.  A
lower form on a subspace unit sphere extends, with an additional
`2 * L * epsilon` loss, to any explicitly supplied class of ambient unit
vectors that is `epsilon`-approximable by unit subspace vectors.  This does
not claim approximation of the full `L²` sphere.  To use it for the manuscript
one must prove the relevant regularity/projection-tail estimate for the actual
test class, rather than rely on finite dimensionality alone.

The frozen covariance now consumes that projection interface on the same joint
net-and-amplitude event: its restricted lower form extends to an explicitly
approximable ambient unit class with lower margin
`(kappa - 2 * B^2 * delta) - 2 * B^2 * epsilon`.  This is the exact analytic
tail slot left by the finite-dimensional route.  No regularity class, value of
`epsilon`, or global `L²` approximation has been fabricated.

The unit-subspace requirement now has a deterministic normalization bridge:
if a unit ambient vector is within `epsilon < 1` of any vector in the subspace,
normalizing that vector gives a unit subspace approximant within `2 * epsilon`.
Thus a future projection-residual theorem need only supply an ordinary
subspace approximant.  This proves neither a projection-residual estimate nor
an approximation for the full `L²` sphere; it only identifies the exact
normalization loss that such an analytic input will incur.

Consequently the generic quadratic lower-form interface now accepts that
ordinary residual directly: an `epsilon < 1` subspace residual yields the
ambient lower margin `kappa - 4 * L * epsilon`.  The factor four is the
existing nearby-vector loss applied after unit normalization.  This is still
a conditional transport theorem; the relevant residual estimate for the MMNN
test class remains unproved.

The literal frozen covariance now has the matching joint-event corollary.
On the same finite-net/amplitude-cap complement, an ordinary subspace
residual with `epsilon < 1` yields the margin
`(kappa - 2 * B^2 * delta) - 4 * B^2 * epsilon`.  It reuses the already
compiled event rather than adding a second probability argument.  The
uniform overlap-energy lower bound, a usable net-cardinality estimate, and
the actual analytic residual bound are all still open.

The axiom audit now imports and checks the entire finite-dimensional
projection-tail chain: shifted-Legendre finite nets, normalization of ordinary
subspace residuals, the generic quadratic transport, and both covariance
event transports.  These declarations use only Lean's standard trusted
axioms.  This is an audit of the conditional bridge, not evidence that any of
its still-explicit analytic or probabilistic hypotheses has been discharged.

The generic projection-tail transport now consumes the literal orthogonal
projection residual `||f - U.starProjection f|| <= epsilon` directly.  This
matches the existing shifted-Legendre approximation APIs and produces the
same `kappa - 4 * L * epsilon` lower margin through the already-audited
normalization bridge.  It only removes an existential packaging step: no
uniform residual bound for the relevant covariance test class is claimed.

The literal frozen covariance event now has the same direct input.  Given an
orthogonal-projection residual for the supplied ambient unit class, its joint
net/amplitude complement yields
`(kappa - 2 * B^2 * delta) - 4 * B^2 * epsilon`.  This aligns the covariance
transport with the existing shifted-Legendre `starProjection` APIs.  It does
not prove that residual, any net overlap-energy lower bound, or an entropy
estimate.

The finite five-score initialization ledger now closes at the literal
nonlinear score, under one explicitly named frozen-factor certificate.  The
factorial full-entry event and its countable all-positive-order tail are
measurable, so the existing calibrated real lower bound gives an ENNReal
upper bound for its complement: the finite-coordinate Gaussian failure
budget plus the summable factorial-Cauchy tail.  Combining that bound with
the unconditional frozen five-score density estimate and the full-entry
Taylor comparison yields a bound for the actual five-score box: this failure
budget plus the Gaussian density factor at the Taylor-enlarged box radius.
The theorem assumes a globally bounded target, bounded five test sections,
and `HasFrozenCandidateFiveFactorCertificate`, which records the uniform
off-diagonal covariance alternatives and positive diagonal margin.  It does
not construct that certificate (in particular, no fifth-minor claim), choose
thresholds with a useful asymptotic decay, establish an entry-shell event, or
give an unconditional first-hitting conclusion.

The covariance certificate is now also localized to a measurable exposed
environment event.  Conditional-kernel integration then charges that event's
complement and needs the five covariance zeroes and variance floor only on
the event itself.  Combining this localized frozen-candidate result with the
exact-score Taylor transfer gives a literal score-box bound with three terms:
the factorial-good-event complement, the exposed-environment complement, and
the enlarged-radius Gaussian fifth-power term.  This is the correct shape for
a future random fifth-minor estimate; it makes no global normal-projection
margin claim.

The fixed factorial-Cauchy threshold has also been audited quantitatively.
From order nine its Gaussian tail has a geometric majorant, hence a finite
total tail bound, but the finitely many earlier unscaled charges preclude a
useful small union budget.  This probability gap is now closed by the common
row-aware rescaling
`sqrt(1 + (512 / 3) log (20 r / delta))`: for `0 < delta <= 20 r`, Lean proves
that the literal countable positive-order derivative event has probability at
most `delta`.  The proof first bounds the unscaled all-natural-order tail by
the deliberately coarse constant `20`, then uses the uniform exponent
`3 / 512` to obtain the calibrated finite-row bound.  The rescaling preserves
the Cauchy ratio `1 / 2`, but multiplies its deterministic envelope.  Thus the
remaining analytic transfer is to propagate this scaled envelope through the
hidden/outer score comparison; the current exact score ledger still names the
unscaled good event, so this new probability theorem is not yet an
unconditional score or hitting bound.

The first deterministic companion is now compiled in
`InitializationFullEntryScaledFactorialCauchyHiddenTail`.  It defines the
measurable full-entry/rescaled-tail good event and transfers its literal
all-positive-order derivative bounds to every source-rescaled hidden Taylor
remainder.  The geometric ratio remains `1 / 2`; its numerator is exactly
multiplied by the calibrated amplitude `L`.  This removes the compatibility
gap between the calibrated probability event and the hidden-coordinate
remainder, but deliberately does not yet claim an outer phase, nonlinear
response, score, or anti-concentration transfer.

That deterministic path is now complete through the literal frozen hidden-kick
score.  A reusable event-free outer-row lemma carries a uniform hidden error
to the affine phase; sine-Lipschitz and cosine-response wrappers then preserve
the same calibrated `L` factor.  The normalized integral product comparison
is factored once as `initializationScoreComparisonErrorOfTail`, rather than
duplicating the old factorial proof.  Consequently the rescaled event yields
an exact finite-family comparison with the full-entry envelope obtained by
replacing the realized output-amplitude `l1` norm by `n * A`.

The resulting calibrated five-score transfer is compiled in
`InitializationActualHiddenKickScoreFamilyScaledFactorialAntiConcentration`.
For `L = sqrt(1 + (512 / 3) log (20 r / delta))`, it proves that the literal
nonlinear five-score box is bounded by
`ofReal (fullEntryGaussianFailureBudget + delta)` plus the frozen candidate
Gaussian fifth-power box at the explicitly enlarged scaled Taylor radius.
The statement consumes the same explicit
`HasFrozenCandidateFiveFactorCertificate` as the earlier unscaled transfer;
it does not construct a fifth covariance minor, establish an entry shell, or
provide the missing population/trajectory certificates for the main theorem.

The localized version now has the same calibrated rescaled transfer.  An
eventwise frozen factor certificate, or equivalently an eventwise covariance
certificate, gives a literal nonlinear five-score box bound with exactly
three visible charges: the calibrated full-entry/all-order-tail failure, the
probability of the exposed covariance event's complement, and the enlarged
Gaussian fifth-power box.  This is the complete conditional handoff required
by a random fifth-minor proof.  It does not construct the measurable good
event, prove its covariance floor, or bound its complement, so it is not an
entry-shell or main-theorem result.

The initialized post-entry entry alternative now specializes its auxiliary
determinant lower-bound parameter to the literal two-by-two high-target Gram
determinant.  Positive semidefiniteness proves the formal nonnegativity
side-condition, so the logarithmic-degree route no longer carries a separate
`d <= det` certificate.  This is an interface simplification, not a
determinant lower bound: the coefficient positivity, calibrated `q` margin,
target-projection residual estimate, probability ledger, and later trajectory
tail remain explicit analytic obligations.

The raw target-projection residual has now been reduced exactly to the
output-amplitude field.  Since both the fixed target and the output-bias
coordinate lie in `span {1, target}`, their orthogonal components cancel;
orthogonal best approximation bounds what remains by the outer-feature
synthesis, or at initialization by the environment-first amplitude `L²`
field.  Thus the high-Gram entry hypothesis can consume one relative
amplitude-field estimate directly.  Establishing that estimate with a useful
probability and scale is still an analytic Gaussian-field task; no crude
coordinatewise entry bound is being misrepresented as such a result.

That amplitude field is now identified exactly with the output coordinate of
the already-standardized Euclidean Gaussian source map.  The identity applies
the source map to `sqrt n` times the physical amplitude, including the
Euclidean equivalence used by the covariance library, and then specializes it
at an initialization sample.  Consequently the raw target-projection premise
accepts a relative bound on the source output with no untracked normalization
factor.  This exposes, but does not solve, the remaining task: a probability
and scale estimate for that source-output event conditional on the relevant
non-amplitude environment.

The event ledger now records this handoff in the useful direction: the
relative standardized source-output event is a subset of the required
target-projection residual event, hence target-projection failure has measure
at most the source-output-event failure.  This is a literal set inclusion and
uses no unproved measurability or conditional-probability assertion.  It lets
any later valid conditional Gaussian estimate be charged directly in the
initialized-entry good-event union bound, while leaving that analytic estimate
as the next open obligation.

The sharper representation has also been compiled: after removing the
`span {1, target}` component, the initialized residual is exactly the
off-target standardized source output, not just bounded by its norm.  Thus the
raw target-projection event is definitionally equal to the corresponding
off-target source-output event.  Future Gaussian analysis should use this
equality rather than the coarser sufficient event; proving its conditional
tail or small-ball estimate is still open.

For every fixed complementary environment and deterministic `L²` test, the
corresponding scalar observation of that off-target source output now has the
exact Gaussian law and one-third source-Gram covariance.  The development
states this cylindrically: the ambient `Lp` type has no registered measurable
space in the present library, so an `Lp`-valued Gaussian-law assertion would
be ill-typed.  A finite-test or separately constructed measurable-kernel
argument is therefore required for the remaining conditional probability
bound; the source-field result does not claim to have supplied it.

The finite-test route is now available as a concrete replacement: every
finite family of deterministic off-target `L²` tests is jointly Gaussian at a
frozen environment, with the literal scaled Gram covariance.  Given a fifth
singular-value margin for that finite map, the standard five-direction
Gaussian small-ball theorem supplies its explicit fifth-power bound.  The
new module deliberately leaves the uniform test-family margin, the finite-net
approximation, and the random-environment integration as analytic tasks.

The same projected-source finite-test API now has finite-family union and
finite-net transfer forms.  Once a deterministic chart supplies its covering
error and the fifth singular-value lower bounds at its net points, its
small-ball charge is an explicit finite sum with the expected enlarged
radius.  This is only the frozen-environment probability component: it does
not construct the chart, verify those hypotheses, or integrate over the
random complementary environment.

The off-target source field now has a deterministic compression handoff.  Its
norm is at most the norm of the projected finite shifted-Legendre compression
plus the ambient compression error, and that two-term relative estimate
directly implies the raw target-projection residual premise of the entry
theorem.  Thus the missing analytic tail has a precise form: control the
finite compression probabilistically and prove a suitable ambient
compression-error estimate.  Neither term is claimed to be bounded here.

There is now also a sharper direct-Taylor version using the existing high
sector.  The target-complement projection preserves the high approximation's
finite-rank budget, and the already formalized direct-Taylor error gives an
explicit `(delta + tau) * ||xi||` discrepancy from the full off-target source
field.  A relative high-sector estimate plus this term therefore discharges
the target-projection premise directly.  The outstanding work is to establish
that relative high-sector estimate with useful probability, not to re-prove
the deterministic direct-Taylor tail.

Finally, the full-entry logarithmic Cauchy degree is now substituted directly
into this projected-high residual condition.  On the full-entry event, its
source-error contribution is rigorously discharged, leaving exactly one
entry-side analytic probabilistic condition: a relative bound for the
finite-rank projected direct-Taylor high output.  The formalization makes no
claim that this remaining high-sector event has been constructed or assigned
a probability.

The finite-rank high output now has its own exact Gaussian small-ball
interface.  Rather than asserting an ill-typed ambient `Lp` Gaussian law, the
projected direct-Taylor high map is range-restricted and that finite-dimensional
subspace is equipped with its induced Borel structure.  At every frozen
non-amplitude environment, Lean proves the Gaussian law and the exact
one-third covariance/Gram identity of this range-valued map, then transfers
the generic fifth-singular-value small-ball theorem back to the ambient high
output without changing its norm.  Consequently a single explicit fifth
singular-value margin for the projected high map now yields the literal
fifth-power bound.  Proving that margin at a useful scale, relating the
small-ball radius to the relative residual threshold, and integrating the
frozen-environment estimate remain open analytic steps; no ambient `Lp`
measurability or unconditional entry probability is claimed.

The frozen high-sector bound now also has a conditional-law integration
bridge.  The scalar high norm is conditioned on the complete non-amplitude
environment; given an explicit measurability proof for this environment/
amplitude map, Lean identifies the resulting kernel as the constant
standardized-amplitude Gaussian law pushed through the frozen high map.  A
fifth-singular-value margin on any measurable environment event then gives an
unconditional initialized high-norm small-ball estimate with precisely the
complement of that event as an additional charge.  This is the correct
probability ledger for a random high-sector certificate.  The required
measurability of the environment-dependent direct-Taylor spectral selection,
construction of the good environment event, its fifth margin, and the later
relative-residual radius comparison remain explicit open obligations.

That radius comparison is now a compiled deterministic shell bridge.  On the
full-entry event, an absolute high-output radius, an upper bound for the
standardized amplitude norm, and a lower residual-norm shell imply the raw
relative target-projection event as soon as
`highRadius + (delta + tau) * amplitudeRadius <= projectionError * residualFloor`.
The complement inclusion is also recorded in the direction needed for a
union-bound ledger.  Thus the remaining work is genuinely probabilistic and
analytic: estimate the three shell failures jointly (with the conditional
high-sector bound above) and choose radii satisfying the displayed budget.

One of those shell charges is now explicit.  The complement of the existing
coordinatewise standardized-amplitude tail lies in the Euclidean energy shell
`||xi|| <= sqrt n * B`; Lean proves this directly by summing the coordinate
squares.  Hence failure of that energy shell has the pre-existing finite
Gaussian union bound with variance `1 / 3`.  This supplies the amplitude
radius and its cost in the projected-high shell bridge without adding a new
concentration theorem.  The high-sector and residual-lower-shell charges are
still open.

The residual-lower shell now has the correct frozen-environment Gaussian
interface.  A finite deterministic family of normalized-`L²` tests is applied
to the affine standardized residual, including its output-bias/target offset.
Lean proves the literal initialization identity, the joint Gaussian law of
the centered test vector, and its scaled Gram covariance.  The existing
translation-uniform density estimate is lifted to the finite-dimensional
Hilbert fifth-singular-value theorem, yielding a fifth-power bound for a
small residual-test norm; a supplied contractivity certificate transfers that
bound to the full frozen residual norm.  Thus a residual floor fails with the
displayed small-ball charge once a test-map fifth margin and contraction are
provided.  This does not establish either certificate, their uniformity on a
good environment event, the test-field measurability needed by conditional
integration, or an unconditional lower-residual probability.

The final conditional-law transport for that residual interface is now
compiled.  Given a measurable scalar residual-norm field, a measurable good
environment event, a contractive finite-test family, and its fifth
singular-value margin on that event, Lean bounds the literal initialized
small-residual event by the environment-complement charge plus the explicit
fifth-power Gaussian factor.  The equality to the actual population residual
norm is proved before this transfer.  This completes the probability ledger
for the residual-floor shell, but not its analytic certification: measurable
dependence of the frozen residual, a useful good event, test contraction, and
the uniform fifth margin are still hypotheses that must be constructed.

The test-contraction hypothesis has now been eliminated for the natural
choice of an orthonormal finite `L²` family.  Mathlib's finite Bessel
inequality proves that the finite analysis map is contractive, and the
frozen and conditional residual small-ball theorems expose this as a
specialized interface.  The remaining residual-side certificates are therefore
only joint scalar-norm measurability and a useful fifth singular-value margin
on a measurable environment event.

The conditional residual route has also been tightened to avoid the ambient
`L²` measurability issue entirely.  It conditions the scalar norm of the
finite Euclidean residual-test vector, proves its exact initialized identity,
and then uses the orthonormal Bessel contraction only to transfer the result
back to the literal residual norm.  Thus the remaining measurability input is
the joint finite-dimensional test field, rather than the norm of a
non-measurably-registered `Lp` field.  This is the appropriate analytic
certificate to construct from continuous deterministic test functions and the
already available environment/source-coordinate measurability lemmas.

That joint-measurability input is now proved for the concrete finite
shifted-Legendre family.  Each residual-test coordinate is rewritten as its
output-bias/target offset plus a finite synthesis of the existing measurable
source-column analysis coefficients; the Euclidean norm is therefore jointly
measurable in the non-amplitude environment and standardized amplitudes.  The
conditional residual theorem can now consume this fact directly for those
tests.  Their orthonormality and a uniform fifth singular-value margin remain
separate required analytic certificates.

The fifth-margin premise for those concrete tests is now also expressed as a
literal finite matrix condition.  The output block of the measurable
shifted-Legendre source analysis matrix is proved equal, after the canonical
Euclidean identifications and the exact `sqrt (1 / 3)` covariance scaling, to
the finite-test source-output map used by the residual small-ball theorem.
Consequently the lower-shell interface can take the fifth singular value of
that finite coefficient matrix directly; it does not hide an ambient `L²`
operator.  This is a reduction only: no measurable singular-value event, no
positive fifth margin, and no test orthonormality have been proved.  In
particular, the present unscaled shifted-Legendre functions still need an
explicit normalization/orthogonality certificate before the Bessel transfer
to the literal residual norm can be instantiated.

The normalization mismatch is now removed at the interface level.  The
canonical tests `sqrt (2m + 1) • shiftedLegendreTestL2 m`, their fixed finite
Gaussian analysis, and the joint measurability of their residual-test norm
are compiled.  The normalized residual vector is exactly the coordinatewise
scalar rescaling of the prior finite test vector.  What remains is the exact
orthonormality proof for this intended family and the corresponding rescaled
finite-matrix fifth-margin certificate; neither is inferred merely from the
classical name “shifted Legendre.”

The normalized matrix handoff is now compiled as well.  Every row carries
the same `sqrt (2m + 1)` factor as its test, and the covariance-scaled matrix
operator is exactly the normalized finite-test map in the conditional
lower-residual theorem.  Thus one future certificate consisting of normalized
test orthonormality, a measurable environment event, and a positive fifth
margin for this explicit matrix will feed the literal residual-floor ledger
without any further conversion.  This does not construct that certificate.

There is now a second, deliberately separate five-dimensional route for the
residual shell.  The fixed family consisting of `1` and the first two real
Fourier sine/cosine modes, each with its exact normalized `L²` scaling, is
formally orthonormal by the project's existing finite-frequency integral
identities.  Its initialized coefficient pair also has the already-available
finite Gaussian law.  Hence it discharges the Bessel/orthonormality premise of
the generic residual small-ball theorem without waiting for the
shifted-Legendre calculation.  Its five residual coordinates are now also
expressed through integrals of the jointly measurable source columns, making
their Euclidean norm jointly measurable in the exposed environment and
standardized amplitudes.  It does **not** replace the shifted-Legendre
polynomial-compression route: a positive measurable fifth-margin event for
this distinct trigonometric analysis matrix remains to be supplied.

The remaining trigonometric margin is now wholly finite-dimensional.  The
literal `5 × n` source-column coefficient matrix is measurable entrywise, and
after the exact `sqrt (1 / 3)` covariance scaling it is definitionally the
operator in the conditional lower-residual shell theorem.  Thus that theorem
now consumes the proved Fourier orthonormality and norm-measurability facts
without further interfaces.  This reduction neither proves continuity or
measurability of the fifth singular value as an event nor supplies a positive
lower bound for it.

There is now a fully concrete measurable event candidate for that finite
problem: a lower threshold on the determinant of the `5 × 5` row Gram of the
trigonometric analysis matrix.  Its measurability follows from the finite
determinant expansion into the already measurable coefficient integrals.  A
strictly positive threshold now proves that the matrix has row rank five,
making the covariance-scaled operator onto and its fifth singular value
pointwise positive.  What remains is quantitative: convert the determinant
threshold into one uniform positive singular-value lower bound and estimate
the event probability.

There is now also an exact compactness route for that uniformization. On a
nonempty compact environment set carrying a strictly positive determinant
threshold, any supplied continuity of the fifth singular-value scalar yields
one uniform positive margin. The project deliberately leaves that continuity
as a hypothesis because Mathlib's current singular-value API does not furnish
the needed perturbation/continuity theorem. Thus this isolates, rather than
hides, the finite-dimensional analytic missing piece.

The upper side of the same finite-matrix calculation is now discharged
without a new analytic hypothesis: at nonzero width, orthogonal five-mode
testing of the normalized source output is a contraction, and its
variance-scaled version has pointwise norm at most
`sqrt (1 / 3) * ||xi||`.  This is the exact uniform operator upper bound that
a future determinant-to-minimal-singular-value inequality may use.  The
stronger entrywise normalization bookkeeping is compiled as well: each
coefficient has size at most `1 / sqrt n`, every row-Gram diagonal is at most
one, the trace is at most five, and the row Gram is positive semidefinite.
It does not itself compare the determinant with the fifth singular value:
Mathlib currently provides neither the required adjoint singular-value
identity nor the needed quantitative perturbation theorem.

The determinant part now has an explicit spectral consequence independent of
that missing singular-value API.  The reusable finite `5 × 5` PSD lemma proves
that `d <= det G` and `tr G <= T` force every row-Gram eigenvalue to be at
least `d / T^4`.  Applied to the literal trigonometric Gram and its proved
trace bound gives the concrete margin `delta / 625` for all five row-Gram
eigenvalues.  This is a quantitative covariance certificate, not yet a
replacement for the existing small-ball theorem's singular-value premise:
one still needs either the finite Euclidean identification with `H H†` and a
direct codomain-eigenvalue small-ball interface, or a proved comparison with
the current `H.singularValues` API.

The finite Euclidean identification is now exact.  The literal source-analysis
map is Mathlib's `C.toEuclideanLin`; after the variance normalization its
composition with its adjoint is `(1 / 3) • (C * Cᵀ).toEuclideanLin`.  In
particular, every pair of actual trigonometric residual-test coordinates has
covariance `(1 / 3) * G i j` for the literal row Gram `G`.  This removes the
coordinate and adjoint-convention ambiguity in the covariance certificate.  It
does not diagonalize that covariance, prove a direct codomain-eigenvalue
Gaussian small-ball theorem, establish a favorable determinant-event
probability, or close the target/ridge/dynamics arguments.

The direct small-ball alternative is now compiled at every frozen environment.
Mathlib's Hermitian eigenbasis for the literal row Gram diagonalizes the
Euclidean covariance operator; the determinant threshold gives each of its
five eigenvalues the explicit floor `delta / 1875`.  Consequently, for every
`sigma > 0` with `sigma^2 <= delta / 1875`, the affine full residual has the
displayed fifth-power small-ball bound directly from those five covariance
eigendirections.  This eliminates the pending comparison with
`H.singularValues`.

That fiberwise statement is now integrated through the existing measurable
finite-test conditional kernel.  On any measurable environment event `E` on
which `delta <= det G`, the literal initialized lower-residual-shell failure
is bounded by `P_env(Eᶜ)` plus the same explicit fifth-power charge.  The
proof deliberately conditions the jointly measurable finite Euclidean test
norm and only then transfers to the ambient residual by the proved
orthonormal Bessel contraction, so it does not assume an unavailable Borel
structure for the ambient `L²` field.  What remains here is a useful bound on
the determinant event's complement and the target/ridge/dynamics closures.

The same direct covariance charge now composes with the calibrated full-entry
event.  The resulting joint event has lower real probability given by one
minus the existing full-entry Gaussian budget, the determinant-event
complement charge, and the fifth-power covariance small-ball factor.  Thus
the old entry-side fifth-singular-value premise is not needed by this route;
the remaining obstacle is genuinely to make the determinant event likely
enough and to supply the later target/ridge/stopped-path certificates.
The theorem is also instantiated at the literal measurable row-Gram
determinant event, leaving no arbitrary-event parameter in the entry-side
probability ledger.

The finite real-valued probability ledger now has a generic conversion to the
native extended-nonnegative-real probability statement used by the main
certificate.  It preserves a charge `c` as `ofReal c` and correctly treats
the vacuous `c >= 1` case, so no hidden small-charge premise is introduced at
the certificate boundary.

The finite-coordinate full-entry Gaussian budget is now explicitly proved
nonnegative from its exponential definition.  Together with nonnegativity of
the covariance charge, this discharges the sign condition for that conversion
without adding another certificate hypothesis.

The named row-Gram determinant/full-entry lower-residual shell is now exported
with its native `ENNReal` lower probability.  Its failure field is exactly the
full-entry Gaussian charge plus the determinant-event complement and the
fifth-power covariance small-ball charge, ready for the initialized
entry-tail certificate.

The lower-residual route now also reaches time zero of the exact initialized
post-entry run.  Its residual-floor movement budget yields the standard
capture-or-PL alternative after the proved scalar normalization, without the
separate absolute movement-to-target-loss comparison used by the older entry
route.  This is a conditional trajectory handoff: the direct-Taylor target
Gram, relative target-projection residual, scalar coefficient calibration,
and later stopped-path certificate remain required inputs.

Its direct-Taylor source-error premise is now discharged at the explicit
full-entry logarithmic degree already certified by the Cauchy tail route.
Accordingly, the lower-shell entry alternative leaves only the high-target
Gram, the relative projected-high residual condition, scalar calibration, and
the later stopped-path certificate as hypotheses.

The auxiliary high-target Gram lower-bound parameter has also been specialized
to its literal determinant.  Positive semidefiniteness supplies the formal
nonnegativity fact, leaving the displayed determinant itself—not an extra
margin wrapper—in the coefficient calibration.

The full-entry lower-residual ledger is now instantiated with this determinant
event rather than an abstract measurable set.  Its sole margin hypothesis is
the pointwise implication from the displayed determinant threshold to the
fifth singular value of the covariance-scaled `5 × n` analysis operator.
Thus the remaining task is a concrete finite-matrix inequality plus its
probability estimate, not event bookkeeping.

The same finite trigonometric margin now feeds the existing full-entry
probability ledger directly.  Consequently a future measurable environment
event with this margin yields the literal full-entry/lower-residual-shell
probability bound using only its environment-complement charge and the
fifth-power small-ball term.  This is still an initialization-shell ledger,
not the target-projection, ridge, or stopped-GD closure.

This literal shell now packages the probability field of an
`InitializedMMNNEntryTailCertificate`.  Its good event is exactly the named
full-entry/determinant lower-residual shell, and its failure is exactly the
native `ENNReal` Gaussian, determinant-complement, and covariance-small-ball
charge.  The pointwise initialized entry alternative and the subsequent
scheduled-trajectory tail remain explicit inputs: this is an economical
assembly boundary, not a claim that those two analytic closures have been
proved.

Applying the existing certificate-to-hitting theorem then exports the same
literal `ENNReal` charge directly to the paper-horizon first-hitting event.
No new union bound or dynamics argument is hidden in this step: it is the
economical final interface for any future proof of the two remaining fields.

The entry field itself now has a uniform lower-shell bridge.  Pointwise
self-determinant target-projection data at the already certified logarithmic
degree implies the initialized capture-or-PL alternative for every point of
the named shell.  This removes only repeated quantifier bookkeeping; the
coefficient, relative residual, scalar-calibration, and floor inequalities
remain the exact analytic obligations.

Finally, the covariance/full-entry shell, this uniform self-determinant entry
bridge, and the scheduled tail are composed into the literal paper-horizon
first-hitting probability inequality.  The conclusion has exactly the
Gaussian, determinant-complement, and fifth-power small-ball charge.  It is
still conditional: no favorable probability for the determinant event, no
uniform proof of the bundled entry data, and no adaptive tail proof is
asserted by this assembly.

The tail interface has now been reduced at the concrete-run level.  The
initialized post-entry loss and squared gradient are nonnegative at every
time by their definitions and existing finite-dimensional norm theorems; the
tail constructor supplies those two fields automatically.  Consequently the
remaining tail proof consists exactly of the scalar schedule inequalities,
one-step Taylor descent, and the strictly positive-time PL inequality.

The residual floor itself is now a named initialized shell event.  Its
complement is formally contained in the closed small-residual event, so the
finite-test conditional small-ball theorem supplies its exact failure charge
without a strict-inequality conversion at later union-bound sites.

That lower-residual shell is now intersected with full entry and given its
combined real probability ledger: the finite coordinate Gaussian charge is
added to the environment-complement plus fifth-power finite-test small-ball
charge.  On this joint event, the residual floor discharges the *relative
first-kick movement* premise in the existing determinant-to-post-kick-PL
theorem whenever the displayed absolute movement radius is at most
`rho * residualFloor`.  This is a genuine composition of the denominator
control with the first-kick route, but it still leaves the raw
target-projection residual condition, the direct-Taylor/Gram certificates,
and the adaptive post-entry tail as separate unresolved analytic inputs.

The projected-high fifth-margin module should not be used as a probability
bound for the relative-residual shell: it upper-bounds the event that the
projected high output is *small*, while that shell requires this same event to
be likely.  It remains a valid anti-concentration certificate, but it cannot
close the initialized target-projection good event by a union bound.  A new
upper-tail or first-kick alignment mechanism is required for that numerator;
the residual-floor bound above addresses only the denominator.

The missing likely-shell mechanism is now instead supplied by a deterministic
upper bound: on full entry, the direct-Taylor high approximation has norm at
most `(1 + delta + tau)` times the standardized amplitude norm.  The existing
amplitude-energy Gaussian tail therefore supplies the high-output radius and
its probability charge, and can be intersected with the compiled
lower-residual shell ledger.  This closes neither the separate direct-Taylor
target-Gram determinant lower tail nor the scalar radius comparison; it only
removes the prior misuse of a small-ball upper bound as a likely high-shell
event.

The probability ledger now has an explicit joint endpoint for the two missing
initialization conditions.  The high shell is intersected with the
environment-only event that the direct-Taylor two-by-two target-Gram
determinant is at least `d`, and the determinant failure charge is subtracted
exactly once.  The trigonometric lower-residual and amplitude-energy charges
are already composed into this statement.  What remains is not set algebra:
one must prove measurability and a useful lower-tail estimate for that
determinant event, then close the independent scalar and stopped-path
conditions.

The set-level measurability part is now reduced to an economical finite task:
the determinant is a `2 x 2` polynomial in four target-Gram entries, so
measurability of those entries yields both the environment event and its
complete-initialization pullback.  This leaves the genuinely difficult issue
unchanged: the entries presently use a hard environment-dependent spectral
cutoff, for which no measurable-selector construction or lower-tail estimate
has yet been formalized.

## Verification policy

- Each modified Lean module is checked directly with its own `lake build`
  target (or `lake env lean <file>` when appropriate).
- Do not run a façade or whole-project build as routine verification; those
  rebuild unrelated modules and are too slow for incremental milestones.
- `MMNNTrain/AxiomAudit.lean` is checked only when that file is modified.
- Only the Lean files and roadmap introduced for a verified milestone are
  staged.  The source manuscript remains unmodified.

## Publication policy

`origin` is the private GitHub repository `lowrank/mmnn-training-dynamics`.
Do not push
incremental work.  The tracked `scripts/push_gate.sh` reports the number of
local commits ahead of `origin/main` and exits successfully only at the
20-commit milestone.  A successful gate permits, but does not replace,
the required verification checks before a push.

## Current economic closure order

The direct-Cauchy tail now has a named manuscript-threshold specialization,
and the stopped-candidate shell has an actual kernel-to-gradient-to-segment
chain.  The next work should therefore retain the following order instead of
adding more certificate wrappers:

1. Prove the scalar stopped-segment curvature margin from the explicit
   first/second-variation envelopes.  The true negative-time Taylor step and
   both moving caps are now compiled from base residual and coordinate caps.
   Finite Cauchy--Schwarz now proves the quadratic domination itself at any
   fixed point with scalar residual/output caps and a row-energy bound: the
   named coefficient is
   `4*(n+1) + 2*(n*U*sqrt((n+1)*E))^2 + R*n*(2*sqrt((n+1)*E) + U*(sqrt((n+1)*E)^2)`.
   On the literal full-entry event this is now closed for the first step:
   `E = r*W^2`, the four-block gradient-norm cap gives a scalar first-variation
   cap, and `eta * H_entry <= 1` proves one-half descent with no
   gradient-dependent premise.  More generally, a full-entry stopped ball now
   gives the residual cap `B + rho + n*(A + rho) + coefficientSum`, amplitude
   cap `A + rho`, fixed row energy `r*W^2`, and an exact half-descent theorem
   whenever the entire negative candidate segment lies in that ball and its
   displayed `eta * H_ball <= 1` schedule holds.  What remains is to prove
   this segment containment and schedule uniformly over the accepted stopped
   trajectory; no persistence claim is being inferred from the initialization
   caps alone.  The decoded-to-post-entry bridge is now also compiled: the
   first kick costs exactly `etaKick * sqrt G`, so any actual post-entry
   candidate certificate becomes a decoded-entry stopped-ball certificate of
   radius `etaKick * sqrt G + rho`.  This already yields the actual initialized
   run's one-step half descent under that certificate and the displayed scalar
   schedule; it does not manufacture either hypothesis.  The existing
   manuscript weighted-energy/radius theorem now supplies that candidate
   certificate directly.  The new finite strong-induction prefix theorem
   reuses only earlier half-descent steps to obtain the time-`t` weighted
   energy bound, then supplies that manuscript certificate at `N := t`.
   Thus it removes the circular finite-horizon energy assumption.  Its
   accepted-path, loss, tangent-margin, and scalar schedule remain the
   deterministic inputs.  The per-time scalar schedule has now been reduced
   to one twice-limit inequality `2 * etaInfinity * C <= 1` for the exact
   full-entry curvature coefficient `C`; the rate sandwich proves all its
   post-entry instances.  It does not prove the scalar calibration, close the
   residual-local PL, or establish any probability obligation.  The
   actual post-entry stopped-ball tangent envelope is now bounded by the
   named finite scalar `fullEntryPostEntryTangentDiagonalCap`; hence the
   candidate margin also has one displayed scalar calibration rather than a
   finite-sum hypothesis.  The hitting bridge now consumes precisely these
   two scalar calibrations, so it has no per-time schedule or opaque tangent
   envelope field.  The same compiled
   prefix now feeds the initialized stopped-prefix capture theorem at radius
   `3 rho / 4`, so a positive-time residual-local PL condition gives the
   exact paper-horizon `HitsBy` conclusion without another dynamics proof.
2. Prove a residual-local covariance/PL certificate with a finite-width
   probability bound.  A finite output-feature covariance cannot be positive
   coercive on every ambient `Lp` vector, so an all-space center ridge is not
   a valid target.  The compiled local transport instead needs a
   target-projection bound for the actual residual and stopped-path
   outer-feature stability.  The determinant route and exact ball transport
   now compose into local PL, and the scalar hitting theorem consumes the
   resulting ballwise product-tangent-energy lower bound directly.  The
   covariance-to-hitting wrapper fixes the exact coefficient and removes any
   duplicate PL proof.  The residual-local determinant wrapper instead uses
   the target-projection inequality only at each current residual and expands
   the raw ball by the proved first-kick displacement.  The same condition now
   supplies the lower-shell entry alternative at the tail coefficient.  The
   moving residual condition, positive scalar and entry-scale calibrations,
   and its good event are not yet supplied.
3. Calibrate the full-entry tail degree at a useful width rate, then assemble
   the event charges, scalar horizon, and initialized first-hitting event.

The first-kick energy field no longer needs to be separately postulated for
the canonical budget: full entry plus `etaKick * Ckick <= 1` now proves the
post-entry cap `(B + n * A + coefficientSum)^2 / 2`.  This removes one
conditional input from the deterministic composition, but does not calibrate
that scalar curvature inequality or any of the remaining residual-local and
probabilistic conditions.

The residual-local hitting theorem is now specialized to that same canonical
cap, so downstream users no longer carry a separate pointwise post-entry
energy field.  Its scalar budget and candidate-margin conditions use the cap
literally; the moving residual and probability closures are unchanged.

On the lower-residual shell, the shared transported target-projection condition
now also supplies time-zero capture-or-PL.  Its source Taylor error is fixed at
the existing explicit Cauchy logarithmic degree, leaving a high-Gram
determinant/margin, the moving residual condition, scalar calibration, and a
joint event estimate.  The degree is logarithmic only for its fixed envelope;
it is not yet tied to the manuscript's width-rate parameter choice.

The high-Gram lower parameter is now the literal determinant itself, with its
PSD nonnegativity supplied automatically.  This removes only tautological
bookkeeping: a positive determinant large enough for the displayed margin is
still an analytic and probabilistic obligation.

The new upper envelope is deliberately only an upper bound on the gradient;
it helps spatial containment but cannot supply PL.  Likewise, the new
pointwise second variation is only a calculus identity; it cannot be used as
a Hessian bound until the population interchange and an explicit uniform
envelope are proved.

The all-time interchange is now complete: `PopulationLossLineCalculus.lean`
re-centers the base-point dominated-differentiation theorem by exact affine
composition, so the population-loss line derivative and its literal
second-variation integral hold at every real line time.  This transport adds
no new compact-domination or analytic premise.  `SecondVariationEnvelope.lean`
and `PopulationLossLineTaylorDescent.lean` now supply the finite curvature
expressions and the Mathlib Lagrange-remainder conversion, respectively.  The
remaining Hessian task is therefore exactly to make the explicit curvature
envelope satisfy its scalar margin against the squared actual update norm,
uniformly over every accepted candidate fraction.  The reparameterization,
amplitude cap, residual mean-value cap, and actual half-descent conversion
are now compiled; only that quantitative/scaling provider can feed the
candidate Taylor descent field.

The covariance route is similarly sharpened, but its valid target is now
residual-local.  Finite output-feature covariance has finite range and cannot
have the previously sought positive all-ambient-`Lp` lower form.  The new
local transport converts a lower bound at the current residual, plus feature
stability, directly to PL.  The remaining covariance task is to preserve the
target-projection residual condition and quantify its good event along the
stopped path, rather than to add another impossible all-space ridge wrapper.

The decoded full-entry center now also has a compiled full-residual movement
bound on every trainable stopped ball.  At raw radius `R`, its displacement is
at most

```text
D(R) = R + n * R + n * A * (r * W * (n + 1) * R).
```

Consequently, the next economical deterministic bridge is clear: combine the
initial lower residual floor with `D(R)` for a later lower floor, and combine
an initial off-target residual bound with the projector contraction and twice
`D(R)` for the later off-target numerator.  That scalar comparison is now
compiled, including the lower-shell specialization, and gives precisely the
present ballwise relative-residual condition.  The canonical self-determinant
hitting wrapper now consumes this transport directly, so it no longer exposes
a universal moving-residual premise.  Its initial relative defect is now
supplied by the explicit direct-Taylor projected-high shell.  The remaining
closure is to calibrate that shell, a uniform lower target-Gram determinant,
and the scalar comparison, then prove their joint probability estimate.  The
uniform-determinant wrapper is the probability-ready endpoint; the literal
self-determinant version remains useful only samplewise.

The immediate deterministic interface is now smaller. The uncut finite
direct-Taylor compression has a literal output covariance and centered
two-coordinate Gram. A determinant/trace lower certificate for this raw Gram
transfers directly to the actual initialized output covariance with loss
`2 * delta + delta^2`; it need not first cross the hard high-sector selector.
The existing `tau`-cutoff estimate remains available for comparisons where it
is useful, but it is no longer needed in this covariance route. The next
analytic task is measurability and a lower-tail estimate for the raw finite
Gram, followed by its connection to the stopped-path certificate.

That deterministic connection is now compiled.  A raw determinant/trace
certificate passes first to a relative target-projection covariance lower form
with loss `2 * delta + delta^2`, then through the pre-existing generic
first-kick and stopped-ball covariance transports.  Consequently it supplies
both the literal post-kick gradient-energy lower form and local PL along a
trainable stopped ball, with no hard spectral selector in either result.

The trace is now no longer part of that closure: the raw covariance norm cap
is `(1 + delta)^2`, so the resulting trace upper bound is deterministic.  The
raw determinant event has also been isolated and reduced to four finite entry
measurability statements, without any spectral-selector field.

The remaining raw-route closure is genuinely analytic and probabilistic:
prove a measurable lower-tail estimate for that finite raw Gram determinant,
prove the relative residual condition on the required stopped path, calibrate
the scalar margins, and charge their joint failure probability.  These
conditions have not been inferred from the new deterministic interfaces.

Before attempting that derivative-dependent determinant event, the two raw
source column families now have joint environment/source continuity and Borel
measurability.  The unprojected finite source Gram uses those public facts
directly, replacing its private Caratheodory proof.  The next irreducible
subproblem was boundary-coefficient measurability.  It is now closed by a
generic smooth-parameter lemma: induction through Mathlib's
`ContDiff.fderiv_apply` makes every ordinary iterated derivative jointly
smooth, and `UniqueDiffOn` of `[0,1]` identifies it with the boundary
`iteratedDerivWithin`.  This applies to both literal canonical-lift nested
sine source columns.  The next task is to assemble those coefficients into
measurable finite direct-Taylor Gram entries; no derivative-measurability
step, raw determinant lower tail, or probability conclusion is implicit in
this closure.

The raw route now also reaches the existing finite-horizon conclusion without
duplicating the stopped-path dynamics proof.  A certificate-independent
local-PL-to-hitting lemma handles the transported post-entry ball.  The uncut
direct-Taylor determinant route instantiates it with the deterministic trace
cap `(1 + delta)^2 * (1 + centeredTargetL2Energy)`, so the final conditional
`HitsBy` theorem needs no separate trace event.  This isolates the actual
remaining closure exactly: the raw determinant lower tail and its
measurability, the transported relative-residual condition, all scalar
calibrations (including time-zero capture-or-PL), and their joint failure
charge.  None of those analytic or probabilistic inputs is claimed proved.

The source-tail and time-zero parts of the raw route are now fully composed.
At the existing explicit Cauchy logarithmic degree, the lower-residual shell,
raw determinant, and transported relative-residual certificate imply the
canonical-energy paper-horizon `HitsBy` conclusion.  The source approximation,
post-entry energy cap, raw trace cap, and time-zero capture-or-PL alternative
are supplied by compiled deterministic lemmas.  This does not change the
remaining genuine gap: establish a measurable and sufficiently likely raw
determinant lower tail, the stopped-path relative-residual condition, the
displayed scalar calibrations, and their single joint probability ledger.

The raw determinant event is now actually measurable.  Rather than introduce
a nonexistent Borel structure on the ambient `Lp` source fields, each
direct-Taylor adjoint coordinate is expanded into the finite sum of its
boundary Taylor coefficients against a fixed target test function.  The
already-proved canonical-lift coefficient measurability then gives each of the
four literal raw Gram entries, and the existing two-by-two determinant
expansion gives the environment event and its full-initialization pullback.
This eliminates only the finite Borel gap: a quantitative determinant lower
tail, the transported stopped-path relative residual, scalar calibrations, and
their joint probability estimate remain the exact closure obligations.

The stopped-path residual condition has now been reduced further in the raw
route.  Its canonical logarithmic-degree hitting theorem consumes an initial
target-projection relative defect together with one explicit comparison between
the full-entry residual ceiling, lower-shell floor, and stopped-ball movement
cap.  The compiled two-Lipschitz transport then supplies the relative bound at
every parameter in the needed ball.  Thus only an initial residual ratio event
and a scalar calibration need enter the future probability ledger; this does
not provide either one, and the raw determinant lower tail remains open.

The probabilistic splice is now compiled as well.  The projected-high shell
already has a concrete lower probability, while the raw determinant event is
now measurably pulled back from the non-amplitude environment.  Their
intersection loses exactly the supplied raw determinant failure charge.  This
does not estimate that charge or absorb the remaining scalar good events; it
only fixes the eventual union-bound bookkeeping at the raw route's natural
event boundary.

That ledger is now specialized to the existing trigonometric five-test shell:
the entry, residual-small-ball, and amplitude-energy terms appear explicitly,
with one additional raw determinant failure charge.  It remains a conditional
probability conclusion until a quantitative raw determinant lower tail is
proved.

The corresponding samplewise route is now complete.  Membership in the
projected-high shell supplies the lower residual floor and initial
target-projection ratio; intersecting it with the raw determinant event,
together with the displayed deterministic scalar calibrations, proves the
literal paper-horizon hit.  What remains is no longer a trajectory transport:
it is the quantitative raw determinant lower tail and a proof that the exact
scalar calibrations hold in the manuscript regime.

The candidate-step margin has an additional economical reduction.  From the
already-used manuscript energy budget, it is enough to verify the one width
calibration
`225 * etaInfinity * fullEntryPostEntryTangentDiagonalCap <= 2 * paperHorizon`.
The compiled scalar calculation supplies the literal `(rho / 10)^2` margin
with no separate tangent-margin estimate.  This isolates, rather than proves,
the required asymptotic comparison; the raw determinant lower tail, the other
scalar calibrations, and the final joint ledger remain open.

The high-sector comparison now has an exact lossless deterministic bridge to
the raw direct-Taylor route.  The high compression is the raw compression after
the orthogonal high-source projection, hence its output covariance quadratic
form, and its two-coordinate target-Gram quadratic form, are bounded above by
their raw counterparts.  A future high-sector coercivity theorem can therefore
give raw quadratic coercivity without revisiting a cutoff approximation.  This
also gives an initialized-covariance wrapper with direct-Taylor loss
`2 * delta + delta^2`; the high-route `tau` is retained only in its lower-form
hypothesis and no longer enters the transfer loss.  This does not yet compare
the two Gram determinants, establish the missing high-sector lower form, or
estimate either lower-tail probability.

The determinant comparison is now compiled as well.  The difference between
the raw and high two-coordinate Grams is positive semidefinite by the prior
quadratic-form comparison.  The finite real `2 x 2` determinant monotonicity
lemma then gives `det(high) <= det(raw)`, so a future high-sector determinant
lower-tail theorem can instantiate the raw determinant event without a
separate transfer estimate.  This closes only that deterministic splice:
neither high nor raw determinant lower tail, the stopped-path scalar closure,
nor the final joint probability ledger has been proved.

The raw route now accepts a high determinant-tail estimate without requiring
a second raw-tail proof.  Event containment gives the raw complement charge
from the high complement charge after pushforward by the non-amplitude
environment, and the existing raw shell ledger consumes it unchanged.  This
is only a probability-bookkeeping reuse: the quantitative high determinant
lower tail itself, as well as all remaining scalar and stopped-path inputs,
remains open.

The next route is now sharper.  The raw two-coordinate direct-Taylor Gram is
positive definite precisely when the literal adjoint target vectors are
linearly independent, and nonzero determinant is therefore enough for its
pointwise strict positivity.  A quantitative proof still needs a reference
Gram with a positive determinant and a four-entry (or operator-norm)
concentration estimate.  Those are the only new analytic ingredients needed
to turn the existing finite determinant expansion, measurability, and
high-to-raw ledger into a lower-tail theorem.

There is also a necessary case split before that argument can prove the
literal LaTeX theorem.  Its centered two-coordinate Gram has a zero direction
for constant targets, whereas the theorem admits constants of norm one.  The
nonconstant branch may use the Gram route after a positive target-coordinate
certificate; the constant branch needs a one-dimensional output or bias
certificate.  It cannot be silently treated as a positive two-by-two
determinant event.

For the stopped path, the old high-shell wrappers used the same relative
error at initialization and on the moving ball.  Their own scalar transport
inequality forces a zero movement allowance at any positive radius, so that
route is vacuous.  The compiled replacement keeps an
`initialRelativeError` strictly separate from `relativeError`.  The remaining
deterministic calibration is exactly

```text
initialRelativeError * ceiling + 2 * movementCap
  <= relativeError * (floor - movementCap),
```

together with the corresponding stricter projected-high source-shell budget.
This is the shortest nonvacuous stopped-residual interface and prevents the
future probability ledger from being built around an impossible event.

Finally, the post-entry rate algebra is no longer a gap: the formalization
has exact width cancellation for `etaInfinity` and derives the standard rate
inequalities from displayed finite PL/spectral bounds.  Establishing those
bounds in the manuscript regime, the determinant lower tail, the two
distinct-error calibrations, and their joint event estimate remains the
unconditional closure work.

The stopped-path calibration now has a short sufficient form.  Set the
initial relative error to half the moving error.  If `C` is the full-entry
residual ceiling, `F` the lower-shell floor, and `M` the stopped-ball movement
cap, the two inequalities

```text
C <= 3 F / 2,                 12 M <= relativeError * F
```

imply the required distinct-error transport.  This replaces the previous
opaque scalar hypothesis by two named estimates that can be checked against
the manuscript parameter choices.  It does not supply either estimate.

For the nonconstant two-coordinate branch, a future reference-Gram proof now
has its deterministic final step: an entrywise approximation to a reference
real `2 x 2` Gram transfers its determinant lower bound with the exact
linear and quadratic error loss.  The remaining work is to construct that
reference and prove the approximation with sufficient probability; the
formalization makes neither probabilistic assertion.

The literal theorem additionally requires a constant-target branch.  The
output-bias coordinate alone controls only the mean residual and cannot
produce the width-scaled PL constant used in the stated polylogarithmic
horizon.  The viable route is a one-coordinate lower tail for the normalized
output-feature covariance on `oneL2`, followed by the existing covariance-to-
gradient bridge and the same residual transport.  This lower tail is not yet
available, so neither branch proves the unconditional main theorem.

### Finite empirical covariance-tail bridge

The next narrow probability module is now economical: the compiled
`FiniteEmpiricalMeanHoeffding.lean` turns any finite independent family in a
fixed interval into the exact centered empirical-sum upper tail.  To use it
for the trigonometric five-mode Gram, first formalize the conditional joint
row-pair law for `(outerBias k, outerWeight k)`.  Conditional on the shared
hidden curve, apply the lemma to each of the 25 bounded products
`q_i(k) * q_j(k)`.  A separate finite `Fin 5` perturbation lemma can then
turn entrywise concentration around a supplied population Gram margin into
the determinant event already consumed by the initialized entry ledger.

Only the generic concentration step is compiled here.  The conditional
product law, the population five-mode margin, the perturbation/union proof,
and the uniform stopped-path and constant-target closures remain explicit
work; no empirical MMNN covariance tail is claimed at this stage.

### Joint outer-feature-row local law

`InitializationOuterFeatureRowConditionalLaw.lean` now supplies the shortest
exact local law for `(outerBias k, outerWeightRow k)`: it is independent of
the full complementary coordinate tuple and has its unconditional product law
as a constant conditional kernel.  This removes one-row phase/weight
bookkeeping from future covariance calculations.

It is not a shared-fiber row-product theorem, since the complement depends on
`k`.  The economic continuation is consequently two-stage: first condition on
the non-bias coordinates and concentrate the bias randomness; then condition
on the non-weight coordinates and use the all-row Gaussian outer-weight law
to control the resulting center.  That avoids a new finite block-reindexing
theorem for joint non-Gaussian rows, but its coefficient factorization,
population margin, and finite perturbation/union closure still need proofs.

### Outer-bias product fiber

`InitializationOuterBiasVectorConditionalLaw.lean` provides the first stage
of that two-stage route: after all non-bias coordinates are exposed, the full
outer-bias vector has the literal product of full-period uniform marginals as
a constant conditional kernel.  Thus phase-only row functionals can use one
common fiber rather than the incompatible one-row complements.

`InitializationOuterWeightRowsFiberIndependence.lean` now gives the required
all-row Gaussian product law, both unconditionally and as a rewrite of the
existing non-weight conditional kernel.  The remaining analytical bridge is
to identify the actual trigonometric coefficient as a measurable row-local
functional in each fiber, then apply the generic Hoeffding/perturbation
machinery.  No coefficient factorization, covariance tail, or lower
population margin follows from these raw product laws alone.

### Outer-bias canonical lift

`InitializationOuterBiasVectorEnvironmentLift.lean` supplies the zero-phase
raw representative of the non-bias environment, proves its tuple-recovery and
off-bias agreement identities, and establishes measurability.  It is the
deterministic reassembly base for a future map from a fixed environment and a
random bias vector to row-local trigonometric coefficients.

`InitializationOuterBiasFiberReassembly.lean` now supplies that exact
reassembly and proves the fixed-fiber phase and feature formula, including
invariance under changes to bias coordinates away from the chosen row.
`InitializationOuterBiasFiberFiveCoefficient.lean` lifts this formula to the
actual five-mode coefficient and proves its joint measurability and row-local
invariance.  The next step is usable bounded row statistics and a conditional
concentration theorem on the common bias fiber.  These deterministic results
are neither a concentration estimate nor a population margin.

`InitializationOuterBiasFiberFiveRowStatistic.lean` now supplies the bounded
statistic: after the exact width rescaling, every single five-mode Gram entry
contribution is in `[-1, 1]`.
`InitializationOuterBiasFiberCoefficientIndependence.lean` proves the
remaining shared-fiber `iIndepFun` statement for the actual coefficient rows
and their pairwise Gram summands.  The next probability step is therefore a
direct application of the compiled finite Hoeffding inequality.
`InitializationOuterBiasFiberFiveHoeffding.lean` now gives both tails for the
actual normalized row sum around its literal product-fiber mean.  What remains
is conditional-kernel integration together with the genuinely analytic,
uniform quantitative population-margin estimate; then the finite union can
produce entrywise control.
`FiniteFiveGramEntrywisePerturbation.lean` now turns such a 25-entry bound and
supplied population quadratic margin into a `γ - 5ε` quadratic/eigenvalue
margin without a determinant expansion.  It remains purely deterministic.

`InitializationOuterBiasFiberFiveGramDecomposition.lean` also records the
exact sum-to-Gram normalization.  Thus, once the common-fiber independent law
is applied, no additional scaling lemma is needed to state an entrywise tail
for the actual five-mode Gram.

`InitializationOuterBiasFiberFiveGramTail.lean` now makes that final
algebraic transfer: both one-sided fixed-fiber Hoeffding bounds are stated for
width times the literal Gram entry itself.  The economic next step is not more
row algebra, but conditional-kernel integration coupled to one genuine
uniform population-margin lemma.  Once those inputs exist, the already
compiled finite `5 × 5` union and perturbation interfaces finish the
finite-dimensional probability closure without determinant calculations.

`InitializationOuterBiasFiberParametricConditionalLaw.lean` supplies the
kernel half of that next step for every jointly measurable fiber functional.
Thus the remaining probability-side interface is sharply limited to
measurability of the named centered Gram deviation and a fiberwise tail
uniform on a stated environment event; no new disintegration construction is
needed.

`InitializationOuterBiasFiberFiveCenteredMeasurability.lean` now discharges
that measurability interface and packages the two fiberwise tails for a named
centered deviation.  The next unresolved premise is mathematical rather than
structural: evaluate or uniformly lower-bound the corresponding population
five-mode Gram on a sufficiently likely environment event.

`FiniteFiveGramEntrywiseUnion.lean` also supplies the exact `25`-term
bad-event union and its entrywise complement.  Once a uniform tail is
integrated, the remaining finite-dimensional route is simply the already
compiled union followed by the `5ε` perturbation margin; there is no need for
determinant algebra or a separate simultaneous-event construction.

`InitializationOuterBiasFiberFiveGramCenteredIdentity.lean` aligns the named
centered variable with the literal Gram entry.  Accordingly the eventual
kernel-integrated tail can be stated directly for the true width-normalized
five-mode Gram, with its product-phase population center left explicit until
the analytic margin is proved.

`InitializationOuterBiasFiberFiveCenteredConditionalLaw.lean` now supplies
the exact regular conditional distribution for this statistic.  The next
module can therefore apply the existing event-local kernel integration lemma
to a measurable environment event carrying a uniform fiber tail, rather than
rebuilding a conditional-law argument.

`FiniteFiveGramTwoSidedUnion.lean` completes the finite two-sided ledger:
once common one-sided entry tails are available, the literal absolute
five-by-five deviation event costs exactly `50` such charges.  This leaves
only the analytic uniform population-margin event and its probability; the
finite concentration bookkeeping no longer needs new ideas.

`InitializationOuterBiasFiberFiveInitializedMeasurability.lean` supplies the
remaining initialization-law measurability interface through the already
proved conditional distribution.  The next economical theorem should consume
a stated uniform fiber-tail hypothesis on a measurable environment event;
attempting to prove that hypothesis by more measure-theoretic rewriting would
not address the actual analytic population-margin gap.

### Fiberwise simultaneous tail and margin-event closure

`InitializationOuterBiasFiberFiveGramEntrywiseTail.lean` now consumes the
twenty-five existing fixed-fiber scalar tails directly.  For the matrix of
centered, width-rescaled Gram entries it gives the exact fixed-fiber failure
charge
`50 * exp (-epsilon^2 / (2 * sum_k boundedIntervalSubgaussianVariance (-1) 1))`.
There is no new row algebra or determinant calculation left in the finite
concentration step.

`FiniteFiveGramMarginEvent.lean` records the matching deterministic event
closure.  Given a population quadratic margin and the simultaneous entrywise
estimate, failure of the transferred `gamma - 5 * epsilon` margin is contained
in the same entrywise bad event; PSD additionally gives the eigenvalue form.
This keeps the random estimate and deterministic perturbation loss in one
literal event ledger.

The remaining next theorem is now sharply specified: expose a finite/s-finite
instance for the parametric outer-bias kernel (or prove a specialized
integration lemma without unfolding its map), integrate this centered
fiberwise tail, and prove a measurable environment event on which the
unscaled fiber population Gram has a useful uniform lower margin.  The first
item is an infrastructure issue; the population-margin construction and its
probability are the substantive analytic gap.  Only after both are present can
the `50`-charge event feed the `5 * epsilon` spectral margin and then the
first-kick shell/chord route.

### Literal fiber-Gram margin closure

`InitializationOuterBiasFiberFiveGramFiberMargin.lean` completes the finite
fixed-fiber chain without any additional probability estimates.  The
width-rescaled literal row Gram minus its matrix of product-phase means is
proved exactly equal to the centered matrix already controlled by the
`50`-charge tail.  Thus a supplied quadratic lower bound for that fiber-mean
matrix gives the literal empirical `gamma - 5 * epsilon` lower margin, and
failure has the same Hoeffding charge.

`InitializationOuterBiasFiberParametricKernelMarkov.lean` now exposes the
Markov, hence finite and s-finite, structure of the exact parametric kernel.
This removes the missing-instance obstruction to using the standard
conditional-tail integration theorem.  A direct concrete implementation was
attempted and removed when map-event conversion reached the 200,000-heartbeat
limit; the next implementation task is therefore a short, separately
factored ENNReal kernel-event lemma that avoids those raw `Measure.real` and
map-preimage reductions.  This remains implementation work, distinct from the
genuine analytic task of constructing a sufficiently likely environment event
with a useful uniform fiber-mean margin.

### Initialized centered entry tail

The kernel event conversion is now factored and compiled.  The uniform
conditional-tail corollary, the two ENNReal fiber-kernel bounds, and the
Markov outer-bias kernel yield unconditional upper and lower Hoeffding tails
for each actual initialized centered five-mode entry.  This removes both the
missing-instance and heartbeat obstacles from the one-entry integration step.

The next finite probability step is only a literal `Fin 5 × Fin 5` union for
the initialized centered matrix.  It must retain the environment-dependent
fiber mean as its center.  The following, genuinely analytic, step is to
construct a sufficiently likely environment event on which that mean matrix
has a useful uniform quadratic lower bound.  Only then can the compiled
`5 * epsilon` transfer give a global spectral margin for the uncentered Gram.

### Initialized simultaneous centered-entry tail

The initialized finite union is now compiled in native `ENNReal`.  The
generic `FiniteFiveGramEntrywiseUnionENNReal.lean` interface costs `25 * c`
for one uniform entry charge, and the actual initialized centered event costs
`50` such one-sided Hoeffding charges.  Its center is deliberately still the
exact product-phase fiber mean determined by the non-bias initialization
environment.  A frozen event alias keeps this literal MMNN union inexpensive
to elaborate while the proof explicitly unfolds it before applying the
standard finite union bound.

The remaining probability-side work is no longer a finite-union issue.  The
next meaningful theorem must construct a measurable, sufficiently likely
environment event on which the fiber-mean `5 × 5` Gram matrix has a useful
uniform quadratic lower bound.  On that event the existing `5 * epsilon`
perturbation interface transfers the compiled centered tail to an uncentered
spectral margin.  No deterministic population centering, lower margin,
spectral event, first-kick conclusion, or main theorem follows from the new
union bound alone.

### Initialized dynamic fiber-mean margin ledger

The finite-dimensional splice is now compiled without additional analytic
assumptions.  `FiniteFiveGramDynamicCenterMarginEvent.lean` lets the center
matrix depend on the initialized sample, while
`InitializationOuterBiasFiberFiveInitializedGramMargin.lean` proves that the
actual width-rescaled Gram minus its exact random fiber mean is precisely the
frozen centered-entry union.  The existing unconditional `50`-charge tail
therefore controls that actual dynamic-center event directly, not merely an
abstract centered matrix.

For any explicitly supplied environment event `E` on which the random
fiber-mean matrix has quadratic lower margin `gamma`, the compiled ledger is

```text
P(actual Gram fails the gamma - 5 * epsilon margin)
  <= 50 * exp (-epsilon^2 / (2 * sum_k variance_k)) + P(Eᶜ).
```

The exact frozen event is also null measurable under the initialization law.
This completes the finite union/perturbation/probability bookkeeping and
locates the missing analytic tail exactly: construct an appropriate measurable
event `E`, prove the fiber-mean lower margin on `E`, and bound its complement.
Nothing in this ledger supplies those three inputs, a deterministic population
center, or any downstream first-kick or main-theorem conclusion.

### Canonical fiber-margin event and coefficient cleanup

The random fiber-mean lower-margin input now has one canonical, measurable
form.  `InitializationOuterBiasFiberFiveInitializedFiberMeanMarginEvent.lean`
defines the literal event on which every quadratic form of the exact
initialized fiber-mean matrix is at least `gamma` times the Euclidean square.
Its measurability follows from closedness in finite matrix space, and the
dynamic Gram ledger is specialized to the complement of exactly this event.
`InitializationOuterBiasFiberFiveFiberMeanPSD.lean` further shows that the
fiber mean is positive semidefinite as an integral of positive-semidefinite
row Grams.  A quantitative positive lower margin and a probability bound for
the event's complement remain the genuine analytic task.

There is also a small independent simplification on the direct-Taylor
determinant route.  The positive residual-local PL constant already forces
the determinant coefficient in `qTail` to be nonnegative.  The canonical
log-degree hitting wrapper now derives that sign rather than assuming it.
This saves one scalar premise but does not address the fixed high target-Gram
lower tail or the uniform positive-time Taylor/PL tail.

### Nonvacuous self-determinant high-shell transport

The self-determinant high-shell route now uses the correct two-error
calibration.  A same-error entry-to-stopped-ball transport is vacuous once the
movement allowance is positive, so the new
`InitializationFullEntryCanonicalSelfDetDistinctInitialHighShellHitting.lean`
feeds the shell into the existing self-determinant route with initial relative
error `relativeError / 2`.  Its transport premise follows from the explicit
entry-ceiling and movement checks

```text
B + n * A + coefficientSum <= 3 * residualFloor / 2,
12 * movementCap <= relativeError * residualFloor.
```

Positive residual-local PL again discharges the redundant determinant
coefficient sign.  This is the shortest nonvacuous deterministic
stopped-trajectory handoff for the self-determinant alternative; it does not
estimate the high shell, make `qTail` uniform, prove a positive determinant
tail, or address the constant-target branch.  The mainline analytic route
therefore remains the target-independent fiber-mean margin and its tail.

### Two-sided scalar concentration

`FiniteEmpiricalMeanHoeffdingTwoSided.lean` now obtains the lower tail at the
same proxy by the economical transformation `X ↦ -X`.  A future covariance
entry proof can therefore combine two compiled one-sided estimates instead of
duplicating the MGF calculation.  The remaining work is still genuinely MMNN
specific: a shared conditional row family, coefficient bounds, a finite union
and perturbation transfer, and a positive population margin.

### Fiber-mean determinant reduction and analytic pivot

The existing exact outer-bias fiber route now has a fully explicit finite
reduction.  The fiber mean is positive semidefinite, its trace is at most
`5 * n`, and the reusable five-dimensional spectral theorem turns

```text
delta <= det(M_e)
```

into the lower quadratic margin `delta / (5 * n)^4`.  The initialized ledger
therefore has the literal form

```text
P(actual Gram misses the transferred margin)
  <= 50 * exp(-epsilon^2 / (2 * sum_k variance_k))
     + P(det(M_e) < delta).
```

The determinant event is measurable.  No lower-tail estimate for it is
claimed.  In fact, a fiber frozen at an arbitrary outer-weight environment can
be rank-deficient, so a uniform positive determinant is structurally false.
This reduction records exactly why extending the outer-bias-only fiber route
is not the economical globalization path.

The next analytic mainline should instead freeze only the common hidden/non-
outer-row environment and retain each complete outer row `(W_k, B_k)` as an
i.i.d. variable.  The empirical five-mode Gram can then be centered at its
deterministic-given-environment population matrix, so 25 bounded scalar
Hoeffding estimates control the actual matrix directly.  The remaining
substantive theorem is a high-probability strictly positive `Fin 5` margin for
that population matrix (the TeX `K_*`/finite-convergence argument), not a
fiber-mean complement tail.  The existing row-law and Gaussian phase modules
provide ingredients but not this combined-row concentration or population
strictness theorem.

### Common-environment complete-row product fiber

`InitializationOuterFeatureMatrixConditionalLaw.lean` now supplies the exact
probabilistic base for that mainline.  The union of all outer-bias and
outer-weight coordinates is separated from one common complementary tuple;
the resulting complete matrix of pairs `(B_k, W_k)` is independent of that
tuple.  Its conditional kernel is constant and is identified with the finite
product of its row-pair marginals.  The row-pair family is therefore an
`iIndepFun` family under the initialization measure, not merely a collection
of incompatible one-row conditional laws.

The proof is deliberately economical: it reuses the already compiled product
law of the full bias vector and that of the full outer-weight matrix, then
uses Mathlib's `arrowProdEquivProdArrow` measure-preserving equivalence to
reshape their product into a product of complete-row laws.  No custom
grouping theorem for disjoint scalar coordinate blocks is introduced.

The next implementation step is now clear and finite-dimensional.  Define
the literal five-mode Gram entry as a measurable bounded function of the
common environment and one complete row, invoke this `iIndepFun` law for its
25 entries, and center at the corresponding complete-row population Gram.
The remaining mathematical bottleneck is then the TeX `K_*`/
finite-convergence argument proving a high-probability strictly positive
`Fin 5` margin for that population matrix.  This product-law milestone does
not itself prove the bounded summands, their Hoeffding tails, that population
margin, a first-kick conclusion, or the unconditional main theorem.

### Complete-row population determinant reduction

The finite bridge to the TeX population-strictness argument is now complete.
The actual initialized normalized Gram is definitionally the width-scaled
five-mode row Gram, and its deviation from the complete-row product mean is
the dynamic-center deviation already controlled by the 25-entry Hoeffding
union.  This reuses the existing dynamic-center ledger rather than introducing
an additional matrix perturbation proof.

For every fixed common environment, the product population mean is formally
positive semidefinite: its quadratic form is the integral of the quadratic
forms of the pointwise normalized row Grams.  Its trace is at most `5 * n`.
The existing generic `Fin 5` spectral result therefore converts

```text
delta <= det(M_env)
```

into the quantitative quadratic lower bound

```text
(delta / (5 * n)^4) * ||x||^2 <= x^T M_env x.
```

The determinant function and its threshold event are measurable.  Combining
the preceding deterministic implication with the dynamic-center ledger gives

```text
P(actual Gram misses delta / (5 * n)^4)
  <= 50 * exp(-epsilon^2 / (2 * sum_k variance_k))
     + P(delta > det(M_env)).
```

This is deliberately a reduction, not a claimed lower-tail theorem.  The
irreducible next analytic module must extract from the manuscript's
`K_*`/finite-covariance convergence argument a concrete positive `delta` and
a high-probability common-environment event on which the complete-row product
mean has determinant at least `delta`.  Once that is supplied, no new
entrywise concentration, PSD, trace, spectral, or event-measurability proof
is needed to transfer it to the actual initialized Gram.

### Complete-row centered concentration and finite union

The complete-row probability plumbing is now finished economically.
`InitializationOuterFeatureMatrixFiberFiveCentered.lean` centers every
width-rescaled five-mode entry at the exact product law of the complete rows,
and proves the centered statistic is a sum of bounded independent row terms.
It reuses the existing two-sided finite Hoeffding theorem rather than proving a
new concentration inequality.

`InitializationOuterFeatureMatrixFiberFiveConditionalLaw.lean` maps this row
product law through the jointly measurable centered statistic and proves its
conditional distribution given the common environment.  The kernel is Markov.
The fixed-fiber and integrated ENNReal tails are then compiled in the two
following modules, and `InitializationOuterFeatureMatrixFiberFiveInitializedEntrywiseTail.lean`
takes the literal `Fin 5 × Fin 5` union.  The final bound is the expected
`50 * exp(-epsilon^2 / (2 * sum_k variance_k))` charge for the absolute
entrywise centered event.

This closes finite concentration around the exact common-environment-dependent
population matrix.  It does not establish a deterministic center, a positive
population margin, a spectral event, a first-kick conclusion, or the main
theorem.  The next genuine theorem remains the TeX `K_*`/finite-convergence
argument: construct a sufficiently likely common-environment event on which
that complete-row population matrix has a strictly positive `Fin 5` quadratic
margin.

### Complete-row statistic interface

The next finite interface is now compiled in
`InitializationOuterFeatureMatrixReassembly.lean` and
`InitializationOuterFeatureMatrixFiberFiveCoefficient.lean`.  The former
reassembles every raw initialization sample from the common environment and
its complete row array `(B_k, W_k)`, and proves row-locality of the literal
outer sine feature.  The latter uses a constant-row reassembly to name the
actual five-mode coefficient of one complete row.  This avoids a duplicate
integral-measurability proof while retaining both the random outer phase and
the random outer weights in the row variable.

For each pair of test indices it now supplies the literal normalized summand

```text
n * c_i(B_k, W_k) * c_j(B_k, W_k),
```

its `[-1, 1]` bound, its equality with the raw initialized coefficient, and
the exact `iIndepFun` theorem under the complete-row product law.  Thus the
next module can define the product-kernel center and apply the existing finite
Hoeffding theorem entrywise; no frozen-outer-weight determinant claim is
needed or justified.  After that finite plumbing, the irreducible analytic
obligation is the TeX `K_*`/finite-convergence proof of a sufficiently likely
strictly positive complete-row `Fin 5` population margin.

### Complete-row reference-convergence splice

The determinant event can now be replaced, without introducing a matrix norm,
by the exact finite convergence event supplied by the manuscript.  Continuity
of `det` on real `Fin 5` matrices produces 25 positive coordinate tolerances
around every reference `A` with `0 < det A`; entrywise closeness then gives
`det A / 2 <= det(M)`.  The complete-row mean reference event is measurable,
and the existing centered union ledger consequently yields

```text
P(actual Gram misses det(A) / (2 * (5 * n)^4))
  <= 50 * exp(-epsilon^2 / (2 * sum_k variance_k))
     + P(M is not entrywise close to A).
```

This is the narrowest remaining analytic interface.  It still requires a
reference covariance with positive determinant and the TeX finite-covariance
convergence tail for its 25 entries.  It neither proves either requirement nor
the unconditional main theorem.

### Canonical complete-row population reference

`InitializationOuterFeatureMatrixFiberFivePopulationReference.lean` removes an
otherwise avoidable choice from the reference-convergence interface.  It defines
the finite reference matrix to be the unconditional expectation of the
environment-dependent complete-row population mean, and proves entrywise that
this is the same as the unconditional expectation of the actual normalized
five-mode Gram.  The proof reuses the exact independent complete-row product
law and Mathlib Fubini; boundedness of the existing row summands supplies the
needed integrability directly.

This is an identification theorem only.  It does not calculate the reference
as the manuscript's limiting `K_*`, establish a positive determinant, or prove
the common-environment convergence tail.  The next economical proof target is
therefore a finite, quantitative comparison of this named reference with the
TeX covariance calculation, followed by its 25-entry probability estimate.

### Hermitian population-reference structure

The named unconditional reference is now proved Hermitian by integrating the
already established pointwise Hermitian identity of every complete-row fiber
mean.  This makes the reference compatible with the existing finite spectral
API without a duplicate covariance computation.  It does not add a positive
eigenvalue or determinant claim: the TeX limiting-kernel identification and
finite-covariance convergence tail are still the sole route to that margin.

### Positive-semidefinite population reference

The same named reference is now formally positive semidefinite.  Its finite
quadratic form is pushed through the unconditional expectation using Fubini,
then bounded below by the integral of the already available fiberwise PSD
quadratic forms.  This reuses the complete-row summand integrability proved
for the canonical-reference identity, rather than duplicating a boundedness
or covariance argument.

This is the end of the free finite-dimensional structure: Hermitian and PSD
do not yield a strict lower eigenvalue.  The next economical target is the
analytic `K_*` comparison that supplies a strictly positive determinant (or
quadratic margin) for this exact reference, followed by the manuscript's
finite common-environment 25-entry convergence tail.  Those two inputs plug
directly into the existing determinant-continuity and centered-union ledger;
without them, no unconditional initialized margin or main theorem follows.

### Population-reference trace cap

The unconditional reference now carries the quantitative trace bound
`trace(reference) <= 5 * n`.  This is obtained by moving the finite diagonal
sum through the same unconditional integral and applying the fiberwise trace
bound pointwise.  Together with its Hermitian and PSD structure, it completes
all presently available free finite-dimensional inputs to the existing
determinant/trace spectral API.

The missing input remains strictly analytic: a positive determinant or a
positive lower-eigenvalue margin for this exact reference, with the
finite-covariance convergence tail needed to reach it with the required
probability.  The trace cap cannot replace that strictness result.

### Canonical reference-to-empirical margin splice

The final finite reduction now names no arbitrary covariance.  If the exact
unconditional complete-row reference has positive determinant, its compiled
PSD and trace bounds give the deterministic margin
`det(reference) / (5 * n)^4`.  Determinant continuity then supplies entrywise
tolerances around this same matrix, and the existing centered 25-entry union
gives the initialized empirical-margin bound with only the complement of that
canonical convergence event as an additional charge.

Consequently the remaining proof obligation is precisely the manuscript's
analytic one: prove strict positivity of this named reference and bound the
common-environment probability that its fiber mean misses the corresponding
finite entrywise neighborhood.  Neither fact follows from PSD or the trace
cap alone.

### Canonical reference strictness formulation

For the PSD canonical reference, no independent sign argument is needed.
Mathlib identifies positive definiteness with nonzero determinant, and PSD
then makes that determinant positive.  Thus the desired analytic proof can be
stated in its natural injectivity form: exclude a nonzero five-mode vector in
the reference kernel.  Once that is proved, the determinant-continuity and
centered-union theorem already yields the exact initialized empirical-margin
ledger.

The unresolved work remains substantive: prove that injectivity for the
actual reference and establish the finite common-environment convergence
probability.  This reformulation does not weaken either requirement.

### Complete-row boundedness prerequisite

The exact complete-row fiber mean and its canonical unconditional reference
now have the uniform coordinate bound `|M[i,j]| <= n`.  This is obtained from
the existing pointwise `[-1, 1]` row-product bound and integration, without a
new covariance expansion.  It gives the boundedness side condition needed by a
quantitative common-environment covariance argument.

It does not yield any decay with width or inner dimension, and therefore is
not itself a covariance-convergence tail.  The next substantive analytic
module must still prove the TeX finite `K_*` comparison: a sufficiently likely
event on which the fiber mean is entrywise close to the named reference, plus
the reference injectivity certificate.  Those are the only missing inputs to
the compiled determinant-transfer ledger.

### Canonical reference energy-support criterion

The strictness side of that ledger is now reduced to one precise analytic
statement.  For every nonzero `x : Fin 5 -> R`, prove that the common-
environment fiber set on which

```text
x^T fiberMean(z) x > 0
```

has positive measure.  The compiled bridge integrates the nonnegative
fiberwise quadratic form, invokes Mathlib's
`integral_pos_iff_support_of_nonneg`, and concludes that the named canonical
reference is positive definite; `PosDef.det_pos` then gives the determinant
required by the margin ledger.  This is the finite measure-theoretic form of
the manuscript's intended `K_*` injectivity argument.

It does not prove the displayed positive-support premise.  The next economic
analytic module must derive it by retaining the common environment while
integrating the outer phase and Gaussian outer row, then separately prove the
finite common-environment covariance tail.  Reapplying the already compiled
outer-row Hoeffding bound cannot fill that gap, because it only concentrates
the empirical Gram around its environment-dependent fiber mean.

### Hidden-row quadratic lower tail

The first missing Gaussian concentration primitive is now concrete.  For every
deterministic coefficient vector, the sum over hidden rows of the squared
weighted Gaussian linear forms has its exact Chernoff lower tail, obtained by
combining the existing independent-row Laplace product with Mathlib's scalar
MGF bound.  The same statement is transported through the fixed-uniform-block
hidden-coordinate chord kernel, so its variance profile is the literal finite
sine-chord energy.

This is deliberately a fixed-block, fixed-chord result.  It neither supplies
a source mesh nor controls the random common environment.  The next economic
bridge must retain that environment while integrating the outer phase and
Gaussian outer row to derive a conditional covariance formula for the
complete-row fiber mean.  The new quadratic tail then controls its
hidden-coordinate energy factor; only after a finite source mesh and union
can it become the missing 25-entry common-environment convergence estimate.

### Fixed-fiber outer-row covariance

The first conditional covariance calculation is now compiled.  With the
common hidden and non-row outer coordinates fixed, averaging a single outer
phase and its Gaussian outer-weight row gives exactly one half times the
Gaussian damping factor of the squared fiber-hidden-coordinate chord.  The
proof reuses the phase-product identity and the existing parametric Gaussian
law, so no new integration theory was added.

This is the missing conditional orientation that the raw unconditional
covariance formula cannot provide, but it is only one row and two fixed source
points.  The next economical closure is a finite source-test Fubini/reassembly
lemma for this identity, followed by the hidden-row quadratic tail on a finite
mesh and a union bound.  It must retain the common environment until the
resulting 25-entry fiber-mean convergence event has been proved.  Separately,
the positive-energy-support condition still has to be established for the
canonical five-mode reference.

### Fiber hidden-chord conditional law

The hidden chord in the fixed-fiber covariance identity is now named as a
measurable common-environment observable.  Evaluated at a raw initialization
sample it is definitionally the literal initialized hidden-coordinate chord,
and conditional on the uniform fixed block it has the already compiled
parametric Gaussian hidden-chord kernel.  Consequently the row covariance and
the hidden-row Chernoff estimate now apply to one exact quantity.

This removes a coordinate-model mismatch but does not make the Chernoff bound
uniform in source points.  The next analytic work is still to obtain a
uniform-block lower chord estimate on a finite source mesh, integrate its
conditional tail, and use a source-test Fubini/reassembly calculation to
control the five-by-five fiber mean.  Those steps, together with reference
strictness, are required before the final initialized margin ledger applies.

### Fixed-fiber source covariance

The source-test reassembly step is now exact at the individual-row level.  For
each of the 25 five-mode pairs, bounded Fubini converts the normalized row
expectation into the double source integral of the common-environment Gaussian
hidden-chord kernel; no unproved interchange is left in this finite source
calculation.

The economical remaining route is to use this formula only at a finite source
mesh, combine the existing conditional hidden-chord law and quadratic Chernoff
bound to control the kernel there, and then prove a deterministic quadrature
or modulus bridge for the five fixed tests.  A mesh union alone is not a tail
for the continuum source integral.  The proof must still supply that bridge,
the resulting 25-entry common-environment covariance convergence estimate,
and the separate positive-energy-support certificate for the canonical
reference before the compiled determinant-transfer ledger can close the main
theorem.

### Fixed-fiber five-mode mean source kernel

The entire 5-by-5 fiber mean now has the desired common-environment source
representation: each entry is width times a double source integral of the
Gaussian damping kernel.  This removes the product-row reassembly gap and
makes clear that all remaining randomness in the fiber mean is carried by the
hidden-coordinate chord observable.

The next analytic task cannot be replaced by another algebraic Fubini step.
It must prove a quantitative finite-source approximation for these integrals
and a high-probability common-environment bound on the corresponding kernel
entries.  The existing fixed-block hidden-row Chernoff estimate is one input,
but a deterministic modulus or quadrature estimate and a mesh union are still
needed.  Independently, a positive-energy-support argument must make the
canonical reference strictly positive definite.

### Fixed-fiber Gaussian-kernel stability

The source integrand is now a named common-environment Gaussian kernel with
proved source measurability and range `[0, 1/2]`.  The complete fiber mean is
also stable under a uniform two-source kernel replacement: for every one of
the 25 five-mode entries, a kernel sup-error `epsilon` gives mean-entry error
at most `n * 4 * epsilon`.  This is a deterministic theorem, with explicit
integrability premises for the two weighted source integrands.

Thus the next analytic work has a narrow, non-circular target: prove a
measurable high-probability uniform approximation of this exact kernel (or a
quadrature theorem with an equivalent weighted-integral error) from a finite
source mesh, its deterministic modulus, and the conditional hidden-chord
tail.  A mesh union by itself remains insufficient, and neither reference
strictness nor the common-environment covariance tail is yet proved.

### Deterministic Gaussian-chord population reference

`InitializationOuterFeatureMatrixFiberGaussianChordReference.lean` now
defines the canonical deterministic source kernel by averaging the exact
common-environment Gaussian chord kernel over the actual initialization law.
It proves source measurability, the range `[0, 1/2]`, weighted five-mode
integrability, and a Fubini identity: every deterministic five-mode
population-reference entry is width times the source integral of this
averaged kernel.  The fixed-fiber identity is also available directly over
the two-source product measure, so the interchange uses one bounded joint
integrability estimate rather than a second ad hoc source calculation.

This identifies the precise deterministic centre that the missing analytic
tail must approximate.  It does not identify it with the manuscript's
limiting `K_*`, prove its strict positivity, provide a source modulus or
quadrature estimate, or prove any high-probability common-environment tail.
The economic next theorem is still a finite source-mesh approximation with a
deterministic continuum bridge, followed by the 25-entry probability union;
the separate positive-reference certificate remains indispensable.

### Raw covariance identification for the Gaussian-chord reference

The deterministic Gaussian-chord reference has now been identified exactly
with the raw same-row initialized outer-feature covariance.  The proof uses
the already formalized independence of a complete outer row from its common
environment, one bounded product-measure Fubini interchange, and the existing
fixed-fiber Gaussian covariance formula.  Consequently the established
fixed-block quadratic lower profile transfers directly to the reference
kernel, with no duplicate covariance calculation.

This is an economical algebraic reduction, not the missing analytic tail.  It
does not establish strict positive definiteness of the five-mode reference,
control its random common-environment fiber mean, provide a finite source mesh
or continuum modulus, or prove the 25-entry probability union.  Those are
still the next substantive prerequisites before determinant transfer can enter
the unconditional theorem.

### Compactified Gaussian-chord continuum bridge

The deterministic continuum bridge is now compiled.  On the simultaneous
unit-frequency support and a common hidden-row energy cap `tau`, the actual
fixed-environment Gaussian chord kernel has source-square modulus
`outerWeightVariance * r * n * tau`; the endpoint grid therefore contributes
at most the same coefficient times `4 / N`.  This uses finite
Cauchy--Schwarz and the mean-value theorem, rather than a source Taylor
expansion or an unbounded-domain argument.

The next economical gap is consequently narrow: prove a two-sided
finite-grid concentration estimate for this kernel around its deterministic
reference, then union it over the finite grid and use the compiled continuum
error.  The current lower quadratic Chernoff theorem cannot provide that
two-sided grid comparison.  Neither the mesh modulus nor a pointwise kernel
lower bound proves the five-mode reference strictly positive definite.

### Positive hidden-row quadratic transform and upper tail

The fixed-coefficient Gaussian energy now has its exact positive-Laplace
counterpart.  The scalar transform is valid strictly below the threshold
`c * variance < 1`, and its integrability is formalized rather than inferred
from the integral formula.  Transport through one initialized hidden row and
the independent product of `r` rows gives a short invocation of Mathlib's
upper Chernoff inequality for the literal sum of squared weighted hidden
linear forms.

This removes the one-sided obstruction in the finite Gaussian primitive, but
it does not make the coefficient vector deterministic after conditioning on
the common uniform block.  The next economical analytic module must first
state and prove the conditional fixed-block version, then supply a
high-probability lower profile for the uniform block on the finite source
mesh.  Combining that profile with both Chernoff directions can give the
needed two-sided mesh comparison; the existing deterministic continuum
modulus then transfers it to the source integrals.  The strict-positive
reference certificate remains independent of this concentration route.

### Conditional Gaussian-chord law and two-sided hidden-energy tails

The exact actual Gaussian-chord observable is now explicitly conditioned on
the common uniform block.  Its kernel is the measurable image of the existing
conditional hidden-chord vector kernel, and its fixed-block mean is the
already available finite Gaussian product.  The positive Chernoff result has
also been transported through this conditional vector law, so the fixed-block
hidden energy has both lower and upper variance-sensitive tails.

This closes the conditional Gaussian layer, not the common-environment
concentration layer.  The coefficient variance remains the empirical average
of bounded sine-square summands in the independent uniform coordinates.  The
next economic target is a two-sided Hoeffding bound for that exact empirical
profile at one source pair, then a finite-pair union.  Those profile and
hidden-energy events can then feed the Gaussian-chord kernel comparison on
the endpoint mesh; the deterministic continuum bridge will extend it away
from the mesh.  The separate strict-positive reference certificate remains
necessary for the final margin.

### Uniform-block empirical sine-chord profile concentration

The random uniform fixed block now has the missing independent-summand
primitive.  Each hidden-neuron sine-square chord summand depends only on its
own frequency/phase pair.  A finite-product `curry` calculation, reusing the
existing raw coordinate law, establishes full joint independence of these
blocks; it is not inferred from pairwise independence.  The summands are
measurable and pointwise in `[0,4]`, so the pre-existing Hoeffding upper and
lower theorems give a two-sided tail for their empirical sum about its literal
finite population mean at every fixed source pair.

The next economical theorem is not another raw-coordinate concentration
argument.  It must transfer this profile tail through the explicit nonlinear
conditional Gaussian product and compare the resulting deterministic center
with the exact averaged Gaussian-chord reference.  Once that one-pair kernel
tail is exact, use a finite endpoint-grid union and the already compiled
actual-kernel continuum modulus to control source integrals.  The final
strict-positive reference certificate remains an independent required branch.

### Uniform-block Gaussian-chord profile and reference bridge

The conditional Gaussian product has now been packaged as an antitone scalar
function of the literal empirical sine-square profile.  The existing
two-sided profile Hoeffding tail therefore gives a checked interval for the
actual conditional Gaussian-chord mean without proving a derivative bound.
Moreover, reusing the already compiled raw same-row covariance identity shows
that the deterministic Gaussian-chord reference is exactly the initialization
expectation of that profile.

The next economical gap is consequently precise: derive a one-pair tail
around that expectation from the current profile interval, by proving the
needed quantitative comparison of its endpoints with the exact expected
profile.  No new conditional-law or covariance calculation is needed.  Only
after that comparison should the work branch to a finite source-grid union and
the existing continuum modulus; strict positivity of the deterministic
reference is still a separate analytic certificate.

### Fixed-pair Gaussian-chord reference tail

The one-pair centering gap is now closed.  A generic bounded-exceptional-set
integral lemma shows that a `[0, C]` profile lying in `[a, b]` outside an event
of probability at most `delta` has expectation in
`[a - C delta, b + C delta]`.  Applied with `C = 1 / 2`, the exact
reference-as-expectation identity centers the conditional Gaussian-chord
profile at the deterministic reference.  The compiled strict tail has radius
equal to the existing nonlinear profile interval width plus half the
Hoeffding charge.

The next economical branch is now finite-dimensional: take a finite source
grid union of this literal one-pair tail and combine it with the existing
continuum modulus.  That still controls the conditional mean profile rather
than the actual fixed-environment chord, so the conditional Gaussian tail and
the required source-test reassembly must be connected explicitly.  Strict
positivity of the deterministic reference remains a separate analytic
certificate.

### Finite source-grid Gaussian-chord profile tail

The one-pair reference tail is now unioned literally over every ordered pair
of sites in a finite source set.  The generic finite-source-grid union API
gives the double sum of the unchanged fixed-pair Hoeffding charges; collapsing
the constant sum gives `sites.card^2` charges.  For the installed
compactified source mesh this is exactly `(N + 1)^2` charges, by its existing
cardinality theorem.

This is intentionally a finite-grid result for the conditional mean profile,
not for the actual fixed-environment Gaussian chord.  The new actual-chord
transport module uses `HasCondDistrib` to charge the exceptional profile event
and gives a one-pair unconditional high-tail bound for the literal initialized
Gaussian chord.  Its reference specialization has the exact charge
`HoeffdingFailure + 2 * exp (outerWeightVariance * threshold / 2) *
(reference + profileRadius)`.

`InitializationOuterFeatureMatrixFiberGaussianChordHighTailGrid.lean` now
also unions that literal actual event over every ordered pair in a finite
source set.  Its named pair-dependent charge is exactly the fixed-pair
Hoeffding failure plus the conditional Gaussian transfer charge, and the
generic source-grid API gives their literal double finite sum without a loose
uniform surrogate.

`InitializationOuterFeatureMatrixFiberGaussianChordHighTailMesh.lean` now
performs that compatibility step.  The unit-frequency support holds almost
everywhere and so incurs no charge; outside the all-hidden-row energy tail,
the existing modulus transfers the compactified mesh tail to every source
pair.  The resulting unconditional continuum event is bounded by the literal
pair-dependent grid sum plus `2 * r * n * exp (-3 * tau / 2)`.

This remains only a one-sided upper-tail route.  The next genuine analytic
task is to turn it into the source-integral/covariance comparison needed for a
positive deterministic reference margin.  Scalar strict positivity of the
Gaussian-chord reference is now compiled from its fixed-block quadratic lower
profile, but it is not a five-mode positive-definiteness or determinant-margin
theorem.  The remaining covariance/margin analysis is therefore still an
independent required certificate.

### Strict scalar Gaussian-chord reference positivity

`InitializationOuterFeatureMatrixFiberGaussianChordReferencePositivity.lean`
proves that each averaged Gaussian-chord reference-kernel value is strictly
positive.  It reuses the raw-covariance identification and its existing
fixed-block quadratic lower profile; a finite product of positive reciprocal
square roots supplies the lower bound.  This economical scalar fact avoids a
duplicate integral or covariance proof.

It does not imply strict positive definiteness of the five-test source Gram
matrix: signed test functions and their linear dependences require a separate
quadratic-form or finite-minor argument.  Nor does it upgrade the available
one-sided actual-kernel high tail to the missing two-sided covariance
comparison.  Those remain the immediate analytic prerequisites for a usable
positive population-reference margin.

### Conditional Gaussian-chord lower tail

`InitializationUniformFixedBlockGaussianChordConditionalLowTail.lean` now
supplies the complementary fixed-block estimate.  A chord below the displayed
energy level forces a high hidden-chord energy, and the existing
positive-Laplace Chernoff theorem gives the corresponding product charge.
The hypothesis `c * variance < 1` is retained pointwise rather than hidden in
an unproved uniform constant.

The immediate uniformization is now compiled.  Since every sine difference
has square at most four, the common-block variance proxy is at most `4 / 3`.
At `c = 1 / 2` the positive-Laplace condition is automatic and the product is
bounded by `product_{i < r} (sqrt (1 / 3))⁻¹`.  The exact conditional law
therefore transports this to an unconditional fixed-pair lower tail for the
literal initialized chord, with charge
`exp (-threshold / 4) * product_{i < r} (sqrt (1 / 3))⁻¹`.

This is still not centered two-sided concentration: the lower tail is a
coarse energy-level bound, while the existing upper tail is profile/reference
dependent.  The next useful synthesis must union compatible upper and lower
levels on a finite source mesh, use the continuum modulus, and relate those
levels to the deterministic reference before a covariance comparison can be
claimed.

### Gaussian-chord lower-tail source grid

`InitializationOuterFeatureMatrixFiberGaussianChordLowTailGrid.lean` now
unions the unconditional lower tail over every ordered pair of a finite source
set.  Its bound is the literal double finite sum of the common lower-tail
charge, which keeps it compatible with a later joint source-grid event rather
than prematurely collapsing the mesh cardinality.

The remaining deterministic step is symmetric to the existing high-tail
continuum bridge: the source-square modulus must transfer nodewise avoidance
of the low event to a lower bound throughout the compactified square.  That
will still be an uncentered energy-level statement until thresholds are tied
quantitatively to the deterministic reference.

### Gaussian-chord compactified lower tail

`InitializationOuterFeatureMatrixFiberGaussianChordLowTailMesh.lean` now
completes that symmetric deterministic transfer.  On the almost-everywhere
unit-frequency support and outside the all-hidden-row energy tail, every
compactified source pair is bounded below by the low-tail grid level minus
the mesh excess `outerWeightVariance * r * n * tau * (4 / N)`.  The resulting
literal continuum exceptional event has exactly the double low-tail grid sum
plus the existing energy charge `2 * r * n * exp (-3 * tau / 2)`.

This closes the geometric grid-to-continuum step for the coarse lower tail.
The reference-level compatibility is handled separately by the next
fixed-pair tail module, but a deterministic source-integral bridge and the
five-mode covariance margin remain absent.  Strict positive definiteness of
that reference remains a separate certificate.

### Fixed-pair Gaussian-chord reference tail

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTail.lean` now
eliminates the former level-compatibility interface.  At every positive level
`u`, the explicit threshold `-(2 / outerWeightVariance) * log (2 * u)` maps
back to `u` under the Gaussian-chord energy-level function.  Scalar reference
positivity and a deviation strictly below the reference therefore select both
the upper and lower energy thresholds constructively.  The compiled result is
a literal tail for the absolute difference between the actual initialized
chord and its deterministic reference at one source pair.

This does not yet provide a useful uniform continuum covariance estimate.  The
finite-grid reference minimum has now discharged the pairwise positivity
condition, but the source-test covariance still needs a deterministic
quadrature or weighted-integral error.  That is the direct prerequisite before
the existing five-mode margin ledger can be applied.

### Reference-centered Gaussian-chord source grid

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGrid.lean`
now performs the finite union without losing the pairwise structure.  For any
finite source set and any nonnegative deviation lying strictly below every
reference value on its ordered grid square, the literal actual-chord
absolute-deviation event is bounded by the exact double sum of the compiled
fixed-pair charges.

This supplies the probability side of a finite reference-centered mesh
estimate.  It deliberately leaves the uniform reference lower level explicit:
turning scalar positivity into a chosen finite-grid minimum, and then proving
the deterministic quadrature or weighted-integral bridge to the five source
tests, are the next analytic obligations.  The five-mode positive margin and
the main theorem remain open.

### Positive Gaussian-chord reference grid minimum

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGridMinimum.lean`
now removes the final premise from the finite-grid probability statement.  It
takes the literal `Finset.min'` of the ordered-grid reference values; since
each scalar value is strictly positive, this minimum is positive too.  Half
that explicit minimum is below every grid reference value and hence supplies
the common deviation required by the reference-centered source-grid union.

The remaining gap is no longer a finite probability threshold.  It is the
deterministic bridge from this mesh estimate to the weighted source integrals
of the five tests, followed by a genuine five-mode positive margin.  Neither
is replaced by the finite-grid minimum, and the main theorem remains open.

### Reference-to-five-mode source-integral bridge

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveMean.lean`
now discharges the bookkeeping half of that bridge.  It identifies the
comparison integral in the existing uniform-kernel stability theorem with the
named population reference, so any uniform actual-versus-reference kernel
estimate produces the simultaneous entrywise bound `4 * n * epsilon` for the
five-by-five fiber mean.

The remaining analytic task is exactly to supply that uniform estimate (or a
directly sufficient weighted-integral/quadrature replacement) from the
reference-centered source-grid tail and a reference modulus.  After that, a
genuine five-mode positive margin and the first-hitting assembly are still
needed; this interface does not establish any of them.

### Compactified Gaussian-reference tail

That uniform reference-centered kernel event is now compiled.  The reference
modulus is obtained economically by averaging the existing actual-kernel
row-energy modulus: the good-set Lipschitz constant is unchanged, and the
only exceptional charge is the already available all-hidden-row-energy tail.
Combining it with the actual-kernel modulus and the finite ordered-grid tail
gives a compactified-square absolute-deviation event whose probability is the
literal double grid sum plus `2 * r * n * exp (-3 * tau / 2)`.

Thus no new quadrature argument is needed merely to pass from the grid to the
continuum.  The immediate integration task is a threshold wrapper that turns
avoidance of this compactified event into the uniform hypothesis of the
existing reference-to-five-mode entrywise bridge.  The central unsolved
analytic obligation is still a genuine quantitative positive margin for the
five-mode reference matrix; parameter/probability budgeting and the
first-hitting theorem depend on that margin and remain unproved.

### Reference-tail to five-mode entrywise event

The integration splice is now literal.  The weighted-integral stability lemma
was strengthened to use only the compactified source square, since the
normalized interval measure is supported on `[-1, 1]`.  Consequently the
complement of the compactified reference-tail event gives the simultaneous
entrywise covariance estimate `4 * n * (deviation + meshExcess)` for the
actual five-mode fiber mean.

For any supplied determinant-stability radii that strictly dominate that
explicit error, the tail complement is contained in the existing five-mode
reference-entrywise event.  Its complement is thus bounded by the exact
ordered source-grid charge already proved for the reference tail.  No new
union bound or quadrature estimate is introduced.

The remaining obstacle is substantive rather than bookkeeping: prove a
positive determinant (preferably a quantitative margin) for the deterministic
five-mode population reference and choose `N`, `tau`, and the deviation so the
displayed mesh error fits inside its stability radii while preserving the
probability budget.  Only then can this initialized covariance route feed the
concrete first-hitting certificate.

### Reference-tail to initialized five-Gram margin

The tail route now reaches the existing initialized five-Gram ledger.  A
real-probability form of the complete-row concentration result combines with
the literal inclusion from the reference-tail complement to the entrywise
determinant neighborhood.  Conditional on supplied stability radii and the
explicit mesh budget, the five-Gram quadratic margin is
`reference.det / (2 * (5 * n)^4)`, with failure charge the existing centered
row fluctuation plus the compactified reference-tail charge.

The next milestone is deliberately not another event rearrangement.  It is a
quantitative positive-determinant certificate for
`initializationOuterFeatureMatrixFiberFivePopulationReference`, followed by a
concrete selection of mesh and tail parameters that fits its stability radii.
That analytic certificate and the resulting probability budget are still
necessary before the first-hitting assembly can be formalized.

### Positive fiber-determinant witness

The strict-reference task now has a single finite witness formulation.  A
positive-measure event on which the fiber-mean five-by-five determinant is
above any positive threshold implies positive definiteness, and therefore a
strictly positive determinant, for the unconditional population reference.
The proof reuses fiber PSD and the existing integral support criterion; no
new covariance or concentration estimate is introduced.

The immediate analytic goal is now exact: establish positive probability for
`initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent delta` at one
explicit `delta > 0`.  A quantitative bound for that event, and then a mesh
and tail parameter choice compatible with its induced stability radii, remain
needed for the first-hitting theorem.

### Subunit fiber-determinant tail bridge

The probability threshold has now been connected to the strict-reference
route with no additional analytic construction.  If the real measure of the
complement of `initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
delta` is strictly below `1`, Mathlib's probability-complement identity gives
positive measure for the event itself.  The existing fiber-determinant witness
then gives a strictly positive determinant for the unconditional five-mode
population reference.

This does not establish the required subunit tail bound.  The remaining
analytic certificate must still exhibit an explicit `delta > 0` and prove
that complementary tail estimate, after which the existing determinant
stability and compactified reference-tail conditions still require a concrete
compatible parameter/probability budget.  The dynamics and first-hitting
parts are untouched.

### Actual row-Gram positivity witness

The raw finite row-Gram event now also reaches strict positivity of the
canonical reference without entering the circular reference-tail route.  The
actual normalized complete-row Gram is width times the source trigonometric
row Gram of the reassembled sample, and the canonical reference is its
unconditional expectation.  Since each actual Gram is PSD, a positive-measure
set on which its determinant is positive makes every nonzero five-mode
quadratic form positive on a set of positive measure; the integral is then
strictly positive.

Consequently it is enough, for strict reference positivity alone, to prove
positive probability for one explicit threshold event
`sourceTrigonometricFiveOutputAnalysisRowGramDetEvent delta` under the
non-amplitude environment law, with `delta > 0`.  This is the shared
non-circular analytic target for the raw first-hitting probability ledger and
the population-reference route.  It remains only an interface: no lower bound
for that probability, quantitative determinant margin, compatible mesh/tail
budget, or dynamic first-hitting closure is yet proved.

### Raw row-Gram tail-to-margin interface

The raw event now has a direct probability form suitable for a future
analytic estimate: if its mapped real complement mass is strictly below `1`,
the event itself has positive measure.  Combined with a positive threshold,
this yields strict positivity of the canonical population determinant.  The
same event can then invoke the existing finite determinant-stability and
centered-row reduction, yielding the initialized five-Gram margin ledger.

Thus a proof of one literal raw row-Gram subunit tail would now close every
bookkeeping step from that tail through reference positivity and the finite
Gram margin.  It would still not establish the separate reference-convergence
tail, its mesh/parameter budget, or the stopped GD estimates required for the
main theorem.

### Supported raw row-Gram witness reduction

The raw route now also admits an economical qualitative entrance point.
`InitializationTrigonometricFiveGramRawWitness.lean` proves continuity of the
standardized source column, the five trigonometric analysis coefficients, the
raw row Gram, and its determinant in the finite non-amplitude environment.
Therefore any environment in the support of the mapped non-amplitude law with
strictly positive determinant has an open neighborhood on which the
determinant exceeds half its witness value.  By the defining support property,
that neighborhood has positive measure and is contained in the corresponding
closed determinant-threshold event.

This connects a single supported full-rank witness directly to strict
population-reference positivity through the existing actual-Gram bridge.  It
does not prove that such a witness exists or belongs to the support, and it
does not yield a quantitative probability, determinant margin, tail,
reference-convergence, or stopped-dynamics estimate.  Producing that supported
witness (or a literal subunit raw-tail estimate) remains the next analytic
obligation.

### Interior raw witness support closure

The support side of that witness has now been discharged for the literal
finite-product initialization law.  Interior points of both compact uniform
coordinates, all points of every nondegenerate Gaussian coordinate, their
finite product, and the continuous non-amplitude projection are handled in
`InitializationRawSupport.lean`.  Consequently an explicit tuple with inner
frequencies and phases in `(-1, 1)`, outer biases in `(-pi, pi)`, and positive
raw five-row determinant immediately supplies the supported witness required
by the preceding reduction.

This is intentionally not a positivity proof.  The economical next analytic
target is a concrete interior parameter tuple whose five output features have
linearly independent trigonometric analysis rows (for example, a controlled
near-identity hidden curve and five outer sine phases).  That construction
must still prove a nonzero raw determinant in Lean.  Quantitative tail,
reference-convergence, mesh-budget, and stopped-GD obligations remain
independent after the qualitative witness is obtained.

### Near-identity finite encoding

The suggested concrete construction is now encoded at width `5` and rank
`1`.  A compact inner frequency `epsilon`, zero inner phase, and one Gaussian
hidden weight `epsilon⁻¹` produce `sin (epsilon * x) / epsilon`; five outer
rows with phases `pi / 2, pi / 2, 0, pi / 2, 0` and frequencies
`0, pi, pi, 2*pi, 2*pi` approach the constant and first two real Fourier
modes.  The exact normalized source coefficient formula is checked, rather
than inferred from an informal feature diagram.

The economical remaining proof is finite.  The explicit `epsilon^2 / 6`
pointwise curve error already transfers to the five bounded source-test
coefficients.  Choose a sufficiently small positive `epsilon` for the 25
entrywise stability radii of the ideal Gram, use the existing determinant
stability theorem to obtain a positive raw determinant, and invoke the
interior-support closure.  This qualitative route proves strict reference
positivity only; it does not replace the independent quantitative raw tail,
reference convergence, mesh selection, or stopped-trajectory estimates.

### Width-five raw determinant closure

The finite step above is now complete for the literal `n = 5`, `r = 1`
model.  Rather than perturbing a quadratic Gram directly, the proof observes
that the source-analysis matrix is square at this width.  The diagonal ideal
matrix has positive determinant; a finite minimum over the 25 supplied
stability radii selects `epsilon` in `(0, 1)`; the actual matrix is then
invertible.  Its Gram determinant is the square of this determinant, and the
already checked interior-support implication gives strict positivity of the
canonical `5`-by-`1` population reference.

The next economical generalization is a five-column minor embedded in every
width `n >= 5` and rank `r >= 1`, with all other output columns made zero.
Only after that qualitative positivity is available at the manuscript's
large widths should the project pursue a quantitative determinant margin and
the independent reference-tail and probability-budget closures.

### Generic-width reference-positivity closure

The padded-minor generalization is now compiled.  For `n = 5 + m` and
`r = 1 + s`, the first five rows realize the same near-identity Fourier
witness with the literal normalization `(sqrt n)⁻¹`, while all added rows are
identically zero.  Splitting the finite column sum identifies the full raw
five-mode Gram with the Gram of that five-column minor.  The existing
finite-minimum and determinant-stability proof therefore selects an interior
positive scale for every `m, s`, and the existing support bridge proves
strict positivity of the corresponding population-reference determinant.

This completes the qualitative reference-positivity branch for all manuscript
widths `n >= 5` and ranks `r >= 1`.  It does not provide a uniform determinant
margin or any tail estimate.  The next economical task on this branch is a
quantitative lower margin for the population reference, followed separately
by the raw/reference-tail, mesh, and probability-budget estimates needed by
the initialized first-hitting certificate.

### Generic-width reference-tail parameter selection closure

The qualitative parameter interface is now also closed.  From strict
reference-determinant positivity, finite determinant stability yields positive
entrywise radii.  The common finite-radius minimum is positive.  Mathlib's
`exp (-t) -> 0` limit chooses a nonnegative energy cutoff that suppresses the
reference-modulus exponential, and its Archimedean reciprocal lemma chooses a
positive mesh resolution that suppresses the remaining `tau / N` mesh term.
The literal positive grid minimum then chooses a common deviation.  The result
discharges every reference-grid and five-by-five mesh-budget premise of the
existing initialized margin ledger for `n = 5 + m`, `r = 1 + s`.

This is intentionally existential and does not close the probability budget:
the selected mesh has no useful upper bound, while the finite-grid union charge
depends on its cardinality and on the selected deviation.  The next analytic
milestone is therefore a quantitative compatible tail calibration: establish
explicit lower control on the determinant-stability and reference-grid scales,
choose `N`, the cutoff, and deviation with usable bounds, and prove the full
displayed reference-tail plus centered-row charge is strictly below `1`.
Only that subunit result can feed the existing positive-measure/margin route;
the independent stopped-dynamics and first-hitting obligations remain after it.

### Reference-tail high-charge obstruction

The parameter-selection branch has a formal structural stop condition.
For every admissible fixed pair, the exact high-tail component inherited from
the current conditional-mean bound is strictly greater than `1 / 2`.  Since a
positive-resolution source grid has at least two nodes and the reference-tail
interface requires the same strict deviation condition at every ordered pair,
the existing grid-union expression cannot be made subunit by scalar mesh,
cutoff, or deviation tuning alone.

This does not lower-bound the actual failure probability; it only identifies
coarseness in its current certificate.  The economical replacement is now
fixed: prove variance-sensitive two-sided conditional concentration for the
hidden chord energy, and pair it with concentration of the common
fixed-block sine-square profile.  Those two layers can then be unioned over
the finite grid before reusing the existing mesh and five-Gram ledger.

### Two-sided conditional Gaussian-chord band

The hidden-row replacement has now been formalized at a fixed common block.
The conditional high-tail theorem accepts an arbitrary nonnegative Chernoff
parameter rather than fixing it to the outer variance.  Combined with the
existing positive-Laplace lower tail, it bounds exit from the literal image of
an arbitrary hidden-energy interval by the two exact finite Gaussian products.
For positive row variance, the standard relative interval
`[(1 - delta) r V, (1 + delta) r V]` has explicit admissible parameters.

The generic transport bridge is now instantiated for the actual initialized
Gaussian chord.  On any measurable common-block environment with positive
row variance and a uniform relative-band radius, the raw chord's deviation
from its named conditional mean is bounded by a rank-and-error-only Chernoff
charge plus the environment-complement mass.  The charge cancellation is
exact on every positive-variance fiber:
`exp (-delta * r / 2) * product (sqrt (1 / (1 + delta)))^-1 +
 exp (delta * r / 2) * product (sqrt (1 / (1 - delta)))^-1`.
The remaining analytic task is to construct an environment from the
sine-square profile that controls the radius, and compare the resulting
conditional mean to the deterministic reference.  The complementary `V = 0`
branch is now exact: all hidden-coordinate chords vanish, the conditional
Gaussian-chord law is `dirac (1 / 2)`, and its conditional mean is `1 / 2`,
with no division by `V`.  The existing independent Hoeffding profile tail can
then supply the common-block layer before the finite source-grid union resumes.

The two branches are now joined in a canonical transport theorem.  The event
`A = {V > 0 and radius <= epsilon}` is measurable, and nonnegativity of `V`
simplifies `(A union {V = 0})ᶜ` exactly to
`{V > 0 and epsilon < radius}`.  The raw centered tail is therefore bounded
by that literal positive-variance radius exception plus the universal
Chernoff charge.  Exact degenerate fibers are not treated as bad environment
mass, and no future profile event needs a separate charge condition.

The radius exception has now been transported back to raw initialization using
the exact identity `V = trainableVariance * empirical sine-square profile`
(with the total `toNNReal` coercion retained).  Combining the resulting
centered tail with the existing profile-to-reference tail gives a literal
reference-centered fixed-pair bound: its three charges are the raw radius
exception, the universal relative Chernoff charge, and the profile Hoeffding
charge.

The finite-rank radius comparison is now compiled.  Mathlib's
`log (1 + a) <= a` and `2a / (a + 2) <= log (1 + a)` bracket the exact
finite-product conditional mean between the relative endpoints.  The existing
`V <= 4 / 3` sine envelope then gives, for
`2 / (9 r + 2) <= delta < 1`, the deterministic radius bound
`radius <= 2 delta / 9`.  Thus at that tolerance the raw radius event is
empty, and the fixed-pair reference tail has only the variance-free relative
Chernoff charge and the existing Hoeffding profile charge.

The pointwise result is now unioned over every ordered finite source grid and
specialized to the compactified `(N + 1)`-point mesh.  Its failure budget is
exactly `(N + 1)^2` times the rank-calibrated two-term charge; no independence
between pairs is claimed or needed.  This closes finite-grid probability
bookkeeping for the new tail.

The relative-band ledger now reaches the existing compactified continuum,
five-mode entrywise, and five-Gram quadratic-margin ledgers using a proved,
source-uniform profile envelope:
`profileReferenceTailRadius <= eta / (18 * n) + HoeffdingCharge`.  Thus the
mesh deviation is explicit and no longer carries a pairwise profile-radius
hypothesis.  The next economic step is a usable numerical rank/error/profile/
mesh calibration, followed by a proof that the resulting exact charge is
subunit and fits a quantitative determinant margin.  Adaptive stopped
dynamics and the final theorem remain independent open obligations.

### Completed substep: rank-only Chernoff calibration

For each fixed `0 < delta < 1`, the exact variance-free relative-band
Chernoff charge now tends to zero with hidden rank.  Its two products reduce
to geometric bases
`exp (-delta / 2) * sqrt (1 + delta)` and
`exp (delta / 2) * sqrt (1 - delta)`, both strictly below one by
`1 + t < exp t`.  This makes it legitimate to choose a large rank against
any fixed finite multiplier.

The remaining calibration is genuinely joint: mesh resolution changes the
finite-grid multiplier, `eta` trades Hoeffding decay against the proved
`eta / (18 * n)` profile radius, and the acceptable deviation is controlled
by a still-quantitative determinant margin.  The rank-decay fact alone is
not a proof that the full failure charge is subunit.

### Completed substep: joint stochastic finite-grid calibration

The relative-band Chernoff and common-block Hoeffding terms are now selected
together.  For any fixed finite source grid, any positive uniform
profile-radius allowance, and any positive probability budget, Lean chooses
`n >= 5`, a positive `r`, and nonnegative `eta` so that the relative-band
rank condition holds, the actual profile radius is below the allowance for
every source pair, and the finite-grid tail is strictly below the budget.

This resolves the stochastic fixed-grid multiplier rather than assuming it
small.  The next indispensable compatibility proof is narrower but still
substantial: select the compactified mesh and row-energy cutoff while fitting
the resulting deviation into quantitative determinant-stability radii.  That
must control both mesh cardinality and `2 * r * n * exp (-3 * tau / 2)`;
afterward the adaptive stopped-dynamics theorem remains independent.

### Completed substep: rank-uniform compactified reference floor

The deterministic Gaussian chord reference has an explicit floor
`exp (-2 / 9) / 2` throughout the compactified source square.  This follows
from the already formalized fixed-block covariance lower product: the literal
variance product is bounded by `4 / (9 r)`, each square-root inverse is compared
with its exponential envelope, and the finite product has total exponent at
most `2 / 9`.  The existing qualitative reference-tail mesh selector now uses
this floor instead of a grid-dependent minimum.

This is a genuine removal of one mesh/rank dependency, not a probability
closure.  The determinant-stability radius remains qualitative, and the
cutoff and mesh still lack the quantitative upper bounds needed to balance the
relative-band grid factor and the all-row energy term.  Establishing those
determinant and mesh rates is the next task before a subunit five-Gram tail
budget can be claimed; the adaptive stopped-dynamics tail is still separate.

### Completed substep: calibrated all-hidden-row energy budget

The finite all-hidden-row energy union now reuses the exact logarithmic cutoff
already proved for all outer rows.  For any positive `failureBudget` at most
`4 n r`, Lean proves that the hidden cutoff
`tau = (2 / 3) log (4 n r / failureBudget)` is nonnegative and that its
literal charge `2 r n exp (-3 tau / 2)` equals `failureBudget / 2`.

This cutoff is threaded through the compactified relative-band and five-Gram
quadratic-margin ledgers.  Their probability displays now contain the chosen
`failureBudget / 2` rather than an unselected `tau`.  The remaining `hbudget`
hypothesis still asks that the profile mesh deviation plus the cutoff-dependent
mesh excess fit into the determinant-stability radii.  Thus this avoids a
spurious free scalar but does not manufacture the missing quantitative
determinant estimate, compatible mesh selection, subunit total charge, or
adaptive stopped-dynamics closure.

### Completed substep: calibrated relative-band mesh selection

The hidden energy calibration is now inverted exactly: assigning
`failureBudget = 4 n r exp (-3 tau / 2)` gives back the original cutoff
`tau`.  The existing mesh-excess limit can consequently select a positive mesh
and a calibrated positive budget with arbitrarily small mesh excess, without
leaving an auxiliary cutoff parameter in the conclusion.

For a fixed profile deviation with strict entrywise `4 n`-scaled slack inside
the determinant-stability radii, Lean applies that selection to the
relative-band five-Gram quadratic-margin ledger.  This removes its separate
mesh-budget premise.  The determinant radii and slack remain conditional, and
the selected mesh cardinality is still not coupled to the rank/Hoeffding
calibration strongly enough to establish a subunit total tail charge.  The
adaptive stopped-dynamics and first-hitting layers remain open.

### Completed substep: five-Gram margin to covariance determinant tail

The relative-band tail is now connected to the existing direct residual
covariance route.  A nonnegative lower quadratic margin `gamma` for the
positive-semidefinite initialized five-Gram gives a determinant lower bound
`gamma^5`, by its Hermitian eigenvalues and Mathlib's determinant product.
Since that normalized Gram is exactly `n` times the trigonometric source row
Gram, absence of the margin bad event places the source determinant above
`(gamma - 5 epsilon)^5 / n^5`.

The complement probability of this concrete source determinant event is
therefore bounded by the five-Gram margin tail.  This makes the new tail
available to the already formalized conditional Gaussian residual small-ball
ledger rather than leaving the two routes disconnected.  The transferred
margin must still be nonnegative and the determinant-stability/profile-slack
assumptions remain unresolved; no subunit total charge or adaptive trajectory
bound follows yet.

### Completed substep: relative-band full-entry residual probability

The determinant-tail bridge is now substituted into the concrete full-entry
and conditional-Gaussian residual ledger.  The selected relative-band mesh
and calibrated hidden energy budget give a literal lower probability for the
full-entry residual shell.  Its three charges are the existing full-entry
Gaussian budget, the five-Gram relative-band expression, and the direct
five-dimensional Gaussian small-ball term.

This closes a probability-interface gap, including the real/`ENNReal`
conversion, but does not close the probability estimate itself.  The margin
must be nonnegative, the small-ball scale must fit the determinant floor, and
the determinant-stability/profile slack hypotheses remain.  Even after a
subunit bound, target-entry and uniform stopped-dynamics estimates would still
be required for the finite-width first-hitting theorem.

### Completed substep: width-normalized five-test determinant calibration

The five-mode population reference is now identified exactly as `n` times a
Gaussian-chord test matrix with no remaining width factor in its integral.
Thus a lower bound `d` for the latter determinant yields a lower bound
`n^5 d` for the population determinant.  This fixes the scale in the existing
relative-band margin definition: with `epsilon = n d / 12500`, its margin is
at least `n d / 2500`, and the transferred source determinant floor is at
least `(d / 2500)^5`.

The near-identity witness now discharges qualitative strict positivity of this
determinant: at each `n = 5 + m`, `r = 1 + s`, Lean may select half of its
positive value as `d`.  The same interface then selects epsilon and a positive
sigma satisfying the small-ball covariance-scale inequality.  This is not an
explicit numerical lower rate, so it cannot yet calibrate mesh cardinality,
determinant stability, or the probability charges.

### Completed substep: positive relative-band scale selection

The exact `n^5` determinant scaling and the existing near-identity reference
positivity theorem now give a positive normalized five-test determinant at
every admissible width and rank.  Choosing `d` as half that determinant yields
the previously calibrated relative-band margin and source determinant floor.
The covariance small-ball parameter is no longer a hypothesis: Lean chooses
`sqrt (((d / 2500)^5) / 1875) / 2` and verifies its square lies below the
determinant floor divided by `1875`.

This is deliberately qualitative.  The remaining economic target is a
quantitative determinant and stability rate that can be made compatible with
the finite grid and rank/profile charges.  A subunit total probability bound,
target-entry proof, and adaptive stopped-GD control remain necessary for the
finite-width first-hitting theorem.

### Completed substep: positive relative-band residual assembly

The full-entry residual shell now consumes the qualitative determinant
positivity result directly.  At each width `5 + m` and rank `1 + s`, Lean
selects the relative-band epsilon, a positive covariance small-ball scale,
the mesh, and the calibrated hidden-row failure budget, then emits the literal
lower probability formula for an arbitrary residual floor.  This removes the
separate nonnegative-margin and sigma-square premises from this branch.

The still-essential hypotheses are the determinant-stability neighborhood and
strict profile/mesh slack; their quantitative compatibility with the finite
grid and stochastic charges remains the next proof target.  A subunit lower
probability, target-entry theorem, and adaptive stopped-GD closure are still
open.

### Completed substep: explicit determinant-derived relative-band margin

The relative-band five-Gram ledger no longer uses an unspecified
determinant-continuity neighborhood.  The existing finite five-dimensional
entrywise perturbation theorem gives a direct replacement: determinant lower
bound `d` for the population reference gives quadratic margin `d / (5 n)^4`,
and entrywise error below `d / (10 (5 n)^4)` retains margin
`d / (2 (5 n)^4)` for the conditional mean matrix.  The proof is a direct
reuse of the existing matrix theorem, avoiding a new continuity argument.

The all-hidden-row selector now feeds the resulting fixed radius through the
mesh and energy budget ledger.  The remaining compatibility hypothesis is
therefore explicit: the profile deviation must lie strictly below
`d / (10 (5 n)^4)`.  This is progress in the finite-tail interface, not a
global closure: a numerical determinant lower rate and a compatible mesh/rank
calibration are still needed to prove a subunit probability, and target-entry
plus adaptive stopped-GD estimates remain independent obligations.

### Completed substep: explicit-margin residual-shell assembly

The explicit five-Gram margin is now connected all the way to the existing
full-entry covariance residual shell.  Reusing the source-determinant bridge
and the `ENNReal` small-ball ledger eliminates the qualitative
determinant-continuity hypothesis from that path.  At widths `5 + m` and ranks
`1 + s`, the established qualitative reference positivity selects half the
reference determinant, the retained margin's one-tenth epsilon, and a
positive covariance scale automatically.

This does not assert that the resulting lower probability is positive.  Its
remaining scalar assumption is the explicit profile slack below
`d / (10 (5 n)^4)`, which still requires a quantitative determinant rate
compatible with the mesh, rank, and profile parameters.  The target-entry and
adaptive stopped-GD portions of the manuscript theorem remain untouched.

### Completed substep: constant-mode covariance tail transfer

The separate constant direction now has a genuine initialized covariance
interface.  The zeroth trigonometric `L2` test is the literal constant
`oneL2`; its diagonal source-analysis Gram entry equals the source covariance
quadratic form.  At an initialization sample, the width-rescaled complete-row
five-Gram zeroth coordinate is consequently
`n * <normalizedOutputFeatureCovariance z oneL2, oneL2>`.

Using the zeroth coordinate vector, the existing near-identity five-Gram
reference-tail ledger gives the corresponding one-dimensional lower tail with
the same explicit charge.  This addresses neither a subunit calibration of
that charge nor the residual transport and moving-kernel estimates required
to turn the covariance fact into a constant-target training theorem.  The
adaptive stopped-dynamics closure remains the main decisive gap.

### Completed substep: quantitative raw-event reference determinant floor

The raw source row-Gram event now gives more than qualitative reference
positivity.  If its mapped real probability is at least `p` and its determinant
threshold is `delta`, the unconditional complete-row population reference has
determinant at least `(n * p * delta / 625)^5`.

This is the economical finite-dimensional route: the raw Gram's existing PSD,
trace-at-most-five, and determinant threshold give the quadratic lower margin
`delta / 625`; multiplying by width and integrating over the event gives the
reference margin `n * p * delta / 625`; the existing reverse five-Gram
spectral lemma yields its fifth-power determinant bound.  It exposes the sole
remaining analytic input in this route—an actual quantitative lower bound for
the raw-event probability—without restating the integral or spectral proof.

The result does not make that event likely, establish a subunit covariance
tail, or resolve the target-entry and adaptive stopped-dynamics obligations.

### Completed substep: four-entry raw direct-Taylor tail reduction

The raw two-coordinate direct-Taylor determinant tail has now been reduced
to the smallest possible finite concentration problem.  A new generic
four-entry union module combines scalar entry failures into `4 * c`, and the
raw determinant stability formula converts entrywise radius `epsilon` around
a deterministic reference Gram `A` into the exact threshold
`det(A) - loss(A, epsilon)`.  The resulting theorem is stated under the
mapped non-amplitude initialization law, so it plugs directly into the
existing raw shell/determinant probability ledger; a final composition theorem
already makes that insertion with the exact `4 * c` charge.

The next analytic milestone is precise: construct a deterministic positive
two-by-two reference Gram and prove all four entrywise deviations at a useful
rate.  This reduction is not a reference construction or concentration
result, and it does not address the constant-target branch or adaptive
stopped-GD stability.  Targeted file-level and module-target Lean verification
now passes, with standard axioms only.

### Completed substep: direct-Taylor complete-row factorization

The new `InitializationOuterFeatureMatrixFiberDirectTaylorCoefficient.lean`
uses the existing complete outer-row product law instead of inventing a
frozen-weight surrogate.  It writes each literal uncut direct-Taylor
correlation as a measurable function of the common environment and one full
phase/outer-weight row, proves the exact product-law `iIndepFun` statement,
and reexpresses each raw two-by-two target-Gram entry as the corresponding
finite sum of row products.

This is the right input surface for a later truncated/Hoeffding or
positive-Laplace argument.  It gives no boundedness, deterministic reference,
or tail estimate, and it does not touch adaptive stopped-GD stability.
Targeted file-level and module-target Lean verification now passes, and the
local audit reports only standard axioms.

### Completed substep: direct-Taylor fixed-fiber Hoeffding reduction

`InitializationOuterFeatureMatrixFiberDirectTaylorHoeffding.lean` now gives
the exact concentration layer on the complete-outer-row product fiber.  It
reuses the literal row law and generic finite Hoeffding theorem to control
both centered deviations of each raw two-coordinate direct-Taylor Gram entry,
provided the row summand lies in a supplied interval `[a,b]`.

The bound is intentionally explicit rather than hidden: Taylor correlations
are unbounded, so the remaining analytic task is to prove a useful row-local
bound or truncation estimate and then control the associated truncation error.
Only after that may these entry tails be combined with the existing four-entry
determinant union and a deterministic two-by-two reference.  Adaptive
stopped-GD stability remains a separate final branch.

### Completed substep: row-local direct-Taylor truncation

`InitializationOuterFeatureMatrixFiberDirectTaylorTruncation.lean` gives a
row-local truncation layer.  Given a
measurable complete-row good set, it replaces only rejected direct-Taylor
summands by zero, proves the retained summands stay independent and bounded,
and identifies the original reassembled Gram entry with the truncated sum off
the explicit finite row-failure event.  This is the economical way to use a
future analytic envelope without falsely imposing a global Taylor bound.

Targeted file-level and module-target Lean verification now pass, and the
local audit reports only standard axioms.  The remaining substantive input is
still an actual measurable row-good event with both a usable summand envelope
and a probability bound for its complement.

### Completed substep: deterministic direct-Taylor correlation envelope

`InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope.lean`
factors the pointwise analytic part from the probabilistic part.  It bounds
each source-Taylor correlation by the unit outer-feature
`L²` norm plus its existing factorial Taylor-remainder envelope, then writes
that bound as a named complete-row-fiber quantity.  This is the direct input
for choosing a row-good set by an envelope cap.  It does not estimate the
probability of that cap, so it does not yet make the truncation tail numeric.
Targeted file-level and module-target Lean verification now pass, with only
standard axioms in the local audit.

### Completed substep: outer-weight row-cap truncation tail

`InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail.lean`
supplies the probabilistic half of a concrete row-good set.  It identifies a
complete-row outer-weight cap with the existing scalar
Gaussian finite-union tail, then lifts it through the literal finite product
fiber.  The remaining link is genuinely analytic: a good common environment
must turn the row cap into a useful bound on the derivative envelope already
proved above.  Targeted file-level and module-target Lean verification now
pass, and the local audit reports only standard axioms.

### Completed substep: raw direct-Taylor tail after outer-weight truncation

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightTruncatedTail.lean`
is the first actual entry-tail statement in this route.  For a supplied
retained-row summand interval, it charges the explicit
outer-weight row-failure union and the exact finite Hoeffding exponent, on
both sides of the raw entry around its truncated fiber mean.  The outstanding
analytic condition is now precisely the supplied interval bound; no global
boundedness is being assumed.  Targeted file-level and module-target Lean
verification now pass, with only standard axioms in the local audit.

### Completed substep: direct-Taylor Gram-summand envelope

`InitializationOuterFeatureMatrixFiberDirectTaylorSummandEnvelope.lean`
packages the two literal correlation envelopes and the source normalization
into one nonnegative summand envelope.  Capping that
quantity on the retained outer-weight rows yields exactly the symmetric
interval needed by the verified truncated-entry tail.  The cap itself is not
yet derived from the common environment.  Targeted file-level and module-
target Lean verification now pass, and the local audit reports only standard
axioms.

### Completed substep: canonical envelope entry tail

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTail.lean`
feeds a retained-row cap on the named summand envelope into the preceding tail
theorem, selecting the canonical symmetric interval
`[-D,D]`.  This leaves one sharp analytic interface—an envelope cap on the
outer-weight good set—with no duplicated interval algebra.  Targeted file-
level and module-target Lean verification now pass, and the local audit
reports only standard axioms.

### Completed substep: absolute direct-Taylor entry tail

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightAbsTail.lean`
joins the verified upper and lower envelope tails into one absolute scalar
entry bound with exactly twice the one-sided charge.  This is
the economy point at which the pre-existing four-entry `2 x 2` union lemma
can be reused without proving another matrix concentration theorem.  Targeted
file-level and module-target Lean verification now pass, with only standard
axioms in the local audit.

### Completed substep: simultaneous direct-Taylor fiber-Gram tail

`InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightFourEntryTail.lean`
feeds the four scalar absolute tails into the existing `2 x 2` entrywise union
theorem.  Its center is explicitly the
truncated fiber mean matrix, not yet a deterministic reference.  Thus the
remaining main analytic task is unchanged: control that environment-dependent
center and verify its common-environment envelope cap on a high-probability
event.  Targeted file-level and module-target Lean verification now pass, and
the local audit reports only standard axioms.

### Completed substep: direct-Taylor environment/row envelope bridge

`InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEnvelope.lean`
now derives the analytic premise previously left open by the outer-weight
truncation tail.  On a common environment with unit-bounded inner frequencies
and hidden weights bounded by `H`, every row in the existing outer-weight good
set has direct-Taylor correlation envelope at most

```text
(1 + entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial)
  * ‖target.centeredTargetL2Basis i‖.
```

The proof reuses `outerFeatureDerivativeEnvelope_le_entryOuterFeatureDerivativeEnvelope`
and the already charged outer-weight good set; it does not add a full-entry or
global Cauchy event.  Consequently it is the economical common-environment /
row-local bridge for the existing truncated Hoeffding tail.

What remains is not cosmetic: combine the two correlation caps into one
uniform Gram-summand cap, establish a measurable common-environment event
with a useful probability lower bound, and compare the truncated fiber mean
on that event with a deterministic positive reference.  Until those steps are
formalized, the four-entry tail remains centered at its random fiber mean and
does not prove the unconditional determinant or main theorem.  Targeted
file-level and module-target Lean verification pass with standard axioms only.

### Completed substep: conditional direct-Taylor four-entry environment tail

`InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentTail.lean`
now supplies the economical composition that the preceding bridge left open.
Given a common-environment frequency cap, a hidden-weight cap `H`, and a
uniform centered-target norm cap `T`, it derives one retained-row bound for
all four Gram summands and passes it to the existing four-entry truncated
Hoeffding theorem.  Its conclusion is the explicit `8 *` row-tail charge
around the exact outer-weight-truncated fiber mean matrix.

No new concentration theorem or artificial global Cauchy bound is used: the
result is only the product of the already certified row-local derivative
envelope and finite four-entry union.  It is therefore the final algebraic
tail composition available under the present caps.

The remaining work is genuinely probabilistic and analytic.  We must make
the common-environment cap measurable and likely under initialization, then
compare the random truncated fiber mean to a deterministic positive reference
with enough margin for determinant stability.  The conditional tail alone is
not an unconditional Gram lower-tail theorem and does not address the
separate adaptive stopped-GD hypotheses.  Targeted file-level and
module-target Lean verification pass with standard axioms only.

### Completed substep: global direct-Taylor tail around the random fiber mean

The remaining common-environment probability and conditional-law wiring is
now implemented economically.  The environment event uses only coordinates
that remain after removing the complete outer feature block, so it does not
pay an unnecessary outer-row Gaussian failure charge.  Its complement is the
existing remaining-trainable-coordinate union bound, because inner-frequency
support already holds almost everywhere.

The raw two-by-two row-sum matrix minus its outer-weight-truncated fiber mean
is now a measurable parametric observable with the exact complete-row product
conditional law.  Integrating the certified fiberwise `8 *` tail on the good
environment event yields one literal initialized tail: the environment
Gaussian union charge plus that row-tail charge.  The centered target norm
cap is explicit, so this final tail contains no caller-supplied target bound.

This closes only the random-center concentration layer.  The next milestone
must compare the resulting random truncated mean to a deterministic positive
reference at a rate compatible with the determinant margin.  That comparison,
the resulting nonvacuous probability ledger, and the separate adaptive
stopped-GD closure are still indispensable before the main theorem can be
called unconditional.

### Implemented next splice: fixed-reference and determinant ledger

The next finite layer is now written and verified as two deliberately narrow
modules.  Only their edited Lean targets were checked; no full-project build
was run.
`InitializationOuterFeatureMatrixFiberDirectTaylorRandomMeanReferenceBridge.lean`
defines the literal raw-Gram and truncated-mean reference-tail events.  A
single triangle inequality proves that the raw Gram's radius
`epsilon + eta` failure lies in the union of the existing random-center
radius-`epsilon` failure and the supplied mean-reference radius-`eta` failure.
Its probability theorem consequently adds exactly the existing global
random-center charge and the mean-reference-tail charge.

`InitializationOuterFeatureMatrixFiberDirectTaylorDeterminantReferenceBridge.lean`
then consumes that shared event in two steps: it transfers the two failures to
the existing deterministic two-by-two determinant stability event, and feeds
the resulting complement charge into the compiled residual-shell ledger.
There is no new concentration, reference, or positivity assertion in either
module.  The sole missing analytic input remains a deterministic reference
with a positive determinant and a quantitative tail for the random truncated
mean about it; after that input, this splice reaches the already available
determinant/shell interface.  The adaptive stopped-GD theorem is still a
separate final gap.

### Completed substep: canonical truncated-population Fubini interface

`InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedPopulationReference.lean`
defines the deterministic reference as the initialization-law integral of the
actual outer-weight-truncated direct-Taylor fiber mean.  Its new Fubini theorem
identifies each entry with the expectation of the literal initialized
complete-row sum, under exactly the needed joint-product integrability
assumption.  This creates a usable reference object for the determinant ledger
without pretending that the needed Gaussian integrability or concentration
has been established.

The attempted shortcut through the existing five-mode Gaussian-chord reference
is not economical: those kernel and population proofs require fixed continuous
tests bounded by two, whereas `centeredTargetL2Basis` is an `Lp` family with
only an a.e. synthesis envelope.  The next implementation target is therefore
a generic finite-family test interface with chosen bounded measurable
representatives, a conditional fiber-mean/Gaussian-chord theorem, and its
population Fubini companion.  It will make the two-target reference a genuine
specialization instead of duplicating the five-mode proof.

That first prerequisite is now concrete:
`TargetCenteredBasisRepresentative.lean` supplies a named Borel
representative for each of `centeredTargetL2Basis`'s two coordinates, proves
their almost-everywhere agreement with the `Lp` elements, and gives the common
pointwise envelope `1 + coefficientSum + |cosine 0|`.  The remaining generic
fiber-mean, Gaussian-chord, and population-Fubini components are still real
analytic work, not consequences of this representative selection.

The bounded-test Fubini prerequisite is now also implemented in
`InitializationOuterFeatureMatrixFiberRowSourceCoefficientBounded.lean`.
It proves the generic three-variable integrability lemma and instantiates the
existing arbitrary-test Fubini theorem to give the exact one-row
Gaussian-chord covariance of the two target representatives.  It does not
yet identify direct-Taylor correlations with those sine-test coordinates,
assemble a finite-row mean, or exchange the outer population integral.

The direct-Taylor side has one additional economical transfer:
`InitializationOuterFeatureMatrixFiberDirectTaylorCorrelationEnvelope.lean`
now converts its already-proved normalized-`L²` remainder into a correlation
error bound `C * ‖g‖`.  The outer-feature specialization inserts the existing
factorial derivative envelope.  This should be used to pay a chosen
target-dependent Taylor-error budget once the actual `Lp` correlation is
identified with the bounded representative integral; it does not itself
provide that a.e.-representative identification, any finite-row mean, outer
Fubini, or a tail bound.

That a.e.-representative step is now isolated in
`InitializationOuterFeatureMatrixFiberDirectTaylorActualBridge.lean`: each
actual fiber-row `L²` correlation equals its bounded source-test coefficient.
Together with the factorial `L²` comparison, this yields a direct-Taylor
error bound to the coordinate already covered by the Gaussian-chord Fubini
identity.  The next economical target is a finite-row comparison/mean lemma;
it must retain the Taylor-error terms rather than silently replacing the
Taylor Gram by the actual sine-test Gram.

The first finite-row algebra is now in
`InitializationOuterFeatureMatrixFiberDirectTaylorActualGramComparison.lean`.
It supplies a named factorial coordinate error, a uniform bound for each
actual bounded-test coordinate, and the resulting one-summand product-error
inequality.  The next step is to sum this stated error over the finite rows;
only after a compatible truncation/integrability argument may it be moved
through a conditional or unconditional mean.

On the existing common-environment and retained-row hypotheses, that named
Taylor error is now bounded by the factorial
`entryOuterFeatureDerivativeEnvelope` cap.  Thus the eventual truncated-mean
comparison has an explicit conditional error scale; proving a high-probability
common-environment event and making that scale small remain analytic work.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualRowComparison.lean`
now performs that finite sum exactly, with a named per-row product-error
envelope.  The remaining obstruction is analytic rather than algebraic: one
needs a truncation or integrable domination for this cumulative error before
comparing conditional means or the deterministic population references.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualConditionalError.lean`
now places that finite error sum under the existing bounded-environment and
retained-row hypotheses, yielding named deterministic caps for both a
summand and the complete row sum.  The next required bridge is a valid
truncated-mean comparison and a probability estimate for the environment;
this cap alone carries neither.

`InitializationOuterFeatureMatrixFiberDirectTaylorActualTruncatedBridge.lean`
now substitutes the outer-weight-truncated Taylor sum on the complement of
its already defined row-failure union.  This is the correct pathwise link to
the existing truncated tail, but it still needs a mean-level comparison and
the recorded failure probability before it becomes a high-probability result.

`InitializationOuterFeatureMatrixFiberTargetBasisTestMean.lean` now provides
the exact bounded-test product-row mean: it is the Gaussian-chord double
integral against the two selected target representatives, with the width
normalization cancelling.  This supplies a usable bounded actual-test
reference, but the Taylor-to-reference link still requires a truncation or
integrable domination of the cumulative error; it does not establish strict
positivity or select the Taylor order.

`InitializationOuterFeatureMatrixFiberTargetBasisTestTruncation.lean` now
matches the existing outer-weight indicator on the bounded actual-test
summands.  The conditional Taylor-error cap consequently compares the two
truncated row sums everywhere, including discarded rows where both indicators
vanish.  Borel/integrable domination for the bounded side is now supplied,
and the displayed cap transfers through the two exact product-row means.  The
actual-test truncation bias is now bounded by its uniform row envelope times
the existing outer-weight failure charge.  Therefore the direct-Taylor
truncated mean is conditionally close to the untruncated Gaussian-chord mean
by the sum of those two displayed errors.  The next economical step is to
select `W`, `H`, and the target-dependent Taylor order so these errors are
small on a likely common environment, then establish positivity of that mean.
Neither task is a strict-positivity or a tail conclusion yet.

The untruncated bounded side now has its own economical concentration module:
`InitializationOuterFeatureMatrixFiberTargetBasisTestHoeffding.lean`.  Its
row summands are bounded uniformly by the square of the normalized target
representative envelope, independently of the common environment.  Lean
therefore applies the standard independent bounded Hoeffding estimate directly
to each of the four entries and takes the finite union.  This removes the
Taylor truncation and outer-weight failure charges from the *actual-test*
row-fluctuation layer.  The result is still a fixed-fiber statement around a
random exact mean, whose Gaussian-chord integral identification needs nonzero
width.  That measurable conditional-law splice is now compiled:
`InitializationOuterFeatureMatrixFiberTargetBasisTestConditionalLaw.lean`
packages the centered matrix and literal complete-row product kernel, while
`InitializationOuterFeatureMatrixFiberTargetBasisTestGlobalTail.lean`
integrates the uniform fixed-fiber four-entry tail globally with no
environment-complement charge.  The next necessary step is therefore a
genuine deterministic strict reference/margin argument, followed by the
direct-Taylor comparison; neither follows from bounded concentration alone.

The deterministic-reference concentration portion is now complete for this
bounded actual-test matrix.  The new population-reference module defines its
Gaussian-chord double-integral reference, proves the representative-envelope
comparison from a compactified kernel bound, and applies Fubini to identify it
with the initialization-law mean of the random exact fiber mean.  The new
reference-tail module composes this with the global row Hoeffding estimate,
giving an unconditional four-entry tail around that deterministic matrix with
the sum of the two explicit pre-existing charges.  Finally, the determinant
tail module applies the imported real `2 x 2` entrywise stability theorem and
therefore gives a determinant lower-tail bound conditional only on a displayed
deterministic reference-determinant lower bound.

This is an economical reduction, not a positivity proof.  For a constant
target the centered coordinate vanishes; for a nonconstant target the next
analytic theorem must supply a target-dependent nonzero determinant witness
and quantitative floor for this particular reference, then choose the mesh
and row-tail parameters so the exact entrywise determinant loss lies below the
floor.  The direct-Taylor truncation comparison and adaptive stopped-GD
closure remain separate subsequent gaps.

Targeted Lean `4.34.0-rc2` verification passed for the three new modules:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceTail.lean
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail
```

The narrow axiom audit of the three end-to-end declarations reported only
`propext`, `Classical.choice`, and `Quot.sound`; no full-project build was run.

The deterministic reference itself is now also proved positive semidefinite:
the PSD module establishes integrability of its fiber-mean entries and
transfers the exact finite Gram form through the initialization-law average.
Thus a reference determinant is positive exactly when it is nonzero, and
nonsingularity is equivalent to positive definiteness.  This removes a
spurious sign obligation but deliberately does not manufacture the required
target-dependent nonzero determinant witness or its quantitative floor.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePSD.lean
lake build MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePSD
```

Its narrow audit reported only `propext`, `Classical.choice`, and `Quot.sound`.

There is also a necessary quantifier correction before any positivity claim:
at a prescribed finite Taylor order, a nonzero high-frequency trigonometric
target can vanish against every Taylor-moment test.  The final determinant
argument must choose the order from a target-specific polynomial-separation
witness.  The bounded actual-test mean is now known positive semidefinite by
its literal finite-row Gram representation and finite sum/integral
interchange.  Hence Mathlib reduces qualitative strictness to the nonvanishing
of its exact two-by-two determinant.  This does not discharge the witness:
constant targets make the centered coordinate identically zero, while a
nonconstant target still needs a target-dependent nonzero determinant and a
quantitative floor.  Neither this Fubini/PSD interface nor the existing finite
tail proves that witness, strict determinant positivity, a reference-tail rate,
adaptive stopped dynamics, or the manuscript's unconditional first-hitting
theorem.

### Implemented next step: two-target rank-decaying relative reference tail

The old absolute compactified reference-tail display was formally proved but
its high-tail profile charge has a separate obstruction: it cannot be made a
usable subunit bound merely by mesh refinement.  The economical replacement
already exists generically.  The new
`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceTail.lean`
uses the rank-calibrated relative-band event to control the same compactified
absolute kernel neighborhood used by the actual two-target source-integral
comparison.  It therefore gives the random exact fiber mean, and after the
existing global Hoeffding union the actual bounded target Gram, the charge

```text
8 * rowHoeffdingCharge
  + (N + 1)^2 * relativeBandReferenceTailRankCharge
  + 2 * r * n * exp (-3 * tau / 2).
```

`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceDeterminantTail.lean`
immediately transfers it to the imported exact two-by-two determinant loss.
No concentration result was reproved.  The remaining entry premise is still
an explicit target-specific deterministic determinant floor and a compatible
mesh/rank/energy parameter selection below that floor.  Constant targets
remain a separate output-bias branch.  Targeted Lean `4.34.0-rc2` checks and
module builds passed for these new modules; this is not a claim that the
manuscript theorem is proved.

The new
`InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePositive.lean`
isolates the complementary deterministic-margin route.  If a positive-measure
set of common environments has a nonsingular two-by-two fixed fiber mean,
then the reference is positive definite and its determinant is positive.  The
proof uses the exact Fubini quadratic-form representation and does not add an
analytic assumption.  Its remaining input is sharply finite: for every
nonconstant target, construct a supported common environment whose
Gaussian-chord fiber-mean determinant is positive.  The required strict
positivity/separation proof cannot be replaced by simply naming features.
Constant targets must instead use the output-bias branch.

The follow-on
`InitializationOuterFeatureMatrixFiberTargetBasisTestPositiveRelativeReferenceDeterminantTail.lean`
already consumes precisely that witness, using one half of the resulting
positive determinant as the tail floor.  Its targeted Lean `4.34.0-rc2`
source check, module build, and narrow axiom audit passed.  Therefore the
remaining reference branch is the supported fixed-mean witness itself and
compatible scalar calibration, rather than any missing determinant-tail glue.

`InitializationOuterFeatureMatrixFiberTargetBasisTestMeanContinuity.lean`
now supplies the topological part of this branch: the fixed mean entries,
their two-by-two matrix, and its determinant are continuous in the common
environment.  A future concrete positive configuration therefore gives an
open determinant-positive neighbourhood.

The companion
`InitializationOuterFeatureMatrixFiberTargetBasisTestMeanWitness.lean`
completes the positive-measure lift: an interior raw initialization with that
positive determinant lies in the support of the finite product law, so the
open event has positive measure and the deterministic reference determinant
is positive.  It uses existing full-support facts for Gaussian coordinates;
only frequency, phase, and outer-bias interior hypotheses are explicit.  The
sole remaining reference witness input is therefore the actual target-specific
interior configuration and its positive Gaussian-chord mean determinant.  The
new module was source-checked, target-built, and audited under Lean `4.34.0-rc2`;
all six declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

### Completed substep: scalar constant-mode covariance lower tail

`InitializationConstantModeDirectTail.lean` replaces the inherited
five-by-five determinant route for the constant output direction by its
literal zeroth trigonometric coordinate. Outside the existing compactified
Gaussian-chord low-tail event, the fixed-fiber zeroth mean is at least
`n * (highTailLevel - meshExcess)`. Combining this with exactly one centered
row-entry lower deviation gives a lower tail for
`n * <normalizedOutputFeatureCovariance z oneL2, oneL2>` with the
compactified-chord charge plus **one** Hoeffding exponential, rather than the
five-by-five `50`-charge union.

This is an economical finite-probability transfer, not a usable constant
target theorem yet: no selected parameters make the displayed level positive
or the total charge subunit, and it supplies neither the moving-covariance
lower bound nor the adaptive stopped-GD argument.

`InitializationConstantModeRawResidual.lean` supplies the immediate
deterministic handoff from that scalar tail. If the raw residual is relatively
close to `a * oneL2`, then a width-scaled lower bound `lambda` in the constant
covariance direction gives the homogeneous raw covariance form
`kappa * ||residual||^2 <= <C residual, residual>` whenever
`kappa * (1 + epsilon)^2 <= lambda - 2 * epsilon`. This is exactly the form
already transported through the literal first update by the existing
first-kick covariance module. The new bridge proves no residual-amplitude
bound, positivity calibration, probability union, or later stopped-path
estimate.

The coefficient is now selected canonically as
`(lambda - 2 * epsilon) / (1 + epsilon)^2` whenever the numerator is
nonnegative. This removes an auxiliary scalar premise from the rank-one
branch, but it cannot establish the relative residual event or make the
resulting coefficient positive.

`InitializationConstantModeDirectTailPositiveLevel.lean` also removes the
previously unselected positivity condition in the scalar tail itself. The
existing reference-mesh selector supplies a nonnegative row-energy cutoff and
positive mesh resolution for which `highTailLevel - meshExcess` is positive;
half of this level yields both a positive centered-entry allowance and a
positive covariance coefficient with the exact width-scaled identity. This
is a deterministic parameter selection only. It does not bound the enlarged
grid charge below one, establish the raw relative residual event, or control
the moving covariance and stopped dynamics.

`InitializationConstantModePositiveTail.lean` composes that selector with the
one-coordinate lower-tail theorem. For every nonzero width and positive rank,
there are a positive mesh, nonnegative cutoff, and strictly positive
coefficient `lambda` for which the literal covariance event
`n * <C oneL2, oneL2> < n * lambda` has the prior compactified-grid plus one
centered Hoeffding charge. This finally makes the scalar initialization floor
positive without a caller-selected level; it still gives no subunit charge or
raw-residual/trajectory conclusion.

The rank-one scalar handoff now has a positive specialization too. For a
positive covariance floor `lambda`, relative residual error at most
`lambda / 4` retains the explicit positive coefficient
`(lambda / 2) / (1 + lambda / 4)^2`. Thus no caller has to choose a residual
error split or prove the coefficient sign after the scalar tail is available.
The required relative residual event, the probability union with the tail,
and all first-kick/stopped-path estimates remain separate.

### Completed substep: constant-mode raw-residual event ledger

`InitializationConstantModeRawResidualEvents.lean` names the exact bad event
for the desired homogeneous raw-residual covariance lower form and the exact
relative-residual bad event.  It proves the former is contained in the union
of the positive scalar constant-covariance lower-tail event and that named
relative-residual event.  Thus the rank-one argument has no hidden logical
transition from a scalar covariance floor to an arbitrary raw residual.

`InitializationConstantModeRawResidualTail.lean` composes this containment,
the existing positive-level selector, and real-measure subadditivity.  It
selects positive scalar-tail parameters and bounds the raw covariance bad
event by the one-coordinate compactified-grid/Hoeffding charge plus exactly
the measure of the relative-residual bad event.  This is an honest union
ledger, not a claim that either total charge is subunit or that the relative
residual is high probability.  The latter event, moving covariance, target
entry, and adaptive stopped-GD estimates remain open.

Targeted Lean `4.34.0-rc2` verification passed:

```text
lake env lean MMNNTrain/InitializationConstantModeRawResidualEvents.lean
lake build MMNNTrain.InitializationConstantModeRawResidualEvents
lake env lean MMNNTrain/InitializationConstantModeRawResidualTail.lean
lake build MMNNTrain.InitializationConstantModeRawResidualTail
```

The narrow axiom audit checked four declarations across the two modules and
reported only `propext`, `Classical.choice`, and `Quot.sound`.

`InitializationConstantModeRawResidualProbability.lean` puts the same result
in the lower-probability form needed by the first-hitting certificates.  The
complement of the raw covariance bad event has probability at least one minus
the direct scalar charge and the literal relative-residual charge.  No
measurability assumption is smuggled into this conversion: it uses the
existing real-measure intersection/complement lemma with the whole
initialization probability space.  Its lower bound can of course be negative
until the remaining two quantitative charges are controlled.

Its targeted Lean `4.34.0-rc2` source check, module build, and narrow axiom
audit passed; the single declaration uses only `propext`,
`Classical.choice`, and `Quot.sound`.

`InitializationConstantModeProjectedResidual.lean` removes the arbitrary
scalar from the residual side of the rank-one route.  It projects each actual
residual onto `oneL2` using its own Hilbert coefficient and proves that raw
covariance failure is covered by the scalar covariance tail or by the
relative error from this canonical projection.  This is the form that can be
compared with the one-dimensional target projection in a true constant-target
analysis.  It establishes neither that comparison nor a probability estimate
for the new event, and it does not change the moving-covariance or stopped-GD
gaps.

The targeted Lean `4.34.0-rc2` source check, module build, and three-
declaration axiom audit passed with only `propext`, `Classical.choice`, and
`Quot.sound`.

### Completed substep: constant-target projection splice

`TargetConstantModeProjection.lean` proves that zero centered target energy
forces the centered `L²` target vector to vanish, collapses the manuscript
target space to `span {oneL2}`, and identifies its exact orthogonal projector
with the Hilbert constant-mode projection.  It uses Mathlib's uniqueness
characterization of orthogonal projection, rather than a brittle rewrite
under instance-dependent projectors.

`InitializationConstantModeTargetProjection.lean` then connects the existing
target-projection residual event to the canonical rank-one residual event. If
the standard error is `epsilon` and
`epsilon <= (lambda / 4) * (1 - epsilon)`, the triangle inequality gives the
constant-mode relative error required by the positive covariance handoff.
Thus the constant branch can consume the same target-projection condition
when its centered energy is zero.  This does not prove that condition likely,
make either charge subunit, or establish moving covariance/stopped dynamics.

Targeted Lean `4.34.0-rc2` source checks, the dependent module build, and
narrow audits passed for all five declarations; the audits found only
`propext`, `Classical.choice`, and `Quot.sound`.

### Completed substep: constant-target projection probability ledger

`InitializationConstantModeTargetProjectionEvent.lean` selects the exact
projection tolerance `lambda / (4 + lambda)`, proves its scalar budget, and
uses the preceding projector bridge to cover raw covariance failure by either
the scalar covariance lower-tail event or failure of the standard
target-projection residual event.  The companion
`InitializationConstantModeTargetProjectionTail.lean` composes this event
containment with the positive scalar-tail selector and real-measure
subadditivity.  Its resulting raw-covariance failure charge is the existing
one-coordinate grid/Hoeffding charge plus exactly that target-projection
failure probability.

This is a real interface unification, not a probability estimate: no
source-field bound for the target-projection failure, subunit charge, or
adaptive stopped-GD estimate is proved.  Targeted Lean `4.34.0-rc2` source
checks, module builds, and narrow audits passed for all four declarations,
using only `propext`, `Classical.choice`, and `Quot.sound`.

### Completed substep: exact source-output constant ledger

`InitializationConstantModeSourceOutputTail.lean` uses the already proved
exact equality between target-projection residual failure and the off-target
component of the standardized source-output field.  It consequently rewrites
the constant-mode raw covariance tail with no enlargement of the source
charge.  `InitializationConstantModeSourceOutputGoodEvent.lean` supplies the
corresponding complement-probability lower bound in the form consumed by
initialization certificates.

The result identifies the precise analytic random field still requiring a
quantitative tail; it does not bound that field, make the combined charge
subunit, or address covariance evolution and stopped GD.  Targeted Lean
`4.34.0-rc2` source checks and module builds passed for these two changed
modules, and each one-declaration audit found only `propext`,
`Classical.choice`, and `Quot.sound`.

### Completed substep: constant-mode post-entry alternative

`InitializationConstantModeFirstKickCaptureOrPL.lean` names the exact
full-entry feature and residual movement charges.  Outside the already named
constant raw-covariance bad event, it feeds the raw covariance lower form to
the existing first-kick energy transport and obtains the literal
capture-or-PL alternative.  The post-entry companion reindexes this result
to time zero of the exact initialized scheduled run under the same scalar
normalization used everywhere else.

This closes a deterministic constant-branch entry handoff, not its likelihood:
the raw-covariance good event still has to be combined with full entry and
made quantitatively likely, its scalar margin and step budget must be
calibrated, and all positive-time stopped-GD inputs remain open.  Targeted
Lean `4.34.0-rc2` source checks and module builds passed for the two changed
modules.  The narrow audits covered five declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.

### Completed substep: common constant-mode entry-event probability ledger

`InitializationConstantModeEntryEvent.lean` intersects full entry with the
complement of the raw constant-covariance bad event.  Membership in that
single event directly supplies the exact initialized post-entry
capture-or-PL alternative from the preceding deterministic handoff.
`InitializationConstantModeEntryProbability.lean` combines the calibrated
full-entry lower bound and the raw covariance/source-output tail by
real-measure subadditivity, without an independence assumption.  Its one
displayed lower bound contains exactly the full-entry Gaussian budget, the
scalar compactified-grid/Hoeffding charge, and failure of the sharp off-target
source-output event.

This is a correctly joined ledger, not a useful numerical probability: the
source-output failure still has no quantitative bound and the total charge is
not known to be subunit.  It also does not calibrate the scalar/step inputs or
prove any positive-time stopped-GD estimate.  Targeted Lean `4.34.0-rc2`
source checks and module builds passed for these two modules; narrow audits
checked three declarations and found only `propext`, `Classical.choice`, and
`Quot.sound`.

### Completed substep: calibrated constant-mode first-hitting interface

`InitializationConstantModeEntryTailCertificate.lean` turns one calibrated
common entry event into the existing initialized first-hitting certificate.
Its failure is exactly the full-entry, scalar grid/Hoeffding, and off-target
source-output charge; nonnegativity is proved before converting its real
lower bound to native `ENNReal` probability.  The companion
`InitializationConstantModeEntryHitting.lean` then invokes the existing
generic certificate-to-paper-horizon theorem for the actual initialized run.

The calibration is deliberately for one selected `lambda`.  The current
probability selector proves that some positive `lambda` exists, but does not
show that its same value meets the first-kick margin and normalization
equalities.  Nor does it bound the off-target source-output failure, make the
charge subunit, or establish the supplied later stopped-trajectory tail.
Targeted Lean `4.34.0-rc2` source checks and module builds passed for both
modules; narrow audits covered four declarations using only `propext`,
`Classical.choice`, and `Quot.sound`.

### Completed substep: Cauchy degree and actual-Gram covariance interfaces

`RowEnergyCauchyLogDegreeResidual.lean` discharges the factored Cauchy
residual premise at the already-defined fixed-parameter logarithmic degree.
The two companion modules pass that residual directly into the existing
row-energy initialization probability/covariance and initialized-PL handoffs.
They do not prove the supplied high-sector lower form: that analytic premise
remains explicit, so no unconditional covariance or training conclusion is
being claimed.

`InitializationActualTargetGramCovariance.lean` proves the exact finite
identity between every entry of the literal bounded two-target initialization
Gram and the bilinear form of the actual initialized output-source covariance
on the corresponding target basis vectors.  This is the economical bridge for
the raw route: the existing Cauchy source error can now be transferred to
covariance error before a finite `2 x 2` entry/determinant comparison.  It
does not transfer a raw determinant lower bound to the high sector; the
existing comparison is only high `<=` raw, so a reverse/null-sector estimate
or an independent high-Gram lower tail is still required.

Targeted Lean `4.34.0-rc2` source checks and module builds passed for exactly
the four changed modules:

```text
lake env lean MMNNTrain/RowEnergyCauchyLogDegreeResidual.lean
lake build MMNNTrain.RowEnergyCauchyLogDegreeResidual
lake env lean MMNNTrain/RowEnergyLogDegreeCovarianceProbability.lean
lake build MMNNTrain.RowEnergyLogDegreeCovarianceProbability
lake env lean MMNNTrain/RowEnergyLogDegreePL.lean
lake build MMNNTrain.RowEnergyLogDegreePL
lake env lean MMNNTrain/InitializationActualTargetGramCovariance.lean
lake build MMNNTrain.InitializationActualTargetGramCovariance
```

The narrow audits covered five declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.

### Completed substep: Cauchy covariance-to-determinant transfer

`InitializationActualTargetGramErrorTransfer.lean` identifies a raw
direct-Taylor target-Gram entry with the direct compression covariance form and
then compares it with the literal actual Gram.  A source error `delta` loses
exactly `(2 * delta + delta^2) * ||basis_i|| * ||basis_j||`; no coordinatewise
factorial envelope, outer-row truncation, or surrogate Gram enters this step.

`InitializationActualTargetGramDeterminantTransfer.lean` applies the existing
real `2 x 2` entrywise determinant theorem to those four exact entry losses.
Thus a future bounded actual-Gram reference event plus a Cauchy source-error
event directly produces a raw direct-Taylor determinant event.  This is a
deterministic splice only: it still needs their measurable joint probability
bound and a positive reference determinant, and it cannot yield high-sector
coercivity because the present high-to-raw comparison has the wrong direction.

Targeted source checks and module builds passed for both changed modules; the
four audited declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.

### Completed substep: Cauchy--actual-reference determinant ledger

`InitializationCauchyActualReferenceDeterminantEvent.lean` intersects the
feature row-energy Cauchy event with the complement of the already bounded
actual target-Gram reference event.  On that literal joint event it proves the
non-amplitude raw direct-Taylor determinant event with the exact threshold
from the prior covariance-to-entry losses.

`InitializationCauchyActualReferenceDeterminantProbability.lean` applies the
standard real-measure intersection lemma.  Any row-energy lower probability
and actual-reference upper failure charge now give one lower probability for
the raw determinant event, with loss `lower - failure`.  The existing
row-energy and actual-reference theorems can be supplied to this ledger, but
the resulting reference determinant positivity and scalar compatibility still
remain analytic assumptions; it does not establish high-sector coercivity or
the stopped-path residual condition.

Targeted source checks and module builds passed for both modules.  The narrow
audits checked three declarations and found only `propext`, `Classical.choice`,
and `Quot.sound`.  The Lean source count is now 118,096; the prior end-to-end
estimate of 164,974--193,974 lines remains unchanged.

### Implemented next: positive-reference Cauchy determinant ledger

`InitializationCauchyPositiveReferenceDeterminantProbability.lean` composes
the Cauchy--actual-reference ledger with the existing two-row near-identity
witness.  For width `2 + m`, rank `1 + s`, and positive centered target
energy, it selects half of the now-proved positive population-reference
determinant as the baseline.  Thus the Cauchy determinant probability result
no longer asks callers to assume reference positivity.

This is only qualitative positivity: it supplies no numerical lower rate for
that determinant, no compatibility showing the accumulated error is smaller
than the selected half-baseline, and no high-sector or stopped-dynamics
coercivity.  Those remain the relevant analytic gaps.  Verification of this
new module was deferred until the implementation batch ended, as requested.

`InitializationCauchyPositiveReferenceDeterminantExplicitProbability.lean`
then supplies the two existing finite tail bounds to that ledger.  Its single
literal lower probability subtracts the Cauchy hidden/lattice/row-energy
charge and the bounded actual-reference charge from one.  This avoids any
independence claim and leaves every remaining quantitative premise visible.

Targeted Lean `4.34.0-rc2` source checks and module builds passed for exactly
these two new modules.  A narrow audit checked four declarations and found
only `propext`, `Classical.choice`, and `Quot.sound`.  The Lean source count is
now 118,252; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: raw Cauchy determinant-to-PL bridge

`InitializationCauchyActualReferenceRawPL.lean` feeds the Cauchy/reference
raw determinant event into the existing finite uncut direct-Taylor covariance
and trace theorems.  With explicit nonnegative determinant threshold,
coefficient, and target-relative residual premises, it proves the actual
initial population-gradient PL inequality.  This bypasses the old
high-sector lower-form premise rather than attempting an invalid reversal of
the high `<=` raw covariance comparison.

The target-relative residual estimate and the scalar positivity conditions
remain analytic inputs, and this is only an initial-time result: it does not
give their stopped-path transport or the final first-hitting theorem.

`InitializationCauchyPositiveReferenceRawPL.lean` specializes the same PL
bridge to positive centered target energy at widths `2 + m`, ranks `1 + s`.
It derives the positive population reference through the existing two-row
witness and uses half its determinant, so this initial PL result has no
separate reference-determinant hypothesis.

### Implemented next: named raw-PL scalar budgets

`InitializationCauchyActualReferenceRawPLCalibration.lean` names the exact
six-entry determinant loss and normalized raw PL coefficient.  It proves that
loss strictly below the baseline makes the determinant threshold positive, and
that one explicit denominator-scaled inequality makes the coefficient
positive.  These are algebraic interfaces only: choosing parameters that meet
them while retaining a useful probability bound is still the numerical
analytic task.

Targeted Lean `4.34.0-rc2` source checking and the module build passed for
this new module.  A narrow audit checked five declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The Lean source count is now
118,493; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: qualitative small raw-PL tolerance

`InitializationCauchyActualReferenceRawPLSmallTolerance.lean` supplies the
economical scalar selector missing from the raw Cauchy route.  For every
strictly positive determinant baseline, continuity at zero gives a strictly
positive Cauchy tolerance for which both the six-entry determinant loss is
below that baseline and the explicit normalized raw-PL coefficient budget is
strict.  It is a single topological proof, reusing the named loss and
threshold instead of expanding six entries again.

The reference tolerance is intentionally fixed to zero.  Consequently this
does not turn the actual-reference tail into a useful positive-probability
estimate: a nonzero reference tolerance compatible with the finite tail, the
target-relative residual event, and its stopped-path transport remain genuine
analytic gaps.

Targeted Lean `4.34.0-rc2` source checking and the module build passed for
this new module.  A narrow audit checked its one declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The Lean source count is now
118,589; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: positive-reference raw-PL calibration

`InitializationCauchyPositiveReferenceRawPLCalibration.lean` specializes the
small-tolerance selector using the existing two-row near-identity witness. For
positive centered target energy at widths `2 + m` and ranks `1 + s`, it
returns one positive Cauchy tolerance at which both the half-reference raw
determinant threshold and the normalized raw-PL coefficient are strictly
positive. This removes all caller-selected scalar sign premises from that
initial-time specialization.

The selected reference tolerance remains zero, so this composition cannot
yet be fed into a nontrivial actual-reference concentration tail. The
target-relative residual estimate, a compatible positive reference tail, the
joint probability ledger, and stopped-path transport are still open.

Targeted Lean `4.34.0-rc2` source checking and the module build passed for
this new module. A narrow audit checked its one declaration and found only
`propext`, `Classical.choice`, and `Quot.sound`. The Lean source count is now
118,637; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: raw Cauchy residual-shell probability ledger

`MeasureRealIntersectionLowerBound.lean` adds the standard lower-bound form
of the two-good-event union bound. `InitializationCauchyRawJointProbability.lean`
uses it to join any projected-high residual-shell lower bound with any raw
direct-Taylor determinant lower bound; neither event is treated as independent.
`InitializationCauchyRawJointExplicitProbability.lean` then supplies the
existing positive-reference Cauchy/reference determinant ledger. Its literal
joint lower bound is the shell lower bound minus exactly the Cauchy row-energy
charge and the bounded actual-reference charge.

This establishes the previously missing joint initialization ledger, not a
useful probability. The current selector fixes reference tolerance to zero,
whereas this explicit tail uses a potentially positive reference tolerance;
calibrating these together, making all charges subunit, and transporting the
relative-residual condition through stopped GD remain open.

Targeted Lean `4.34.0-rc2` source checks and individual module builds passed
for all three new files. Narrow audits checked their three declarations and
found only `propext`, `Classical.choice`, and `Quot.sound`. The Lean source
count is now 118,790; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: initial PL on the raw joint event

`InitializationRawJointPL.lean` consumes the exact intersection event from
the preceding ledger. The residual shell supplies the target-projection
relative-residual estimate, while the second component supplies the raw
direct-Taylor determinant certificate at the existing logarithmic degree.
Together with the standard full-entry source-error bound, the existing raw
compression theorem yields the literal initial population-gradient PL
inequality.

This is deliberately an initial-time implication. It retains the explicit
nonnegative coefficient and shell-budget premises, proves neither that the
coefficient is positive for the tail's reference tolerance nor the required
stopped-path relative-residual transport.

Its targeted Lean `4.34.0-rc2` source check and module build passed. A narrow
audit checked its one declaration and found only `propext`, `Classical.choice`,
and `Quot.sound`. The Lean source count is now 118,859; the end-to-end estimate
remains 164,974--193,974 lines.

### Implemented next: positive two-tolerance raw-PL calibration

`InitializationCauchyRawPLPositiveReferenceTolerance.lean` proves that strict
raw-PL scalar budgets persist when the reference tolerance moves from zero to
a positive value. `InitializationCauchyRawPLTwoTolerance.lean` composes this
with the existing positive Cauchy-tolerance selector. Finally,
`InitializationCauchyPositiveReferenceRawPLTwoTolerance.lean` specializes
the result to the two-row witness: positive centered target energy selects
positive Cauchy and reference tolerances at which both the half-reference raw
determinant threshold and normalized raw-PL coefficient are strictly positive.

This removes the prior scalar incompatibility with a nonzero reference tail.
`InitializationCauchyPositiveReferenceRawPLTailTolerance.lean` further splits
the selected positive reference tolerance into equal positive tail parameters
`epsilon` and `rho`, preserving both strict margins at `epsilon + rho`.
Proving the finite-tail side conditions at that selected scale, making the
combined charge subunit, and establishing stopped-path transport remain open.

Targeted Lean `4.34.0-rc2` source checks and individual module builds passed
for all four new files. Narrow audits checked their four declarations and
found only `propext`, `Classical.choice`, and `Quot.sound`. The Lean source
count is now 119,054; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: positive raw-PL relative-error selector

`RawPLPositiveRelativeError.lean` completes the scalar rate selection step.
For every strictly positive normalized raw coefficient, continuity at zero
selects a strictly positive relative-residual tolerance below one for which
the final factor `coefficient * (1 - relativeError)^2 - 2 * relativeError` is
strictly positive. This avoids hard-coding an unnecessarily restrictive error
fraction.

This is not a residual estimate: it does not show the initialization or a
stopped trajectory satisfies the selected relative-error event. The remaining
work is analytic/probabilistic realization of that event and calibration of
all tail and dynamics budgets.

Its targeted Lean `4.34.0-rc2` source check and module build passed. A narrow
audit checked its one declaration and found only `propext`, `Classical.choice`,
and `Quot.sound`. The Lean source count is now 119,109; the end-to-end estimate
remains 164,974--193,974 lines.

### Implemented next: complete positive raw initial-PL scalar calibration

`InitializationCauchyPositiveReferenceRawPLFullCalibration.lean` composes the
positive Cauchy tolerance, positive `epsilon + rho` tail split, and positive
relative-error selectors. For positive centered target energy, it selects all
four positive parameters with relative error below one and a strictly positive
final raw initial-PL factor. No free scalar sign or smallness premise remains
in this finite two-row calibration.

This does not realize the selected tail and residual events, prove their
combined lower probability is useful, or transport the relative-residual
estimate through the stopped trajectory. Those are the remaining substantive
analytic/probabilistic and dynamics gaps.

Its targeted Lean `4.34.0-rc2` source check and module build passed. A narrow
audit checked its one declaration and found only `propext`, `Classical.choice`,
and `Quot.sound`. The Lean source count is now 119,145; the end-to-end estimate
remains 164,974--193,974 lines.

Targeted Lean `4.34.0-rc2` source checks and module builds passed for exactly
these two new modules.  A narrow audit checked two declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.  The Lean source count is now
118,411; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: rank-relative Cauchy/reference determinant ledger

`InitializationCauchyPositiveReferenceRelativeBandProbability.lean` connects
the positive-reference Cauchy determinant event to the existing
rank-relative Gaussian-chord reference tail.  Its literal lower probability
is one minus the Cauchy row-energy failure and the four-entry rank-relative
reference failure.  This is shorter and less restrictive than requiring the
absolute profile/deviation tail's pointwise grid condition, while preserving
the exact finite-tail charges and making no independence claim.

The new interface still requires the relative-band rank mesh inequality,
nonnegative tail parameters, and the envelope-scaled mesh budget.  It neither
selects those parameters nor proves that the two displayed failures have
useful total mass.  It also has no residual-shell realization or
stopped-trajectory transport, so it is not evidence for the manuscript's
global main theorem.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  A narrow audit checked its two declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The Lean source count is now 119,224;
the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: rank-relative raw joint-event ledger

`InitializationCauchyRelativeBandRawJointProbability.lean` joins the
rank-relative Cauchy/reference determinant lower bound to any projected-high
residual-shell lower bound.  The exact result is the shell probability minus
the Cauchy row-energy charge and the rank-relative four-entry reference
charge.  It reuses the standard intersection lower bound and makes no
independence assertion.

This is the useful stopping point for the composition: the existing raw-joint
PL theorem already converts a point of the joint event into the initial PL
inequality.  A probability theorem merely restating that inclusion incurred
substantial elaboration cost and was intentionally not retained.  The actual
open tasks are to make the displayed charge useful, realize the residual
shell, and transport it along the stopped path.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  A narrow audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The Lean source count is now 119,301;
the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: calibrated hidden-energy rank-relative ledger

`InitializationCauchyPositiveReferenceRelativeBandHiddenEnergyProbability.lean`
instantiates the relative-band reference tail's row-energy threshold from an
explicit positive failure budget.  The new displayed charge is exactly the
grid-squared rank-relative charge plus `failureBudget / 2`, reusing the
existing calibrated all-hidden-row energy identity.  This removes one free
tail scale from the Cauchy determinant ledger without expanding a second
exponential proof.

The rank mesh inequality, profile/absolute-tail mesh budget, centered-tail
parameter, and Cauchy conditions remain visible.  There is still no proof that
the total charge is useful, no selected residual-shell lower probability, and
no stopped-dynamics transport.  The manuscript's main theorem therefore
remains open.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  A narrow audit checked its two declarations and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The Lean source count is now 119,386;
the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: fixed-mesh rank-relative charge calibration

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCompactifiedChargeCalibration.lean`
shows that for each fixed compactified mesh the exact grid-squared
rank-relative charge can be driven below any positive budget.  It uses the
existing two-term selector at budget `epsilon / (gridSquared + 1)`, retaining
the accompanying uniform profile-radius conclusion.

This closes only one term of the finite reference-tail calculation.  It does
not provide the profile/absolute-tail mesh inequality, centered fluctuation
control, a subunit total ledger, a residual-shell event, or stopped-path
transport.  Those remain the substantive blockers to the global theorem.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  A narrow audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The Lean source count is now 119,437;
the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: two-target calibrated mesh-budget selector

`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeBandHiddenEnergyMeshChoice.lean`
uses strict slack in the profile part of the two-target mesh budget to select
both compactified resolution and the calibrated hidden-row failure budget.
It removes the remaining absolute-tail mesh-excess term by reusing the
existing selector, including the zero-envelope edge case.

The premise still requires strict profile slack.  Selecting `delta` and `eta`
to obtain it, controlling the centered target-test Hoeffding charge, making
the full probability ledger subunit, and transporting the residual condition
through stopped GD all remain open.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  A narrow audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The Lean source count is now 119,527;
the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: joint profile-mesh and rank-charge calibration

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshCalibration.lean`
jointly selects width, rank, `delta`, and `eta` so the explicit relative-band
profile mesh deviation and rank-relative charge each meet arbitrary positive
budgets.  It uses a small `delta` for the deterministic mesh term and combines
the existing profile and rank selectors without duplicating concentration
arguments.

This now supplies the strict profile slack needed by the two-target mesh
selector, but does not control the target-test centered Hoeffding term or the
full ledger.  The residual-shell realization and stopped dynamics remain
separate, unproved obligations.

Targeted Lean `4.34.0-rc2` source checking and the individual module build
passed.  A narrow audit checked its sole declaration and found only `propext`,
`Classical.choice`, and `Quot.sound`.  The Lean source count is now 119,581;
the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: exact centered-tail width normalization

`TargetCenteredBasisRepresentative.lean` proves the shared two-target
envelope is at least one and positive.  The new
`InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailVariance.lean`
uses the existing normalization cancellation theorem to evaluate the complete
finite Hoeffding variance sum exactly as `envelope^4 / n`.  The follow-on
`InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailExplicit.lean`
rewrites the existing global four-entry centered tail with that identity.
Thus the target-test centered fluctuation has a literal width-linear exponent,
with no new truncation or conditioning charge.

The next analytic milestone is a *joint* selector, not another restatement of
Hoeffding: it must make this centered charge compatible with the mesh-selected
width, rank charge, Cauchy source failures, and a positive residual-shell
probability.  The residual-shell realization and stopped-path transport remain
separate main-theorem obligations.  Targeted source checks and individual
builds passed for the three changed Lean files; the narrow audit covered ten
declarations using only standard axioms.  The Lean source count is now
119,690, while the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: isolated centered-tail width selector

`InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailWidthCalibration.lean`
uses Mathlib's exponential decay at infinity to choose a nonzero width at
which the explicit centered four-entry target-test charge is below any given
positive budget.  Its second theorem applies that choice to the actual
initialized event, so this is a probability selector rather than a purely
algebraic rewrite.

The selector is intentionally not advertised as joint calibration: its width
has not yet been reconciled with the profile/mesh width, rank charge, Cauchy
failures, or a positive residual-shell lower bound.  Targeted source checking,
the individual module build, and a two-declaration standard-axiom audit
passed.  The Lean source count is now 119,767; the end-to-end estimate remains
164,974--193,974 lines.

### Implemented next: common profile/rank/centered-tail selector

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandJointTailCalibration.lean`
selects one width, rank, relative-band scale, and profile tolerance at which
the profile mesh deviation, unmeshed rank charge, and explicit centered
target-test charge separately meet arbitrary positive budgets.  The key
economy is an intersection of the two width-exponential eventualities before
the witness is chosen, rather than incompatible post hoc width selections.

The next finite-tail obstruction is sharply localized: the hidden-energy mesh
selector chooses a grid resolution depending on this data, but that resolution
multiplies the rank charge by its grid square.  No theorem yet makes those two
choices compatible.  The full Cauchy/residual probability and stopped dynamics
also remain open.  Targeted source checking, the individual module build, and
a one-declaration standard-axiom audit passed.  The Lean source count is now
119,911; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: two-target pre-grid mesh calibration

`InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeBandJointMeshCalibration.lean`
combines the common profile/rank/centered-tail selector with the existing
hidden-energy mesh selector.  One returned tuple now satisfies the literal
two-target mesh budget, the unmeshed rank budget, and the centered target-test
budget simultaneously.  Its profile allowance is chosen as the mesh budget
divided by twice the squared target envelope, providing the strict slack
needed by the mesh theorem without a duplicate tail argument.

This does not conceal the remaining finite-tail issue: the selected grid
multiplies the rank charge by `(N + 1)^2`, and no compatible selection theorem
for that product exists yet.  Cauchy/residual closure and stopped dynamics are
also still open.  Targeted source checking, the individual module build, and
a one-declaration standard-axiom audit passed.  The Lean source count is now
119,982; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: polynomial rank-charge decay

`InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandPolynomialDecay.lean`
identifies the variance-free relative-band Chernoff charge as the sum of two
strictly subunit geometric sequences and invokes Mathlib's
polynomial-times-geometric decay theorem.  It proves that multiplying this
rank charge by any fixed polynomial still tends to zero.

This supplies one required analytic ingredient for the grid-square closure,
but not the other: an explicit polynomial upper bound for the mesh selected
from the width/rank data is still absent.  No full tail, residual event, or
stopped dynamics conclusion follows.  Targeted source checking, the individual
module build, and a two-declaration standard-axiom audit passed.  The Lean
source count is now 120,071; the end-to-end estimate remains 164,974--193,974
lines.

### Implemented next: explicit compactified mesh resolution

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMeshExplicitResolution.lean`
defines the compactified mesh by a ceiling.  It proves the resolution is
positive, records its explicit upper bound, and proves that this choice makes
the complete mesh excess smaller than its budget once the exponential energy
term has been allocated half that budget.  The proof uses only the standard
ceiling inequalities and avoids an opaque existence witness.

This makes the grid/rank closure quantitatively accessible: combined with the
polynomial rank-charge decay, the remaining work is a synchronized diagonal
choice of width, rank, and energy cutoff.  No such diagonal theorem, full
probability closure, or stopped-dynamics result is claimed here.  Targeted
source checking, the individual module build, and a five-declaration
standard-axiom audit passed.  The Lean source count is now 120,174; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: reusable polynomial--exponential decay

`PolynomialExponentialNatDecay.lean` scales Mathlib's standard
`x^k exp(-x)` limit to positive rates along natural widths.  This gives the
common asymptotic fact needed by the diagonal energy, profile, and centered
tail calculations without reproving an analytic limit for each charge.

It is only a reusable building block; no parameters, full probability, or
stopped dynamics are selected by it.  Targeted source checking, the individual
module build, and a one-declaration standard-axiom audit passed.  The Lean
source count is now 120,211; the end-to-end estimate remains 164,974--193,974
lines.

### Implemented next: diagonal width-rank-cutoff mesh calibration

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMesh.lean` chooses
one common natural parameter for width, hidden rank, and energy cutoff.  It
proves the mesh coefficient is then quadratic, the energy term vanishes, and
a ceiling-selected positive mesh satisfies both a quadratic resolution bound
and the strict mesh-excess budget.

This is the constructive diagonal scaffold for the remaining grid/rank
closure.  The actual combined tail still needs to multiply this grid bound by
the rank-geometric, profile, and centered exponential charges.  No full
probability, residual-shell, or stopped-dynamics result is claimed.  Targeted
source checking, the individual module build, and a three-declaration
standard-axiom audit passed.  The Lean source count is now 120,285; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: diagonal grid-squared rank-charge decay

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRankDecay.lean`
proves the missing rank-side half of the diagonal finite-grid estimate.  It
uses the explicit quadratic ceiling bound for the compactified mesh to bound
`(N + 1)^2` by a constant times the fourth power of the common parameter, then
applies the existing polynomially weighted relative-band Chernoff decay.  Thus
the *actual* grid-squared universal rank charge tends to zero along one common
width-rank-cutoff diagonal; no incompatible separately selected mesh and rank
remain in this term.

The theorem deliberately covers only the universal rank Chernoff charge.  The
profile and centered Hoeffding charges, the Cauchy/residual ledger, a common
subunit failure budget, and the stopped-trajectory probability transfer remain
open.  Targeted Lean `4.34.0-rc2` source checking, the individual module build,
and a one-declaration standard-axiom audit passed.  The Lean source count is
now 120,370; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: common diagonal complete failure ledger

The diagonal rank-grid estimate has now been factored into a generic
fourth-power transfer lemma.  The new profile and centered-tail modules prove
that the same grid square absorbs the profile Hoeffding and simultaneous
two-target Hoeffding charges.  Finally,
`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRelativeBandTailDecay.lean`
combines those with the existing all-row energy decay: for every fixed
positive relative tolerance, profile scale, target tolerance, mesh budget,
and failure budget, one common sufficiently large width/rank/cutoff makes the
literal displayed relative-band, centered, and energy failure ledger strictly
subunit.  This replaces the former incompatible sequence of separate width,
rank, mesh, and cutoff witnesses.

This is an initialization-tail calibration, not the final theorem.  It has not
yet selected the profile scale and relative tolerance from the actual
determinant margin, connected this subunit ledger to every Cauchy/residual
event, realized the residual shell, or discharged the moving-residual PL
condition in the stopped dynamics.  Targeted Lean `4.34.0-rc2` source checks,
the terminal individual module build, and standard-axiom audits of all four
changed modules passed.  The Lean source count is now 120,674; the end-to-end
estimate remains 164,974--193,974 lines.

### Implemented next: fixed-width diagonal positive margin

`InitializationCauchyDiagonalPositiveReferenceCalibration.lean` exposes the
existing positive determinant-threshold and raw-PL tolerance selection at a
literal diagonal width `(t,t)`.  It confirms that every fixed selected width
has a positive reference-margin branch whenever centered target energy is
positive.

This deliberately does not solve the next global step: the tail calibration
can select a different width after its reference tolerance is chosen.  A
uniform compatibility/lower-margin lemma is still required.  Targeted Lean
`4.34.0-rc2` source checking, the individual module build, and a
one-declaration standard-axiom audit passed.  The Lean source count is now
121,442; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: direct diagonal Cauchy handoff

`InitializationCauchyDiagonalRelativeBandHandoff.lean` removes the final
finite index mismatch between the diagonal tail calibration and the Cauchy
theorem: every selected `(t,t)` package is translated internally to the
theorem's `(2+m,1+s)` convention.  With a supplied Cauchy certificate, it
therefore yields the literal direct-Taylor determinant-event lower bound with
the same calibrated failure budget.

The Cauchy certificate remains a genuine analytic hypothesis, and no
residual-shell or stopped-dynamics conclusion follows from this connector.
Targeted Lean `4.34.0-rc2` source checking, the individual module build, and
a one-declaration standard-axiom audit passed.  The Lean source count is now
121,328; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: logarithmic-degree Cauchy certificate

`InitializationCauchyDiagonalRelativeBandLogDegree.lean` instantiates the
already implemented fixed-parameter logarithmic Cauchy degree.  The diagonal
direct-Taylor determinant-event lower bound now has no certificate premise:
any positive chosen tolerance produces the required degree automatically.

This does not make the event useful by itself.  The determinant threshold
still needs a compatible positive margin, and the residual-shell and
moving-residual stopped-dynamics arguments remain.  Targeted Lean `4.34.0-rc2`
source checking, the individual module build, and a one-declaration
standard-axiom audit passed.  The Lean source count is now 121,398; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: calibrated-budget Cauchy handoff

`InitializationCauchyRelativeBandHiddenEnergyFailureBudget.lean` consumes an
arbitrary strict upper bound on the literal calibrated relative-band
hidden-energy failure and substitutes that budget into the existing Cauchy
direct-Taylor determinant lower bound.  This is the exact conditional handoff
needed by the diagonal tail selector: no second tail estimate or silent
renormalization of its failure probability is introduced.

The Cauchy degree certificate remains an explicit hypothesis, as it should:
the present module does not claim that its analytic bounds or determinant
margin have been calibrated.  Targeted Lean `4.34.0-rc2` source checking, the
individual module build, and a one-declaration standard-axiom audit passed.
The Lean source count is now 121,247; the end-to-end estimate remains
164,974--193,974 lines.

### Implemented next: diagonal mesh-to-Cauchy failure calibration

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalActualTailCalibration.lean`
rewrites the common grid-weighted diagonal ledger into the literal
`targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure` used by
the Cauchy determinant interface, with its calibrated row-energy threshold.
The successor
`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailCalibration.lean`
selects the relative tolerance, profile scale, width/rank, compactified mesh,
and failure budget simultaneously.  Its conclusion supplies both the exact
deterministic mesh inequality required by the relative-band target-test tail
and an arbitrarily small literal failure charge.

This makes the stochastic input to the existing Cauchy determinant tail
constructive.  It does **not** calibrate the complex-disk Cauchy certificate
or determinant margin, prove a positive residual-shell probability, or turn
the resulting initialization event into moving-residual PL control.  Targeted
Lean `4.34.0-rc2` source checks, the terminal individual module build, and
standard-axiom audits of both changed modules passed.  The Lean source count
is now 121,109; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: actual population-reference event

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalPopulationReferenceTail.lean`
applies the calibrated mesh-and-failure package to the existing relative-band
probability theorem.  It now returns an actual compactified target-test
population-reference bad event with probability strictly below any prescribed
positive budget, alongside the exact deterministic mesh inequality.  Thus the
diagonal calculation is no longer only a formal charge estimate.

The remaining boundary is structural: a positive determinant margin and the
complex-disk Cauchy certificate must be made compatible with these selected
parameters, and the resulting initialization event still needs a residual
shell and stopped-trajectory globalization.  Targeted Lean `4.34.0-rc2`
source checking, the individual module build, and a one-declaration
standard-axiom audit passed.  The Lean source count is now 121,183; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: uniform-reference deterministic preparation

`InitializationCauchyUniformReferenceCalibration.lean` proves that every
entry of the exact two-target population reference is bounded by one half of
the squared target-representative envelope, uniformly in width and hidden
rank.  It also proves that both the raw direct-Taylor determinant threshold
and the raw initial PL coefficient are monotone in their supplied determinant
baseline.  Consequently, a future uniform lower bound for the diagonal
reference determinant can be converted into one fixed tolerance before the
tail selector runs; no width-dependent reference-entry growth remains in that
scalar step.

This is deterministic preparation, not the missing uniform lower bound
itself.  In particular, pointwise positivity at each width still cannot be
used to choose the tolerance before the diagonal tail.  The module has passed
a targeted Lean `4.34.0-rc2` source check and a three-declaration
standard-axiom audit.  The Lean source count is now 121,568; the end-to-end
estimate remains 164,974--193,974 lines.

### Implemented next: uniform tolerance reduction

The same module now proves
`exists_pos_uniform_directTaylorActualReferenceRawPL_tailTolerances_of_det_lower`.
Given a positive `d` which lower-bounds the deterministic target-reference
determinant, it constructs one positive Cauchy tolerance and two equal,
positive tail tolerances.  Those scalars work uniformly for every width/rank
whose reference determinant is at least `d`: the literal half-reference
direct-Taylor determinant threshold and raw initial-PL coefficient are both
strictly positive.  This formally eliminates the former quantifier-order
gap between choosing a tolerance and choosing a diagonal tail width.

The theorem is intentionally conditional on the uniform determinant bound;
it neither manufactures that analytic coercivity estimate from pointwise
positivity nor closes the residual-shell or stopped-dynamics arguments.
Targeted Lean `4.34.0-rc2` source checking and the four-declaration
standard-axiom audit passed.  The Lean source count is now 121,836; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: limiting sine-feature separation

`InitializationLimitSineFeatureSeparation.lean` formalizes the elementary
injectivity seed of the manuscript's limiting-kernel argument.  On the full
training interval, the interior feature `x ↦ sin(x / 2)` lies inside the
strict-monotonicity interval for sine and therefore separates every distinct
pair of source points.  Its cosine factor is strictly positive there, and
the source derivative is exactly `cos(x / 2) / 2`.  These statements reuse
Mathlib's trigonometric monotonicity and differentiation theorems.

This is only the first analytic component: turning separation into strict
positive definiteness of the limiting Gaussian kernel, quantitative finite
covariance convergence, and the required uniform determinant lower bound
remain open.  Targeted Lean `4.34.0-rc2` source checking and a
five-declaration standard-axiom audit passed.  The Lean source count is now
121,894; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: Stone--Weierstrass source algebra

The limiting sine-feature module now packages `x ↦ sin(x / 2)` as a
continuous map on the compact training interval.  Its generated real
subalgebra separates points, so Mathlib's Stone--Weierstrass theorem supplies
uniform approximation of every continuous source function by members of that
algebra.  This replaces the manuscript's density invocation with an existing
verified library theorem and isolates the remaining model-specific step:
embed the relevant coordinate algebra into the limiting Hilbert-feature
construction and transfer its tensor identities to vanishing residuals.

No Gaussian-kernel strict-positive-definiteness or finite-width convergence
claim is made here.  Targeted Lean `4.34.0-rc2` source checking and a
nine-declaration standard-axiom audit passed.  The Lean source count is now
121,926; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: diagonal reference-limit handoff

`InitializationCauchyUniformReferenceCalibration.lean` now exposes its
scalar construction on an arbitrary width--rank index set, with the original
uniform theorem retained as a corollary.  The new
`InitializationCauchyDiagonalReferenceLimit.lean` applies that construction
to the diagonal: convergence of the actual two-target population-reference
matrices to a positive-determinant limit gives an eventual half-determinant
floor, followed by one fixed Cauchy tolerance and two fixed split tolerances
that work at every sufficiently large diagonal width.

This removes the tolerance/width quantifier cycle from the analytic tail.
It does not assert the model-specific diagonal reference convergence or
positive limiting determinant; those remain the next genuine analytic
obligation.  Per the requested implementation-first workflow, targeted
Lean checking and the axiom audit for these edited files are deferred.  The
Lean source count is now 122,039; the end-to-end estimate remains
164,974--193,974 lines.

The subsequent source audit rules out an uneconomical detour.  The existing
uniform-block Hoeffding modules concentrate the chord profile only around its
literal finite mean; they do not identify that mean with a limiting kernel.
Moreover, `InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailObstruction.lean`
proves that the current reference-centred high-tail charge is already greater
than one half at a sub-reference deviation, so refining the present mesh
union cannot yield the needed subunit tail.  The next proof must instead
calculate the profile mean/diagonal kernel limit and establish its strict
two-target determinant, then feed that result into the new handoff.

### Implemented next: exact uniform-block profile center

`InitializationUniformFixedBlockHiddenChordProfileMean.lean` now identifies
the Hoeffding center exactly.  Each hidden frequency/phase pair has the
existing product normalized-interval law, so every squared sine-chord
summand has the same two-coordinate integral and the finite center is exactly
`n` times that integral.  This removes the finite-width normalization
ambiguity in the proposed diagonal reference limit.

The calculation does not evaluate the two-variable integral, prove convergence
of the Gaussian product factor, or establish the limiting determinant.  As
with the preceding handoff, its targeted source check and axiom audit are
deferred under the requested implementation-first workflow.

### Implemented next: diagonal Gaussian profile normalization

`InitializationUniformFixedBlockGaussianChordProfileMean.lean` substitutes
that exact center into the conditional Gaussian product.  At diagonal width
`t > 0` it proves the literal identity
`(sqrt (1 + q / (9 * t)))⁻¹ ^ t / 2`, where `q` is the fixed common
two-uniform-coordinate squared sine-chord mean.  Thus both initialization
variance factors are eliminated before taking the limit; the next analytic
calculation is precisely its exponential limit and strict determinant.

This module is likewise implemented but intentionally not yet source-checked
or axiom-audited in the current batch.  The Lean source count is now 122,176;
the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: diagonal inverse-product limit

`InitializationUniformFixedBlockGaussianChordProfileLimit.lean` invokes
Mathlib's existing `Real.tendsto_one_add_div_pow_exp` to prove the exact
inverse-product asymptotic `exp (-q / 9)`, and its covariance-normalized
square-factor form `exp (-q / 9) / 4`.  This avoids a new logarithmic
asymptotic proof and supplies the scalar limit needed to finish the Gaussian
factor itself through nonnegative square roots.

The source/kernel integration and strict limiting determinant remain open;
this newest implementation is also awaiting the deferred targeted check.

### Implemented next: exact diagonal profile-factor limit

The same limit module now uses Mathlib's finite-product square-root theorem
and continuity of `sqrt` to prove the full Gaussian factor converges to
`exp (-q / 18) / 2`.  Combined with the exact finite-profile-center identity,
this gives a checked-target-to-be diagonal asymptotic for the conditional
Gaussian profile factor itself, with no remaining scalar normalization or
asymptotic premise.  The remaining reference-kernel step is to transfer this
pointwise profile-factor limit through the initialization expectation and
the two source integrals, then prove its limiting determinant is positive.

### Implemented next: deterministic reference centering

`InitializationUniformFixedBlockGaussianChordReferenceCenter.lean` proves
that the actual deterministic Gaussian-chord reference kernel lies within
the existing Hoeffding profile radius of the Gaussian factor evaluated at its
literal finite profile center.  This is a direct expectation consequence of
the profile interval and monotonicity; it does not use the obstructed
reference-centred high-tail bound.  Coupled with the preceding exact center
and factor limit, it reduces diagonal reference-kernel convergence to making
the already explicit profile radius vanish uniformly over the source square.

### Implemented next: uniform diagonal reference-centering decay

`InitializationUniformFixedBlockGaussianChordReferenceRadiusDecay.lean`
chooses the profile tolerance `9 rho t` and upgrades the existing radius
envelope to an eventual bound below any `rho > 0`, uniformly in both source
variables.  It then transfers this to the actual deterministic diagonal
reference kernel using the new centering lemma.  This closes the stochastic
profile-centering component of diagonal kernel convergence without the
non-subunit high-tail estimate; the remaining component is the source-space
passage from the pointwise factor limit to the limiting reference matrix and
its strict determinant.  All files in this implementation batch remain
awaiting the requested deferred targeted verification.  The Lean source count
is now 122,425; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: actual pointwise diagonal reference-kernel limit

`InitializationUniformFixedBlockGaussianChordReferenceLimit.lean` combines
the uniform deterministic centering decay with the exact Gaussian-factor
limit.  It proves that the actual diagonal population reference kernel tends
at every source pair to
`exp (-uniformSineChordSqMean x y / 18) / 2`.  Thus the remaining determinant
gap is no longer a probabilistic reference-tail issue: it is precisely the
source-integral convergence and strict positive definiteness of this explicit
limiting kernel.

### Implemented next: explicit diagonal source-integral matrix limit

`InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceLimit.lean`
defines the literal two-by-two source-integral matrix for that kernel.  It
uses the already available bounded target representatives and Mathlib's
dominated-convergence theorem to obtain entrywise, matrix, and determinant
convergence of the actual diagonal population reference to this matrix.  It
also obtains positive semidefiniteness of the limit by closedness of the
positive-semidefinite cone, and hence records its nonnegative determinant.
The Cauchy handoff is now instantiated directly from strict positivity of
this one explicit determinant: no separate reference-convergence hypothesis
remains.

The remaining reference gap is genuinely strict: prove that the explicit
limiting Gaussian-chord kernel has positive determinant on the actual
two-target source tests.  Neither semidefiniteness nor the newly proved
strict positivity of individual sine-chord distances implies that determinant
without the model-specific kernel/density argument.  This and the following
new separation module are implemented but await the requested deferred
targeted Lean `4.34.0-rc2` checks and standard-axiom audits.

### Implemented next: strict uniform sine-chord separation

`InitializationUniformSineChordSeparation.lean` supplies a concrete strict
component of the limiting-kernel argument.  For distinct source points in the
training interval, it uses the supported interior frequency/zero-phase point
and continuity to show that the common two-coordinate squared sine-chord
mean is strictly positive; it also characterizes vanishing of that mean as
exactly the diagonal condition.  This reuses the already formalized sine
separation and product-measure support facts, instead of introducing a new
measure calculation.

This is not a shortcut to strict positive definiteness of the Gaussian kernel:
the latter still needs the tensor/density argument that rules out a nonzero
two-target residual.  The high-sector covariance/PL and stopped-dynamics
globalization remain independent final analytic milestones.  The Lean source
count is now 122,761; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: strict two-point limiting-kernel certificate

`InitializationUniformSineChordLimitKernelStrict.lean` turns the strict
sine-chord mean into the exact positive two-by-two principal minor of the
explicit limiting Gaussian-chord kernel at any two distinct training points.
The proof is purely scalar after separation: both diagonal entries are
`1 / 2`, while the off-diagonal exponential is strictly less than one.  This
is a useful finite-source certificate and uses no new kernel theorem.

It deliberately stops short of the needed target-test determinant.  Positive
minors for source point masses do not by themselves make the induced integral
operator injective on the two-dimensional target space; the remaining
tensor/density argument is still required.  All modules in this batch remain
awaiting the requested deferred targeted checks and standard-axiom audits.
The Lean source count is now 122,837; the end-to-end estimate remains
164,974--193,974 lines.

### Implemented next: exact separating `L²` sine-feature coordinate

`InitializationUniformSineFeatureCoordinate.lean` replaces the prior
point-evaluation heuristic by a literal `L²` coordinate.  It pairs the sine
feature with the indicator of a compact positive-frequency, small-phase box
of the exact product initialization law.  The box has a positive-measure open
subbox, and on the full source interval every sine feature in the box is
strictly increasing.  The resulting integral coordinate is therefore a
strictly monotone continuous-source separator.

This is the correct coordinate-level input for the tensor argument: powers
of this coordinate correspond to genuine finite tensor directions, rather
than inadmissible evaluation vectors in `L²`.  It still does not establish
the kernel's strict target-test determinant; the next step is to connect the
Gaussian expansion's vanishing moments to the algebra generated by this
coordinate.  The current implementation batch remains intentionally
unverified under the requested implementation-first workflow.  The Lean
source count is now 123,042; the end-to-end estimate remains 164,974--193,974
lines.

The coordinate module now also proves a global one-Lipschitz bound, packages
the coordinate as a continuous function on the compact interval, and applies
the existing Mathlib Stone--Weierstrass theorem to its generated subalgebra.
Thus the remaining task has a sharp exact form: derive annihilation of every
polynomial in this admissible coordinate from a zero limiting-kernel quadratic
form.  The Lean source count is now 123,148; the end-to-end estimate remains
164,974--193,974 lines.

### Implemented next: exact radial-inner kernel factorization

`InitializationUniformSineFeatureHilbertIdentity.lean` introduces the exact
uniform sine-feature norm square and inner product.  It proves the
polarization identity for the chord mean and rewrites the limiting kernel as
the product of two strictly positive radial weights and
`exp (inner / 9) / 2`.  This is the precise form required by the manuscript's
nonnegative tensor-series argument, with no remaining informal expansion of
the squared chord.

The remaining issue is not this algebraic factorization but its analytic
consequence: a zero target-test quadratic form must force every finite tensor
moment to vanish, after which the new compact-box coordinate algebra supplies
density.  This module, like the rest of the implementation batch, awaits the
requested deferred targeted Lean `4.34.0-rc2` checking and axiom audit.  The
Lean source count is now 123,285; the end-to-end estimate remains
164,974--193,974 lines.

### Implemented next: tensor-moment algebra propagation

`InitializationUniformSineFeatureMomentAlgebra.lean` proves the exact finite
algebraic step following a tensor-series argument: a real linear functional
that vanishes on every power of the compact-box coordinate vanishes on every
polynomial in that coordinate, equivalently on its generated subalgebra.
This reuses Mathlib's polynomial evaluation and singleton-adjoin theorem
rather than reproving finite polynomial algebra.

The remaining analytic argument is now split cleanly into two noninterchangeable
steps: derive power-moment vanishing from a zero Gaussian-kernel quadratic
form, then use continuity plus the preceding Stone--Weierstrass density to
extend that vanishing to the needed target test.  The Lean source count is now
123,335; the end-to-end estimate remains 164,974--193,974 lines.  Targeted
Lean checks and axiom audits for this entire implementation-first batch remain
deferred as requested.

### Implemented next: moment-to-density functional bridge

`InitializationUniformSineFeatureMomentDensity.lean` completes the
topological half of the strict-kernel route.  A continuous linear functional
on the compact source function space that annihilates every power of the
compact-box coordinate now annihilates every continuous function: finite
polynomial propagation is combined with the existing Stone--Weierstrass
approximation and the continuous-linear-map operator-norm estimate.

Consequently the limiting-kernel strictness task has one irreducible analytic
premise left in this branch: a zero Gaussian-kernel quadratic form must imply
vanishing of the finite tensor powers that produce those coordinate moments.
No determinant, covariance, or training conclusion is claimed until that
premise is proved.  The Lean source count is now 123,405; the end-to-end
estimate remains 164,974--193,974 lines.  Targeted verification remains
deferred under the requested implementation-first workflow.

### Implemented next: literal compact-source functional

`InitializationUniformSineFeatureCompactFunctional.lean` now instantiates
the abstract moment-to-density bridge with an actual continuous source
functional.  It transports `normalizedIntervalMeasure` to the compact
interval subtype and constructs the bounded linear map
`f ↦ ∫ h(x) f(x)`, for every continuous signed density `h`.  A companion
theorem applies the preceding Stone--Weierstrass/moment result directly to
this literal integral functional.

This removes the former abstraction gap between the density theorem and the
source integral in the limiting Gaussian-chord form.  It does **not** derive
the required power-moment hypotheses from a zero Gaussian-kernel quadratic
form; that series/tensor implication, and then the strict limiting
two-target determinant, remain open.  The high-sector covariance and
stopped-dynamics milestones are unchanged.  This implementation batch is
still intentionally unverified under the user's implementation-first
instruction.  The Lean source count is now 123,492; the end-to-end estimate
remains 164,974--193,974 lines.

### Implemented next: strictness endpoint under relative full support

`InitializationUniformSineFeatureCompactSupport.lean` proves that the
transported normalized source law is positive on every nonempty relative open
subset of `[-1, 1]`: interior points are dense in the subtype, and each such
open intersects an ambient open set in a positive-volume interior interval.
`InitializationUniformSineFeatureStrictnessInterface.lean` then closes the
terminal functional implication.  Annihilation of every power of the
separating compact-box coordinate forces a continuous signed density to be
identically zero by applying the Stone--Weierstrass functional theorem to the
density and then using strict positivity of its squared integral.

Thus the strictness route now has one explicit analytic premise rather than
two: interchange the Gaussian exponential series with the two source
integrals and prove that a zero limiting-kernel quadratic form supplies all
coordinate-power moments.  No strict limiting two-target determinant is yet
asserted.  The batch remains intentionally unverified under the
implementation-first instruction.  The Lean source count is now 123,620; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: radial-weight continuity and literal target density

`InitializationUniformSineFeatureWeightContinuity.lean` proves continuity of
the limiting sine-feature norm square by dominated continuity, hence
continuity of the positive radial Gaussian factor.  It packages the actual
radial-weighted linear combination of the two target representatives as a
continuous function on the compact training interval.  The strictness
functional can therefore be applied directly once the Gaussian-series
argument supplies its coordinate-power moments.

The missing analytic premise remains the series/tensor calculation itself:
the present module neither interchanges the exponential expansion with the
two source integrals nor proves a moment identity or determinant lower bound.
This implementation batch remains intentionally unverified.  The Lean source
count is now 123,694; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: uniformly controlled Gaussian exponential series

`InitializationUniformSineFeatureSeriesControl.lean` proves the sine-feature
inner-product bound `|<phi(x), phi(y)>| <= 1` from the probability law and
packages the radial-free exponential into its factorial series.  The terms
are uniformly dominated by `(1 / 9)^m / m!`, so Mathlib's summable
exponential majorant gives uniform convergence over all source-point pairs.

This removes the analytic convergence side-condition from the strictness
route.  The immediately following integration module applies this bound to
the source square.  This implementation batch remains intentionally
unverified.  The Lean source count is now 123,804; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: term-by-term limiting-matrix source integration

`InitializationUniformSineFeatureSeriesInterchange.lean` proves the radial
weight is at most one, bounds the literal weighted target integrand by the
squared target envelope, and invokes dominated convergence for series on the
normalized source square.  It therefore gives an exact term-by-term
factorial-series expansion for every entry of the diagonal limiting two-target
population-reference matrix.

The remaining analytic issue is now narrower: identify each integrated term
as a nonnegative squared tensor moment and show that simultaneous vanishing
of those moments contradicts the compact continuous-density strictness
endpoint.  No strict determinant or final training theorem is asserted.  The
implementation batch remains intentionally unverified.  The Lean source count
is now 123,978; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: finite tensorization of inner-product powers

`InitializationUniformSineFeatureTensorProduct.lean` uses Mathlib's
finite-product integral identity to rewrite the `m`-th power of the
uniform sine-feature inner product as the product-measure integral of two
explicit `m`-fold sine tensors.  This is the algebraic starting point for
the squared-moment representation of every factorial-series coefficient.

The remaining analytic task is the bounded Fubini interchange with the
radial-weighted target density, yielding the square of its tensor moment.
No such factorization, strict determinant, or final training theorem is
asserted yet.  This implementation batch remains intentionally unverified.
The Lean source count is now 124,032; the end-to-end estimate remains
164,974--193,974 lines.

### Implemented next: bounded tensor-moment Fubini factorization

`InitializationUniformSineFeatureTensorMoment.lean` establishes the bounded
measurable Fubini argument for an arbitrary source density.  Together with
the finite tensorization identity, it rewrites every integrated exponential
coefficient as `((1 / 9)^m / m!)` times the integral of a squared tensor
moment.  Thus the nonnegative-coefficient mechanism no longer remains an
analytic assumption.

The remaining strictness work is to propagate a zero limiting quadratic form
through these nonnegative coefficients to the compact-box coordinate moments,
then use the already implemented Stone--Weierstrass endpoint and prove the
radial-weighted two-target density is nonzero for every nonzero coefficient
vector.  No strict determinant or final training theorem is asserted.  This
implementation batch remains intentionally unverified.  The Lean source count
is now 124,222; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: zero-form tensor and compact-coordinate propagation

`InitializationUniformSineFeatureTensorMoment.lean` now proves, for a bounded
measurable density, that a zero exponential-inner-product quadratic form makes
every nonnegative factorial coefficient zero.  The positive factorial weight
then makes each finite tensor-moment square integral zero; a bounded
integrability argument upgrades this to almost-everywhere vanishing of the
tensor moment itself.

`InitializationUniformSineFeatureTensorCoordinate.lean` supplies the exact
finite-product representation of a power of the separating compact sine
coordinate, including its zero-one frequency/phase-box indicator.  Its bounded
Fubini theorem carries the almost-everywhere tensor-moment conclusion back to
every compact-coordinate power moment.  The radial-weighted target density is
also now defined globally in
`InitializationUniformSineFeatureWeightContinuity.lean`, with continuity and
a finite explicit pointwise envelope, rather than only as a compact wrapper.

Thus the remaining strict-determinant work is limited to two concrete bridges:
identify the quadratic form of the actual diagonal limiting two-target matrix
with this radial-free exponential form, and show its continuous weighted
two-target density is nonzero for a nonzero coefficient vector of a target
with positive centered energy.  Only then may the existing compact
Stone--Weierstrass endpoint be used to infer strict positivity.  No strict
determinant, finite-width calibration, high-sector covariance, stopped
dynamics, or final training theorem is claimed here.  This implementation
batch remains intentionally unverified under the requested implementation-first
workflow.  The Lean source count is now 124,614; the end-to-end estimate
remains 164,974--193,974 lines.

### Implemented next: strict diagonal limiting two-target reference

`InitializationUniformSineFeatureCompactMomentTransport.lean` identifies the
global source moments obtained from the tensor argument with the compact
functional moments used by the existing Stone--Weierstrass endpoint.
`InitializationUniformSineFeatureTargetDensityNonzero.lean` proves that the
compact radial-weighted target density cannot vanish for a nonzero coefficient
vector when the centered target energy is positive.

Finally,
`InitializationUniformSineFeatureDiagonalTargetQuadratic.lean` performs the
finite double-sum/Fubini bookkeeping for the actual diagonal limiting
two-target reference.  Its quadratic form is exactly one half of the global
exponential-inner-product form.  Combining the existing semidefinite limit,
the new zero-form tensor propagation, and density nonvanishing supplies a
source-level proof of strict positive definiteness and positive determinant
under positive centered target energy.

This is a substantial closure of the former strict-reference gap, but these
new modules are intentionally **not yet Lean-verified** under the requested
implementation-first workflow; this text does not certify a checked theorem.
`InitializationCauchyDiagonalReferenceLimit.lean` now also turns positive
centered target energy directly into eventual positive diagonal Cauchy/PL
tolerances, so no separate strict-determinant premise remains at that
calibration interface.  The subsequent finite-width probability closure, and
the high-sector covariance and stopped-dynamics/globalization gaps, remain
independent analytic milestones.  The Lean source count is now 125,075; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: high residual-shell ledger completion

`InitializationTargetProjectionDirectTaylorHighShellProbability.lean` now
instantiates its projected-high residual-shell ledger with the existing
trigonometric five-row-Gram lower-shell theorem.  Thus the full-entry event,
the trigonometric covariance small-ball estimate, and the amplitude-energy
tail give the stated residual-shell probability without an unfinished tactic
placeholder.

This closes a local probability-ledger implementation gap only.  It does not
provide the separate lower-tail estimate for the high direct-Taylor target
Gram, nor the stopped moving-residual/Taylor closure required by the final
training theorem.  This source edit is intentionally unverified under the
implementation-first workflow.  The Lean source count is now 125,077; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: diagonal raw-determinant and residual-shell joint ledger

`InitializationCauchyDiagonalRawJointTrigonometricProbability.lean` joins the
now-complete trigonometric five-row-Gram residual-shell probability with the
diagonal logarithmic-degree Cauchy determinant probability.  The resulting
bound is a literal intersection lower bound on the initialized probability
space and uses no independence assumption.  It also removes the auxiliary
Taylor-degree certificate from this combined diagonal statement.

The result is an initialization-only component.  A raw first-kick PL
implication must additionally retain the Cauchy source-error good event (the
determinant event alone does not encode that error bound).  The joint ledger
therefore does not prove a high-sector determinant tail or the stopped
moving-residual globalization needed for the final theorem.  This source
addition is intentionally unverified under the implementation-first workflow.
The Lean source count is now 125,176; the end-to-end estimate remains
164,974--193,974 lines.

### Implemented next: Cauchy first-kick PL with a concrete residual shell

`InitializationCauchyRawPLHighShell.lean` replaces the abstract initial
relative-residual premise in the Cauchy/reference raw-PL implication by the
full-entry projected-high residual shell.  Its event retains the row-energy
Cauchy source-error certificate and the bounded actual-reference event, so the
raw direct-Taylor degree used in the determinant and covariance argument is
still available when deriving the initial PL inequality.

This is only the initial first-kick bridge.  A probability lower bound for the
three-way source-error/reference/residual-shell event, and then a stopped
moving-residual/Taylor argument, remain necessary before it can contribute to
the final hitting theorem.  This source addition is intentionally unverified
under the implementation-first workflow.  The Lean source count is now
125,249; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: three-way Cauchy source, reference, and residual ledger

`InitializationCauchyRowEnergyFeatureFailure.lean` gives an upper bound on
the complement of the actual feature-level Cauchy good event.  It expands the
event into the finite disk, hidden-bias, output-row, and outer-row tail
charges, using the almost-sure compact fixed block only as a zero-charge
complement.  This direction permits intersections with other good events
without an unproved measurability conversion.

`InitializationCauchySourceResidualJointProbability.lean` then joins that
source-error complement bound, an actual-reference tail, and the
trigonometric five-row-Gram residual shell by a literal union bound.  Finally,
`InitializationCauchyDiagonalSourceResidualJointProbability.lean` inserts the
calibrated diagonal relative-band reference charge.  Its conclusion is exactly
the three-way event consumed by `InitializationCauchyRawPLHighShell.lean`.

Thus the finite initialization-side probability ledger for the raw first-kick
PL route no longer needs a separate source-event/intersection premise.  The
remaining work is parameter compatibility with the eventual strict diagonal
reference, then the genuinely independent stopped moving-residual/Taylor
globalization.  These source additions are intentionally unverified under the
implementation-first workflow.  The Lean source count is now 125,653; the
end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: strict-reference and diagonal-tail compatibility

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailCalibration.lean`
now accepts a prescribed minimum width.  Its eventual tail estimates are
unchanged, but the selected diagonal width can be forced beyond an external
threshold; the existing population-reference-tail consumer was updated to
request the former baseline width.

`InitializationCauchyDiagonalReferenceTailCompatibility.lean` uses this
strengthening with the strict diagonal reference limit.  Positive centered
target energy now selects one common diagonal width carrying the calibrated
relative-band data and strictly positive raw determinant and raw-PL scalar
margins.  This closes the finite parameter-selection mismatch in the raw
first-kick route.

The remaining issue is no longer a diagonal reference/tail compatibility
problem: it is the stopped moving-residual and Taylor/descent globalization
required to turn the initial PL event into the final hitting theorem.  These
source additions are intentionally unverified under the implementation-first
workflow.  The Lean source count is now 125,715; the end-to-end estimate
remains 164,974--193,974 lines.

### Implemented next: synchronized diagonal initial raw-PL probability

`InitializationCauchyDiagonalReferenceTailCompatibility.lean` now exposes a
minimum-width version of the diagonal reference/tail selector.  Consequently,
an independently proved eventual width condition may be imposed at the same
time as the strict reference margin and relative-band tail selection; no
fixed-width shell condition is silently treated as uniform in the width.

`InitializationCauchyRawPLHighShellProbability.lean` packages the literal
initialized population-gradient PL inequality as a set and
transports every lower bound for the three-way Cauchy source/reference/high
shell event into that PL set.  It is only a set inclusion plus monotonicity of
measure and reuses the existing Cauchy source certificate rather than
reproving it.

Finally, `InitializationCauchyDiagonalRawPLProbability.lean` combines the
eventual-width selector, the diagonal Cauchy/reference/residual-shell ledger,
and the logarithmic Cauchy degree.  Its width-dependent parameter interface
returns an explicit lower probability for the initialized raw-PL event under
positive centered target energy.  The only newly exposed scalar input is the
eventual high-shell-to-relative-residual budget.  The finite first-kick
probability construction is therefore now a single theorem interface rather
than an uncomposed collection of event lemmas.  It still selects one
admissible diagonal width beyond a prescribed minimum; upgrading that
selection to the manuscript's statement for every sufficiently large width
remains a separate quantifier-strengthening task.

At that point the remaining route was a transported relative-residual estimate
on the stopped trajectory; the next implementation below connects it to the
existing full-entry transport.  The additions are intentionally unverified
while the user has requested implementation before verification.  The Lean
source count was 126,090; the end-to-end estimate remains 164,974--193,974
lines.

### Implemented next: Cauchy raw certificate into stopped-ball hitting

`InitializationCauchyRawTaylorHighShellHitting.lean` makes the already
available residual-local stopped-ball route usable from the Cauchy event.  On
the three-way source/reference/high-shell event it obtains the arbitrary-degree
source Taylor error from the Cauchy certificate, transfers the population
reference determinant to that same raw Gram, and reads full entry plus the
initial residual floor from the high shell.  The existing deterministic
full-entry transport then carries the target-projection residual ratio across
the stopped ball, and the existing canonical raw-Taylor result yields its
finite-horizon `HitsBy` conclusion.

Thus an all-ambient-residual covariance ridge is not required by this route:
the raw Gram is used only at the current residual after the existing
target-projection transport.  What remains is to synchronize and prove the
displayed scalar first-kick, transport, entry, stability, and horizon budgets
at the manuscript's logarithmic scales, and to turn the eventwise hitting
bridge into a probability statement with those uniform budgets.  This new
source remains intentionally unverified under the implementation-first
instruction.  The Lean source count is now 126,233; the end-to-end estimate
remains 164,974--193,974 lines.

### Implemented next: all-large-width diagonal handoff

`InitializationCauchyDiagonalReferenceTailCompatibility.lean` now has an
eventual, rather than merely selected-width, handoff.  Given an explicitly
stated eventual relative-band tail at fixed positive tolerances, it returns
fixed Cauchy/reference tolerances and, for every sufficiently large diagonal
width, compatible mesh data, a small reference failure, and positive raw
determinant and raw-PL margins.  An external minimum-width requirement is
included in the same eventual statement.

This is deliberately a quantifier-correct interface, not a claim that the
missing eventual relative-band tail has been proved: the prior selector only
showed that arbitrarily large good widths can be selected.  Establishing the
displayed eventual tail, then combining it with the width-dependent
high-shell and scalar stopped-path budgets, is the remaining all-width
analytic task.  The addition is intentionally unverified.  The Lean source
count is now 126,281; the end-to-end estimate remains 164,974--193,974 lines.

### Implemented next: eventual diagonal mesh/reference tail

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailEventually.lean`
now proves the missing eventual relative-band mesh calibration directly.  It
fixes the profile scale, rank tolerance, mesh resolution, and hidden-energy
failure budget, and uses the existing joint-failure, energy-charge, and
profile-decay limits to obtain the complete relative-band data at every
sufficiently large diagonal width.  The former selected-width theorem was
refactored to be a short corollary of this eventual statement, so the detailed
calibration arithmetic has a single source of truth.

Consequently the specialized all-width Cauchy/reference handoff no longer
retains an analytic tail hypothesis: for fixed positive `q` and positive
centered target energy it supplies the relative-band tail and strict raw-PL
margins eventually on the diagonal.  The remaining all-width work is now the
independent high-shell probability and the scalar stopped-path/horizon budget
selection, not the reference mesh tail.  These source edits are intentionally
unverified.  The Lean source count is now 126,358; the end-to-end estimate
remains 164,974--193,974 lines.

The remaining initialization probability tail is specifically the decay of
the complement charge of
`sourceTrigonometricFiveOutputAnalysisRowGramDetEvent`, together with a
width-dependent choice of the residual floor, amplitude cap, and full-entry
envelopes that makes the displayed five-row small-ball and Gaussian charges
sub-polynomial.  The mesh/reference tail must not be listed as an open part of
that ledger any longer.

### Implemented next: normalized five-test reference limit

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimit.lean`
now carries the literal width-normalized five-test Gaussian-chord reference
matrix through the diagonal-width limit.  It proves entrywise convergence by
dominated convergence with the fixed bound `2`, upgrades it to matrix and
determinant convergence, and gives the exact eventual finite-width determinant
floor supplied by any strict lower bound on the limit determinant.

This narrows the five-row analytic tail to one identifiable strictness task:
prove positivity of the explicit limiting five-test determinant.  Once that is
done, the existing relative-band bridge receives a uniform normalized margin;
the separate rate bookkeeping still has to choose the mesh, covariance
deviation, residual floor, amplitude cap, and full-entry parameters at the
manuscript's logarithmic scales.  This addition is intentionally unverified
under the implementation-first instruction.

### Implemented next: generic strictness density for the five tests

`InitializationUniformSineFeatureTrigonometricFiveDensity.lean` supplies the
radial density associated with an arbitrary coefficient vector in the fixed
five-test Fourier family.  Its continuity and finite envelope feed the
existing unconditional tensor-moment/compact-functional strictness route.
The resulting compact density vanishes when its exponential-kernel quadratic
form vanishes, while orthonormality of the existing five tests proves that no
nonzero coefficient vector can have zero compact density.

The remaining short assembly is now finite-dimensional: identify the
five-test limit quadratic form with this density's exponential-kernel form,
then obtain positive definiteness and the normalized determinant floor.  As
with the prior additions, this new source has not been compiler-verified yet.

### Implemented next: five-test limit PSD closure

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitPSD.lean`
rescales the existing population-reference covariance to show that each
nonzero diagonal normalized five-test reference is positive semidefinite.
Closedness of the finite-dimensional PSD cone transfers that fact to the
explicit limit matrix.  Consequently positive definiteness is now equivalent
to its determinant being nonzero, and nonnegativity of that determinant is
available without any new analytic estimate.

The only missing part of this reference-margin subproblem is therefore the
quadratic-form identity against the newly introduced five-test density, which
will turn density nonvanishing into strict positive definiteness.  No Lean
compiler run has been performed for this implementation-first batch.

### Implemented next: strict five-test limiting determinant

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitStrict.lean`
proves the remaining quadratic-form identity using a finite double-sum
normalization and the radial factorization of the diagonal limit kernel.  The
five-test density strictness result now yields positive definiteness of the
limit matrix, a strictly positive limiting determinant, and therefore a
single positive normalized determinant floor at every sufficiently large
diagonal width.

This closes the structural five-row Gram-tail gap: the existing
relative-band tail bridge can now receive a width-uniform normalized margin.
What remains is quantitative calibration of that bridge at the manuscript's
logarithmic failure scale, plus its combination with the high-shell and
stopped-path scalar budgets.  The new source remains intentionally unverified
until verification is reauthorized.

### Implemented next: five-row entrywise Hoeffding decay

`InitializationTrigonometricFiveDiagonalHoeffdingDecay.lean` proves that the
five-test entrywise Hoeffding term tends to zero when its tolerance is the
linear-in-width value induced by a fixed positive normalized determinant
floor.  The proof computes the `[-1,1]` variance sum exactly and reduces the
term to an exponential with a positive linear diagonal exponent.

Together with the strict limiting determinant, this eliminates the formerly
opaque five-row covariance concentration term.  The next composition must
combine this decay with the existing diagonal mesh/rank/energy ledger and
then make the resulting fixed-budget statement quantitative at the required
logarithmic schedule.  These sources remain unverified by request.

### Implemented next: eventual five-row source-Gram tail

`InitializationTrigonometricFiveDiagonalTailEventually.lean` composes the
strict normalized five-test determinant floor with the explicit-margin
relative-band estimate.  It uses the diagonal mesh calibration at a radius
scaled by that floor, the new linear-tolerance Hoeffding decay, and the
calibrated rank/hidden-energy ledger to prove a fixed positive source row-Gram
determinant threshold whose complement has probability below any prescribed
positive budget at every sufficiently large diagonal width.

The opaque complement of
`sourceTrigonometricFiveOutputAnalysisRowGramDetEvent` is therefore no
longer an analytic gap.  Remaining probability work is now the synchronized
logarithmic budget selection for the high shell, amplitude/full-entry
envelopes, residual floor, and stopped-path horizon; this source is still
unverified under the implementation-first instruction.

### Implemented next: high-shell use of the explicit five-row tail

`InitializationTargetProjectionDirectTaylorHighShellFiveTailProbability.lean`
inserts any real complement bound for the five-row source determinant event
directly into the full-entry and projected-high-shell probability ledger.  In
particular, the new eventual diagonal five-row tail can now replace the old
opaque mapped-event charge without reopening the small-ball or amplitude
arguments.

The remaining initialization task is entirely scalar: choose the full-entry
envelopes, residual floor, amplitude cap, source degree, and stopped-path
horizon at compatible logarithmic rates, then invoke this completed event
composition.  No Lean verification has been run for these new files.

### Implemented next: nonvacuous Cauchy stopped-ball event bridge

`InitializationCauchyRawTaylorHighShellHitting.lean` now routes the literal
Cauchy source/reference/high-shell event through
`initializationFullEntryCanonicalRawTaylorDistinctInitialHighShellHitting`.
It fixes the direct-Taylor degree to the existing explicit logarithmic degree
at the same positive tolerance, transfers the Cauchy actual-reference
determinant lower bound at that degree, and keeps the source-shell error
`initialRelativeError` distinct from the stopped-ball error `relativeError`.
This replaces the previous same-error transport interface, which is vacuous
at positive movement radius on the lower shell.

The remaining scalar calibration is genuine.  The existing economical choice
`initialRelativeError = relativeError / 2` needs both a `3 / 2` residual
ceiling slack and a one-twelfth movement budget.  The present coordinatewise
ceiling `B + n * A + coefficientSum` appears incompatible with the five-row
small-ball ledger at the needed scales, so a sharper `L²` residual ceiling or
a different transport normalization is still required.  Separately, the new
five-row theorem gives eventual control at every *fixed* error budget; it
does not yet provide the manuscript's `(log n)^(-D)` rate.  These edits are
intentionally unverified under the implementation-first instruction.

### Implemented next: sharp-ceiling stopped-ball interface

`InitializationFullEntryCanonicalRawTaylorInitialRelativeHitting.lean` now
uses the pre-existing general stopped-ball transport lemma with an explicit
initial `L²` residual ceiling.  Its legacy high-shell callers feed the old
full-entry ceiling into that interface unchanged, while
`InitializationCauchyRawTaylorHighShellHitting.lean` accepts an independent
ceiling and routes its Cauchy actual-reference determinant event directly to
the generalized theorem.  This is the economical endpoint needed by the
eventual probabilistic proof: it avoids duplicating the raw-Taylor/hitting
argument and isolates exactly one new eventwise input,
`‖residualL2 initial‖ ≤ residualCeiling`.

No probabilistic sharp-ceiling bound is claimed yet.  Establishing it with a
sub-polynomial failure charge, and making it compatible with the lower-shell,
high-shell, movement, and logarithmic rate budgets, remains the next
mathematical task.  These source edits have not been compiler-verified.

### Implemented next: variable initial-error transport calibration

`DistinctInitialRelativeTransportCalibrationCandidate.lean` now includes the
general scalar transport lemma for a width-dependent initial relative error.
It requires a half-budget bound
`2 * initialRelativeError * residualCeiling ≤ relativeError * residualFloor`
and a separate one-sixth movement bound.  This strictly contains the useful
budget logic without requiring `initialRelativeError = relativeError / 2`, so
an unbounded but slowly growing `L²` ceiling can be offset by a smaller source
shell defect.  `InitializationCauchyRawTaylorHighShellHitting.lean` now
consumes those two displayed budgets directly, rather than retaining their
combined transport inequality as an opaque premise.  This is deterministic
bookkeeping only; no new probability or rate assertion is being made, and it
remains unverified.

### Implemented next: inverse-logarithmic five-row analytic tail

The former fixed-budget diagonal tail has now been strengthened at its actual
rate bottleneck.  `InitializationFullEntryTailRate.lean` supplies one reusable
comparison: a fixed polynomial times a positive exponential is eventually
smaller than `logarithmicTailTolerance t D`.  The universal relative-band
rank charge is bounded by an explicit positive exponential rate, so the
quadratically sized source mesh is absorbed at the same scale.  The profile,
centered covariance, and all-row energy charges are then assigned four equal
budget shares in
`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRelativeBandTailDecay.lean`.

`InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailRate.lean`
feeds twice this common ledger into the literal Cauchy-facing mesh calibration.
Finally, the pointwise five-row bridge separates its complement into the
entrywise Hoeffding term plus that calibrated failure.  Consequently
`exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicTailTolerance`
gives one positive normalized determinant threshold with complement smaller
than `(log t)^(-D)` at every sufficiently large diagonal width, for every
fixed nonnegative `D`.

This is a source-level implementation only: no Lean compiler or axiom audit
has been run, as requested.  The analytic five-row tail should therefore be
treated as an unverified candidate until the edited-file verification pass.
The remaining unconditional work is the separate scalar calibration for the
high shell, full-entry and initial `L²` envelopes, stopped-ball movement, and
power-of-log horizon.  The Lean source count is now 129,622; the end-to-end
estimate remains 164,974--193,974 lines.

### Implemented next: sharp affine residual ceiling with event persistence

`InitializationResidualL2AmplitudeEnergyCeiling.lean` now proves the needed
upper ceiling using only existing results.  It bounds the deterministic
amplitude-free offset by `B + target.coefficientSum`, uses the existing
contractivity of the standardized source-amplitude output map, and combines
it with the already-available Euclidean energy shell.  On full entry and that
shell the resulting literal bound is

```text
‖residualL2 initial‖ ≤ B + target.coefficientSum + sqrt(n) * amplitudeCap.
```

This removes the old coordinatewise `n * A` term from the initial-
residual transport budget.  The proof is deliberately split into reusable
target-`L²`, offset, affine-contraction, and projected-high-shell corollaries;
the stopped-ball argument itself is not duplicated.

The probability route now retains, rather than discards, the energy-shell
membership used to construct the projected-high residual event.
`InitializationTargetProjectionDirectTaylorHighShellProbability.lean` gives
the same lower bound for `highShell ∩ energyShell`, and
`InitializationCauchySourceResidualJointProbability.lean` carries that event
through the Cauchy row-energy/reference union ledger with no additional
failure charge.  This leaves the scalar task sharply defined: select
`amplitudeCap`, `initialRelativeError`, residual floor, and movement radius
so the explicit half-budget and one-sixth movement inequalities hold, then
apply the existing Cauchy stopped-ball hitting bridge on the retained event.

All of these latest edits are source-only and deliberately unverified under
the current implementation-first instruction.  In particular, they are not
yet evidence for the unconditional theorem until the changed-file Lean pass
and the remaining scalar-rate selection have been completed.

### Implemented next: positive output-amplitude quadratic Chernoff primitive

The next analytic issue is not resolved by the Euclidean amplitude shell
alone: its contraction bound produces a `sqrt(n)` output ceiling.  The
economical route to a slowly growing initial-output ceiling is to diagonalize
the finite-rank conditional output covariance and apply a positive Gaussian
quadratic tail to the resulting eigen-coordinates.

`InitializationStandardizedOutputAmplitudeQuadraticLaplace.lean` now adds
the exact positive quadratic Laplace product for arbitrary nonnegative
standardized-output weights, together with integrability below the explicit
coordinate variance threshold.  Its companion
`InitializationStandardizedOutputAmplitudeQuadraticUpperChernoff.lean`
turns that product into the corresponding upper Chernoff bound.  These are
finite-dimensional standard Gaussian results, implemented once for later
reuse instead of reproving coordinate tails inside the MMNN argument.

`InitializationSourceOutputFiniteRankTrace.lean` supplies the matching
finite-rank source-output representation: the standardized source output is
Gaussian in its actual finite-dimensional range, with its explicit covariance
identity, and the sum of squared images of the Euclidean coordinate basis is
at most one.  This is precisely the trace bound required by a Hilbert-space
quadratic upper-tail reduction.

What remains is the substantive finite-rank spectral bridge: represent the
conditional source-output `L²` norm in its covariance range, prove the trace
and operator-norm bounds from the outer features, and integrate the resulting
conditional tail over the non-amplitude environment.  Only that bridge turns
the new scalar result into the desired polylogarithmic residual ceiling.
No compiler check has been run for these additions.

### Implemented next: dimension-free source-output second moment

The trace route admits a less costly fallback than a full spectral Chernoff
argument.  `InitializationSourceOutputSecondMoment.lean` records the
coordinate means and product moments of the standardized amplitude block,
expands the normalized source synthesis in the Euclidean orthonormal basis,
and derives the candidate exact identity

```text
E ‖L₀ ξ‖² = (1 / 3) * Σ_k ‖L₀ e_k‖² ≤ 1 / 3.
```

Unlike the old Euclidean energy shell, this is independent of width.  Once
the elementary nonnegative Markov transport is connected to the existing
conditional-kernel ledger, it gives a direct `polylog(n)` source-output cap
at failure `(log n)^(-D)`.  That connection is now recorded below; the cap
is weaker than the manuscript's
`sqrt(log log n)` Gaussian-concentration scale, but it is sufficient for the
current exponent-ledger architecture provided the remaining scalar
calibration spends the corresponding fixed logarithmic power.  The existing
positive-quadratic Chernoff module remains available to recover the sharper
scale later, rather than being a prerequisite for the first unconditional
closure.

This new identity and its trace normalization are source-only, unverified
Lean candidates.  Their later conditional-law transport and stopped-ball use
remain source-only as well, so none yet counts as verified theorem coverage.

### Implemented next: conditional source-output Markov transport

`InitializationSourceOutputConditionalTail.lean` now gives the missing
probability transport for the fallback.  It defines the scalar frozen source
output norm, constructs its conditional kernel given the entire
non-amplitude environment, and uses the existing independent-input
conditional-law theorem to identify the literal initialization law.  Under
the explicitly displayed joint measurability premise, the uniform frozen
second-moment tail becomes

```text
P { source-output norm >= radius } <= 1 / (3 * radius^2).
```

The residual ceiling has a corresponding width-free interface:
full entry plus `source-output norm <= sourceOutputCap` gives
`||residual_0|| <= B + target.coefficientSum + sourceOutputCap`.
This is separate from the retained amplitude-energy shell.  The latter can
still be used for older high-approximation probability ledgers, but it is no
longer needed to establish the initial relative residual condition in the
new direct capped route below.

As with the preceding implementation, this remains source-only.  No Lean
file has been compiled after these edits, by the active implementation-first
instruction.

### Implemented next: exact compactified score-energy shell bridge

`InitializationFirstKickCompactifiedChordEnergyBridge.lean` adds the missing
deterministic handoff from a lower energy bound for the literal compactified
first-kick score to a lower compactified-chord energy of the post-kick hidden
curve.  Its chart is genuinely diagonal-aware: it uses the derivative branch
already proved for the exact compactified score, rather than an unnormalised
off-diagonal chord difference.  The resulting root and squared-energy forms
pay only the initialized compactified-chord norm.

The same bridge now includes the matching upper transfer.  A two-sided exact
compactified-score energy input therefore yields two-sided post-kick chord
norm control with the same initialized-chord term; no estimate is lost by
replacing the diagonal derivative with a mesh quotient.

This is the geometric target of the manuscript's uniform point/chord score
small-ball lemma.  It does not supply that uniform nonlinear score lower tail,
an upper shell, phase renewal, or any probability conclusion.  The new source
is intentionally unverified under the implementation-first instruction.

### Implemented next: full-entry compactified chord envelope

`InitializationFullEntryCompactifiedHiddenChordEnergy.lean` supplies the
initialized compactified-chord envelope needed by the preceding bridge.  It
proves a common `n H` row bound separately for the off-diagonal quotient and
the diagonal derivative, then sums the row energies on `fullEntryEvent`.  The
resulting full-entry theorem converts any exact compactified-score lower
energy to a literal post-kick compactified hidden-chord lower energy with the
displayed `sqrt(r * (n H)^2)` initialization cost.

This completes the deterministic lower-geometry handoff from the manuscript's
future uniform score lemma.  The actual score anti-concentration, matching
upper geometry and phase renewal, covariance parametrix, and stopped dynamics
are still separate analytic obligations.  The source remains unverified under
the implementation-first instruction.

### Implemented next: inverse-log source-output cap and shell ledger

`InitializationSourceOutputMarkovTailRate.lean` spends the explicit radius
`(log n)^(D + 1)`.  Its square dominates `(log n)^D` once `log n > 1`, so the
new Markov bound is at most `logarithmicTailTolerance n D`.  This is an
economical rate selection: it establishes the requested high-probability
envelope without waiting for a spectral Chernoff diagonalization.

`InitializationTargetProjectionDirectTaylorHighShellSourceOutputProbability.lean`
then intersects that source-cap good event with the existing projected-high
shell and its retained amplitude-energy event.  It charges exactly
`(1 / 3) / sourceOutputCap^2`, asserts no unjustified independence, and
exports the width-free residual ceiling on the joint event.  This remains a
useful compatibility ledger for prior modules.  It is an *upper* source-output
tail and must not be confused with the small off-target source event needed
for an initial relative-residual estimate.

These rate and intersection additions are also unverified source candidates;
the next permitted verification pass must compile only these changed Lean
files and repair any elaboration errors before they are treated as results.

The same source-cap complement is now carried through the existing Cauchy
row-energy/reference ledger in
`InitializationCauchySourceOutputCapJointProbability.lean`.  Its failure
budget is the previous shell, row, and reference charge plus only
`1 / (3 * sourceOutputCap^2)`.  This gives the actual Cauchy good event that
the older stopped-ball bridge can use, with the source-output residual ceiling
available on that event.

### Rejected as a main-theorem route: direct source-output cap

A direct deterministic comparison would require

```text
sourceOutputCap <= initialRelativeError * residualFloor.
```

It cannot carry the theorem.  The Markov bound needs a growing
polylogarithmic cap to make its failure inverse-logarithmic, whereas the
available lower-residual estimate is a small-ball statement and supplies no
compatible growing floor.  The experimental conditional wrappers for this
comparison were removed rather than retained as a spurious route to the main
theorem.

The reusable second-moment/Markov and Cauchy source-cap ledger above remains
valid only as an upper residual-ceiling interface.  It does not establish a
likely initial relative residual condition.  All of these additions remain
source-only under the active implementation-first instruction; none has been
compiled, audited, committed, or credited as an unconditional theorem.

The next mathematical task is the manuscript's conditional finite-rank
Gaussian split for the low-spectral component after the first update: construct
the adapted selector, prove the conditional independence of the remaining
Gaussian component, establish the effective-dimension/operator bounds, and
transport its quadratic tail through the entry shell.  This is distinct from
another source-cap calibration and is the missing mechanism capable of making
the relevant relative defect small with high probability.  The Lean source
total is now **129,674** lines.  When verification is authorized, only the
changed Lean files and roadmap will be checked.

### Implemented next: amplitude-sector conditional-law fiber bridge

`InitializationParametricConditionalLaw.lean` now transports independence
through the law of a measurable input.  Applied in
`InitializationFixedReferenceGaussianSplit.lean`, the fixed complementary
environment high/small-null split is therefore available under the law of the
standardized amplitude vector itself, rather than only after composing with
the original initialization-coordinate space.

`InitializationAdaptiveReferenceGaussianConditional.lean` packages the
result in the exact disintegration form needed later: provided the joint map
from complementary environment and amplitude to the hard threshold pair is
measurable, the small/null pair has a conditional distribution after exposing
both that environment and the complete high component.  Each kernel fiber is
the corresponding pushforward Gaussian law, and its high and small/null
coordinates are independent.  The implementation reuses the existing
conditional-distribution and fiber-independence theorems rather than adding a
new independence axiom.

This is intentionally not credited as a closure of the adaptive-field
proposition.  The required joint measurability of the environment-dependent
hard projectors is still an explicit premise; the reference curve, actual
post-first-kick feature operator, effective-dimension estimate, Gaussian
quadratic concentration, and entry-shell transport are all still absent.
It also does not repair the distinct quadratic hidden-score small-ball gap.
These additions remain source-only and unverified under the
implementation-first instruction.  The Lean source total is now **129,891**
lines; a later verification pass must remain restricted to these changed
files.

### Implemented next: actual Hilbert-compression coordinate matrix

`InitializationShiftedLegendreHilbertOrthonormalBasis.lean` now chooses the
standard Mathlib orthonormal basis of the fixed finite shifted-Legendre Hilbert
subspace and writes each basis vector as a fixed finite combination of the
existing componentwise generators.  This avoids a separate orthogonality proof
for the raw shifted-Legendre family.  Each coordinate of a normalized source
column is thereby an explicit finite combination of the already measurable
source-analysis coefficients.

More importantly, the new measurable finite matrix is identified entrywise
with the genuine Euclidean-domain Hilbert compression on standard coordinate
vectors, and its row action reconstructs that compression for every Euclidean
amplitude.  It is therefore the actual finite matrix needed by the future
spectral-cutoff construction, not the earlier unnormalized test Gram.

This does not yet prove measurability of a hard environment-dependent spectral
projector.  The remaining economical route is to use this matrix on a spectral
gap event and apply a continuous cutoff there; then the reference curve,
post-kick operator/effective-dimension bound, conditional Gaussian quadratic
tail, entry-shell transport, and the independent hidden quadratic-score gap
remain.  This new source is intentionally unverified under the active
implementation-first instruction.  The Lean source total is now **130,099**
lines; any later Lean pass must inspect only the edited modules and this
roadmap.

### Implemented next: actual compression Gram representation

The same orthonormal-coordinate module now forms the transpose-times-self
Gram of the true compression matrix.  Its entries are measurable in the
non-amplitude environment, it is positive semidefinite, and its Euclidean
basis bilinear entries agree exactly with the pre-existing Hilbert operator
`S₀†S₀`.  Parseval also identifies the compression norm with the Euclidean
norm of the matrix image.  Thus the former gap between the Hilbert-space
spectral subspaces and a measurable finite matrix is no longer an
identification gap.

The remaining issue is specifically the measurable construction of the
threshold spectral projector from this symmetric finite Gram (for example,
by a continuous cutoff on a spectral-gap event).  No random-projector
measurability, conditional reference curve, tail bound, or adaptive-field
claim is made here.  The additions remain source-only and unverified under
the implementation-first instruction.  The Lean source total is now
**130,191** lines; later Lean checking must remain limited to edited files.

### Implemented next: actual Gram continuous-cutoff projector

`InitializationActualCompressionSpectralCutoff.lean` now takes the genuine
measurable coordinate Gram `G` and defines its threshold shift `H = G - a I`.
Rather than select a random eigenbasis, it uses the continuous functional
calculus identity
`H⁺ = (H + |H|) / 2`.  Mathlib supplies continuity of the finite-matrix
absolute-value map in its operator-norm realization (with the same finite
matrix topology), so the cutoff matrix is a measurable function of the
non-amplitude environment.  Applying the already verified finite
rank-stratified Gram selector to that cutoff gives a measurable matrix whose
Euclidean linear map is exactly the orthogonal projector onto the cutoff
range, at every rank.  The strict-high specialization records that its range
is literally the cutoff range, ready for the Gaussian split.

The underlying coordinate theorem has also been strengthened from an
entrywise basis-pair identity to equality of Euclidean linear maps:
`sourceShiftedLegendreL2HilbertEuclideanGram e M` is literally the
`toEuclideanLin` image of `G`.  Thus the cutoff algebra is now attached to
the true `S₀† S₀` operator, not only to a coordinate surrogate.  The cutoff
is positive semidefinite, its shift-times-cutoff product is its cutoff square,
and its residual order difference is positive; these are the exact algebraic
inputs for strict-high and complementary quadratic bounds.

An exact equality with the pre-existing *non-strict* hard high space would
require a gap statement that rules out an eigenvalue at the cutoff.  That is
not economical and is unnecessary for the main theorem.  The module instead
defines the strict-high projector at `a = τ²`, whose range is the intended
`λ > τ²` component, and its measurable complement.  The equality eigenspace
is retained by the complement: the high lower estimate remains strict and the
complementary compression estimate has the valid weak bound `≤ τ`.  Thus no
random spectral-gap probability is required.

The source now proves both deterministic inequalities: the strict-high
projection has squared compression lower bound `τ²`, while its measurable
complement has squared compression upper bound `τ²`.  The latter is obtained
by identifying the complement with `x - P x` and applying the orthogonal
cutoff-range estimate.  Thus the strict split is complete without a
spectral-gap probability argument.

The old non-strict conditional split has now been replaced by the measurable
strict pair in the dedicated module recorded below.  The conditional reference
curve and every analytic tail remain open.  This batch is source-only and
unverified under the active implementation-first instruction.

### Implemented next: strict-cutoff split algebra

The continuous-cutoff module now exports the complete two-sector algebra that
the conditional Gaussian argument needs.  Its strict-high matrix and its
measurable complement sum to the identity on every amplitude vector and have
orthogonal images.  In addition to the quadratic estimates, the module
provides the norm lower bound on the strict component, the norm contraction
of the complementary projection, and its `≤ τ` source-compression bound.

This is an economical replacement for the previous high/small/null spectral
decomposition: it keeps the cutoff equality eigenspace in the complement,
uses only one measurable projector, and avoids a random spectral-gap event.
It does not itself produce a conditional distribution, a reference curve, or
any post-first-kick analytic estimate.  The additions remain source-only and
unverified under the implementation-first instruction.

### Implemented next: diagonal five-test tail glue

`InitializationDiagonalGaussianChordFiveTailGlue.lean` packages the existing
strict diagonal reference determinant and mesh calculations as one positive
normalized determinant floor with an unconditional eventual inverse-logarithmic
tail for its complement.  It also conjoins that tail with arbitrary eventual
scalar schedules and feeds it into the projected-high-shell probability
ledger.

The high-shell theorem deliberately retains the full-entry envelopes,
small-ball inequality, positive threshold choices, and amplitude cap as
explicit eventual hypotheses.  It closes only the row-determinant tail—not
the remaining calibration, adaptive conditional-field, or stopped-dynamics
work.  The additions are source-only and unverified.

### Implemented next: stopped-region logarithmic horizon selector

`InitializationStoppedDynamicsCalibrationLedger.lean` turns an
`InitializedMMNNStoppedRegionCertificate` into the selected fixed logarithmic
horizon conclusion once the displayed actual post-entry loss budget holds on
its good event.  It handles the already-captured time-zero branch separately
and otherwise uses the existing stopped-region capture and horizon-comparison
lemmas.

The selector does not assert a cavity estimate, adaptive hidden-substep
control, or an entry-loss envelope.  Constructing the stopped-region
certificate and deriving its actual-entry scalar horizon budget remain the
decisive dynamics gaps.  This module is likewise source-only and unverified.

### Implemented next: actual strict-pair conditional Gaussian law

`InitializationActualCompressionStrictGaussianConditional.lean` now turns
the measurable strict-high/complement matrices into a jointly measurable
amplitude pair.  It gives the explicit environment-indexed kernel and its
conditional law, identifies every frozen fiber as Gaussian, and proves
fiberwise independence from the isotropic standardized-amplitude covariance
and the cutoff module's projection orthogonality.  Consequently the
complementary amplitude has its stated conditional law after exposure of the
environment and the full strict-high component.

This removes the former hard-projector joint-measurability premise.  It is
still only the probabilistic disintegration layer: selecting the analytic
reference functional, proving its effective-dimension and quadratic-tail
bounds, and transporting that tail through the entry shell remain open.  That
source batch remains unverified by instruction; later Lean verification must
be limited to the touched modules and this roadmap.

### Implemented next: selected strict-reference conditioning

`InitializationActualStrictReferenceConditional.lean` defines measurable
reference selectors from the exposed `(environment, strict-high amplitude)`
pair. It proves the complement's conditional law for a selector exactly when
the full-pair complement kernel factors through it, and gives the economical
recoverable-selector corollary. Thus an information-preserving reference can
be used immediately, while a lossy reference must carry the genuinely needed
mixed/disintegrated kernel instead of inheriting independence by assertion.

### Implemented next: literal post-kick strict-reference bridge

`InitializationActualPostKickStrictSplitBridge.lean` defines the literal
post-first-kick output-feature covariance and a finite-source reference
covariance. It records the exact finite-basis ridge effective dimension and
an explicit shellwise condition for a high-conditioned reference feature map:
measurability, covariance approximation to the literal post-kick operator,
and a uniform effective-dimension bound. No comparison or effective-dimension
estimate is claimed without those fields.

`InitializationActualPostKickStrictReferenceKernel.lean` then uses the finite
Euclidean source basis to upgrade fixed-vector measurability to joint
measurability in environment, high component, and complement. It constructs
the pushforward reference-field kernel and proves the corresponding
conditional law after exposing the complete environment/high pair. The
remaining analytic task is now precise: construct the reference from the
actual first-kick features and prove its shellwise covariance and effective-
dimension bounds, then establish its quadratic tail.

### Implemented next: quadratic hidden-score rank-five small-ball bridge

`InitializationHiddenQuadraticSmallBallBridge.lean` writes the literal five
hidden-kick scores as exact degree-two polynomials of the standardized
amplitude, constructs their non-amplitude conditional kernel, and identifies
them with the actual initialized score family. A rank-five linearization
certificate records the exact required inputs: a fifth singular-value margin,
an equality to a linear Gaussian map plus remainder, and an explicitly charged
good-set remainder bound. From it Lean derives the fifth-power small-box
bound, including the bad-environment and remainder charges.

This does not replace the missing Gaussian-chaos argument by a covariance
claim. The still-open analytic step is to construct the linearization with a
uniform fifth-direction margin and control the quadratic remainder. Together
with the post-kick covariance/effective-dimension estimate and the uniform
stopped-dynamics closure, these are the remaining main-theorem mechanisms.

### Implemented next: concrete frozen-high post-kick candidate

`InitializationPostKickStrictReferenceCandidate.lean` reconstitutes an
initialization from the non-amplitude environment and strict-high standardized
amplitude with zero complement, applies the literal simultaneous gradient
kick, and uses normalized output-feature synthesis as the finite source map.
Its covariance equals the corresponding frozen-high one-kick covariance.
Joint measurability, shellwise comparison to the actual covariance, and
effective-dimension control remain explicit installation premises.

### Implemented next: concrete quadratic-score rank candidate

`InitializationHiddenQuadraticRankCertificateCandidate.lean` constructs the
literal linear coefficient matrix and quadratic remainder of the five hidden
scores. A positive determinant of the concrete five-by-five row Gram gives
rank five, surjectivity, and pointwise positivity of its fifth singular value.
The only remaining certificate inputs are a uniform quantitative margin and a
charged remainder good-set tail.

### Implemented next: full-entry stopped-region assembly

`InitializationStoppedRegionCertificateAssembly.lean` assembles the actual
stopped-region certificate using the full-entry event, fixed energy, and
radius `3ρ/4`; the finite-prefix bridge supplies half descent. Entry
probability, scalar budget, stability/margin, and uniform product-tangent PL
on the stopped ball remain explicit analytic inputs.

All additions above are source-only and unverified under the active
implementation-first instruction. The Lean source total is now **133,417**
lines; a later pass must verify only these edited modules and the roadmap.

### Implemented next: explicit full-entry charge for the stopped certificate

`InitializationStoppedRegionFullEntryProbability.lean` names the exact
finite-coordinate Gaussian union charge already proved for `fullEntryEvent`
and converts its real-valued bound into the native `ENNReal` probability
inequality.  The full-entry stopped-region constructor can now install this
charge directly, instead of accepting an abstract good-event probability
premise.  This is deliberately only probability bookkeeping: the entry-loss
bound, horizon budget, curvature stability, and uniform product-tangent PL
on the stopped ball remain explicit analytic hypotheses.

This addition is source-only and unverified under the implementation-first
instruction.  The next verification pass must remain restricted to this new
module, the changed companion modules, and this roadmap.

### Implemented next: concrete quadratic-remainder amplitude-box tail

`InitializationHiddenQuadraticRemainderAmplitudeTail.lean` discharges the
formerly abstract remainder-good-set mechanism in the hidden five-score
certificate.  It defines a standardized-amplitude coordinate box, proves
that an entrywise quadratic-coefficient envelope gives the literal Euclidean
remainder bound

```text
sqrt(5) * n^2 * ((sqrt(n))^(-1) * B)^2 * K,
```

and charges failure of that box by the pre-existing finite standardized
Gaussian coordinate-union tail.  Hence the literal rank certificate now
needs only a uniform coefficient envelope and a uniform fifth singular-value
margin; it no longer needs a separately invented quadratic-remainder tail.
The coefficient envelope and the quantitative fifth-direction margin remain
genuine analytic inputs, and no covariance-only shortcut is claimed.
The deterministic box radius can be too coarse for the manuscript's target
polylogarithmic scale, so the degree-two Gaussian-chaos/hypercontractive
estimate remains necessary for a sharp closure.  This is a valid fallback
reduction, not a replacement for that analytic argument.

This addition is source-only and unverified under the implementation-first
instruction.  Later checking must be confined to this new module and the
other edited files.

### Implemented next: direct covariance-eigenfamily hidden-score route

`InitializationHiddenQuadraticRowGramCovariance.lean` identifies the actual
linear five-score covariance with one third of the literal `5 × n` row Gram,
proves positive semidefiniteness, and turns determinant-plus-trace bounds into
an orthonormal five-dimensional covariance eigenfamily.

`InitializationHiddenQuadraticQuantitativeRankMargin.lean` makes the trace
bound concrete: on its measurable determinant-and-linear-entry-envelope event
the row-Gram trace is at most `5 n B^2`, hence every covariance eigenvalue is
at least

```text
d / (3 * (5 n B^2)^4).
```

`InitializationHiddenQuadraticCovarianceCertificate.lean` uses that
eigenfamily directly in the Gaussian fifth-power small-ball theorem and
integrates the resulting fiberwise estimate back to the actual initialized
five-score field.  This is economically stronger than routing through a
fifth-singular-value interface: it removes that conversion entirely.  Its
concrete amplitude-box constructor now needs a selected high-probability
environment event contained in the explicit quantitative-margin event, plus
the separate quadratic coefficient envelope.

What remains is analytic, rather than finite-dimensional bookkeeping: a
positive uniform determinant floor with manuscript-scale probability, a
compatible linear coefficient envelope, and a sharp remainder estimate.
The coarse amplitude-box remainder remains only a fallback.

### Implemented next: spectral quadratic-Gaussian remainder tail

`InitializationHiddenQuadraticGeneralGaussianTail.lean` adds the sharper
tail route for a degree-two remainder.  It proves that a norm dominated by a
positive-semidefinite quadratic form has the existing diagonal Gaussian
Chernoff tail after an orthogonal spectral diagonalization and a rotation-law
identification.  It includes both real-valued and `ENNReal` forms and applies
the statement directly to the literal hidden remainder.

This leaves three exact inputs: a uniform PSD quadratic majorant of the
literal remainder, usable spectral bounds, and a proof that the project's
standardized `N(0, I/3)` amplitude law is invariant under the diagonalizing
orthogonal map.  The last is expected to follow from Mathlib's finite
Gaussian rotation theorem once the project law is identified with it; no such
identification has been asserted here.

### Audited blocker: actual post-kick candidate measurability

The strict-reference candidate cannot presently lose its joint-measurability
premise by a superficial wrapper.  `FixedParameters` and
`TrainableParameters` do not carry ambient measurable structures, and the
project has no jointly measurable/continuous `Lp` lift for the post-kick
`outerFeatureL2` family.  Existing results establish only finite scalar test
coordinates.  The missing reusable theorem is a jointly Borel measurable,
preferably continuous, map from frozen environment/high amplitude to the
post-kick `Lp` feature.  That must be built from an `Lp` lift for bounded
jointly continuous compact-support fields and finite-coordinate post-kick
gradient measurability.

All of these additions are source-only and deliberately unverified under the
active implementation-first instruction.  The Lean source total is now
**134,378** lines.  Later verification must be restricted to the edited
hidden-score modules and this roadmap; it must not build the whole project.

### Implemented next: spectral remainder certificate and rotation law

`InitializationHiddenQuadraticSpectralRemainderCertificate.lean` turns the
literal remainder ball

```text
{xi | norm(remainder(e, xi)) <= delta}
```

into the good set of the direct covariance certificate.  Its complement is
charged by the proved spectral Chernoff expression, so a PSD majorant plus
spectral data now feeds the actual initialized five-score small-ball bound
without a separate remainder-tail interface.

`InitializationStandardizedOutputAmplitudeRotationInvariance.lean` proves
the missing project-specific Gaussian law fact: the standardized
output-amplitude Euclidean vector is centered, has covariance `(1/3) I`, and
has exactly the same law after every real linear isometry.  The companion
`InitializationHiddenQuadraticSpectralRotationConstructor.lean` supplies
the invariance field of the spectral-tail record automatically.  Thus a
non-diagonal spectral majorant no longer needs a caller-supplied rotation-law
hypothesis.

### Implemented next: global-energy identity majorant

`InitializationHiddenQuadraticIdentityMajorant.lean` proves, from the
uniform entrywise quadratic-coefficient envelope `K`, the fixed PSD matrix
majorant

```text
norm(remainder(e, xi)) <= sqrt(5) K norm(xi)^2
```

at positive width.  The exact all-width form retains the cancelling factor
`(sqrt(n))^(-2) n`.  The majorant is the scalar identity, so it has a
trivial diagonalizer and installs directly into the spectral remainder
certificate.  This removes both the old amplitude-box tail interface and a
separate rotation-invariance assumption from this fallback path.

The resulting Chernoff product still carries all `n` eigenvalues.  It can be
too coarse for the manuscript's desired inverse-logarithmic scale, so it is
not presented as the final Gaussian-chaos estimate.  The remaining sharper
tail problem is now narrow and concrete: construct a low-trace or otherwise
scale-efficient PSD majorant for the literal quadratic remainder, then use
the already formalized spectral route.

These additions are source-only and unverified under the active
implementation-first instruction.  The Lean source total is now
**134,930** lines.  Later checking must remain limited to the edited files
and this roadmap; the whole project must not be built.

### Implemented next: coefficient-energy majorant and trace-effective tail

`InitializationHiddenQuadraticEnergyMajorant.lean` replaces the scalar
identity fallback by the literal environment-dependent PSD matrix

```text
Q(e) = (2 n)^(-1) [5 I + sum_j C_j(e)^T C_j(e)],
```

where `C_j` is the exact quadratic coefficient matrix of hidden score `j`.
It proves directly that the Euclidean norm of the literal quadratic remainder
is bounded by this matrix form and that

```text
trace Q(e) = (2 n)^(-1) [5 n + sum_(j,k,l) C_j(e,l,k)^2].
```

Thus no coefficient-envelope or amplitude-box premise is required for the
main remainder majorant.  The old identity majorant remains a fallback.

`InitializationHiddenQuadraticPSDMatrixSpectralData.lean` uses Mathlib's
Hermitian eigenbasis to build the actual orthogonal diagonalizer for every
real PSD finite matrix.  It proves the exact quadratic-form diagonalization
and `sum eigenvalues = trace`, and combines this with the project-specific
Gaussian rotation law.  There is no longer a caller-supplied spectral-data or
rotation-invariance premise for the coefficient-energy matrix.

`InitializationHiddenQuadraticSpectralChernoffTrace.lean` proves the
half-domain product estimate

```text
product_k (sqrt(1 - c lambda_k / 3))^(-1)
  <= exp(c * sum_k lambda_k / 3),
```

which turns the finite spectral Gaussian Chernoff product into a
trace-effective, width-independent exponent.  The family and concrete
certificate modules then connect this estimate to the actual five-score
small-ball certificate without generic PSD-majorant, spectral-family, or
eigenvalue-sum hypotheses.

### Implemented next: measurable concrete hidden-tail event

`InitializationHiddenQuadraticConcreteEnergyEvent.lean` defines the one
finite non-amplitude environment event on which all hidden-tail inputs hold:

```text
row-Gram determinant >= d,
row-Gram trace <= T,
coefficient-energy-majorant trace <= L.
```

It proves measurability directly from the finite integral coefficients and
its explicit square-sum trace formula.  Membership feeds the final concrete
covariance-and-tail certificate; only scalar conditions
`sigma^2 <= d / (3 T^4)`, `c L / 3 <= 1/2`, and the displayed exponential
budget remain besides the probability of the event.

This isolates the missing analytic tail precisely: establish a
manuscript-scale high-probability lower determinant and upper two trace bounds
for that explicit measurable event.  No conditional Gaussian approximation,
unspecified spectral decomposition, or uncharged quadratic remainder remains
in this subpath.

All additions remain source-only and unverified under the active
implementation-first instruction.  The Lean source total is now
**136,091** lines.  Any later verification must be restricted to these
edited hidden-tail files and this roadmap, never the entire project.

### Implemented next: concrete hidden-score anti-concentration and tail ledger

`InitializationHiddenQuadraticConcreteEnergyAntiConcentration.lean` now
specializes the covariance-and-Chernoff certificate to the literal measurable
determinant--row-trace--energy event.  It gives the exact initialized
five-score small-box bound with only the pushforward mass of that event's
complement, the explicit quadratic Chernoff charge, and the Gaussian
fifth-power term.  It adds no probability premise or new abstract interface.

For five point-kernel sections,
`InitializationHiddenQuadraticInnerKernelEnergyTraceTail.lean` discharges
one of the three event failures: the coefficient-energy trace is bounded on
the complement of the existing outer-weight maximum event, yielding the
already formalized finite Gaussian charge

```text
sum_(k,i) 2 exp(-W^2 / (2 outerWeightVariance(r))).
```

The event-complement ledger therefore leaves exactly two unknown charges: the
literal hidden-score row-Gram determinant lower tail and its trace upper tail.
The existing trigonometric output-analysis Gram tail cannot fill either gap:
its entries are `integral outerFeature * test`, whereas the needed matrix has
entries `n^(-1/2) integral residualOffset * hiddenResponse * test`.  No
equality, perturbation, or probability-transfer theorem connects these two
matrices.

### Implemented next: canonical stopped-region scalar assembly

`InitializationStoppedRegionCanonicalBudget.lean` removes three repeated
full-entry premises from the stopped-region certificate.  Existing lemmas now
supply the entry-energy cap, the actual tangent margin from the canonical
manuscript budget plus width calibration, and the all-time curvature schedule
from the twice-limit scalar stability bound.  The genuine remaining fields are
the horizon/width inequalities, the first-kick capture-or-PL alternative, and
uniform product-tangent PL on the stopped ball.

These additions are source-only and unverified under the active
implementation-first instruction.  Static hygiene (no `sorry`/`admit`,
100-character Lean lines, and whitespace checks) passed for the three new
modules and this roadmap.  The Lean source total is now **136,420** lines.
The later compiler pass must verify only the changed modules and their direct
edited dependencies; it must not build the whole project.

### Implemented next: point-kernel trace closure for the concrete hidden tail

`InitializationHiddenQuadraticInnerKernelRowGramTraceTail.lean` closes both
upper-trace charges for five sections of the form
`v_j(y) = innerKernel fixed (x_j)`.  On `fullEntryEvent`, it proves the
linear-coefficient envelope

```text
|linearCoefficient(j,k)| <= 2 * (B + T) * W,
```

so the literal row-Gram trace is bounded by its displayed finite sum.  The
same full-entry outer-weight bound gives the coefficient-energy trace bound
already used by the quadratic Chernoff route.  Consequently the exact
concrete-event failure ledger is now

```text
P(concrete event complement)
  <= P(hidden-score row-Gram determinant event complement)
     + fullEntryGaussianFailureBudget.
```

This is an economic reduction: the earlier separate outer-weight energy-tail
charge is redundant and has been removed from the sharp ledger.  It does not
prove the remaining determinant lower tail.  The existing rowwise tail
theorems do not apply directly because their summands are for a different
output-analysis matrix.  Here `initialResidualOffset` is only the common
output-bias-minus-target factor, so a fresh conditional factorization over
outer rows may still be viable; that factorization and its matrix tail have
not yet been formalized.

### Implemented next: residual-local stopped-ball certificate

`InitializationStoppedRegionResidualLocalCertificate.lean` removes the
abstract product-tangent-energy field from the full-entry stopped certificate.
It converts the already formalized direct-Taylor determinant and the
transported-ball relative target-projection estimate into the exact
`ProductTangentKernelEnergyLowerOnTrainableBall` statement, then installs it
in the explicit-tail stopped-region certificate.  The remaining genuine
moving-feature input is therefore the uniform relative residual estimate on
the transported ball, alongside the direct-Taylor error and determinant
inputs; no global finite-rank covariance ridge is asserted.

### Audited blocker: literal post-kick `Lp` measurability

The strict-reference post-kick field cannot yet be made measurable by a
finite-dimensional wrapper.  `FixedParameters` and `TrainableParameters`
still lack measurable/topological instances, while `outerFeatureL2` is built
using `MemLp.toLp`; the project has no parametric `Lp`-valued measurable
lifting theorem.  The minimal reusable result is: a jointly measurable,
uniformly bounded scalar field on the compact normalized source interval
induces a measurable map into `Lp ℝ 2 normalizedIntervalMeasure`.  The
literal first-kick field also needs scalar joint measurability through its
Bochner gradient integrals.  Until those facts are constructed, the
post-kick strict-reference comparison remains properly conditional.

All additions remain source-only and unverified under the active
implementation-first instruction.  Static hygiene passed for the newly
added modules and this roadmap.  The Lean source total is now **137,007** lines.
Any compiler pass must be restricted to the changed files and direct edited
dependencies; it must not build the full project.

### Implemented next: exact point-kernel hidden-score probability ledger

`InitializationHiddenQuadraticConcreteEnergyENNRealLedger.lean` converts the
real-valued determinant-plus-full-entry ledger into the `ENNReal` form used by
the conditional Gaussian small-ball theorem.  For five point-kernel sections,
the actual initialized score box now has the exact bound

```text
determinant-event complement
+ full-entry Gaussian budget
+ quadratic Chernoff remainder charge
+ five-dimensional Gaussian small-box charge.
```

No determinant probability is assumed or hidden in this statement.  Thus the
initial hidden-tail route has a single, named nonstandard probability gap
rather than three unrelated trace/remainder interfaces.

### Implemented next: conditional complete-outer-row factorization

`InitializationHiddenQuadraticPointKernelRowFactorization.lean` proves that
the preceding determinant event has the correct conditional product structure.
After conditioning on `outerFeatureMatrixEnvironmentTuple`, the output bias
and inner fixed block are common, while every coefficient column is a function
of exactly one complete outer phase/weight row.  The literal `5 x n` matrix,
its `5 x 5` row Gram, and each Gram entry are identified with their finite
row-factorized forms.  The module then constructs the actual conditional law
whose fiber is the product `outerFeatureMatrixFiberRowMeasure`.

This corrects the earlier overly pessimistic dependence assessment:
`initialResidualOffset` is definitionally output bias minus target, so it is
constant across the exposed outer rows.  Conditional matrix concentration is
therefore a viable next layer.  It still needs two genuine analytic inputs:
bounded/truncated row summands and a positive population five-direction
margin for the residual-weighted cosine-response matrix.  Existing positive
trigonometric output-analysis Grams cannot supply that margin because they
omit the residual, hidden-response, selected-coordinate, and point-kernel
factors.

All additions remain source-only and unverified under the active
implementation-first instruction.  Static hygiene passed for the newly
added modules and this roadmap.  The Lean source total is now **137,554**
lines.  Later compilation must be restricted to the changed files and their
direct edited dependencies; the full project must not be built.

### Implemented next: finite hidden-score determinant stability

`InitializationHiddenQuadraticPointKernelRowGramDeterminantStability.lean`
adds the deterministic finite-dimensional handoff for the newly factorized
hidden-score Gram.  Given an arbitrary `5 x 5` reference matrix with positive
determinant, the existing finite determinant-continuity lemma supplies
strictly positive entrywise radii; any fiber row Gram in that box belongs to
the literal half-reference-determinant event.  The module also gives the
raw-initialization specialization through the complete-outer-row
factorization.

This is intentionally only a stability transfer.  It neither declares a
reference determinant positive nor bounds the probability of entrywise
closeness.  The remaining determinant-tail program is now exact: identify a
positive fiber population/reference Gram, prove the five-by-five entrywise
concentration on the product row fiber, and integrate that tail using the
already constructed conditional law.  No final training conclusion follows
until those analytic inputs are established.

### Implemented next: exact hidden-score fiber population Gram

`InitializationHiddenQuadraticPointKernelFiberMean.lean` defines the actual
conditional product-row expectation of the literal five-point hidden-score
row Gram.  It proves the entrywise integral formula, Borel measurability of
the fiber Gram, pointwise Gram positive semidefiniteness, Hermitian symmetry
of the mean, and positive semidefiniteness of the mean from the explicit
entrywise integrability premise.

This replaces an informal “population matrix” placeholder by its exact Lean
object.  Semidefiniteness alone is not a rank-five margin: proving that this
mean has strictly positive determinant on the required common-environment
region remains an analytic theorem, not an implementation detail.

### Implemented next: hidden-score truncated conditional concentration

`InitializationHiddenQuadraticPointKernelRowHoeffding.lean` supplies the
missing bounded-row layer without an uneconomical joint maximum event.  It
truncates only the complete outer-weight rows.  Conditional on the common
environment and a residual cap, every normalized hidden-score Gram summand is
bounded by

```text
((sqrt n)^(-1) * 2 * R * W)^2.
```

The module proves the exact retained-row product mean, the two one-sided
Hoeffding tails, measurability of the dynamic centered statistic, and the
pathwise equality of the raw Gram and retained sum away from the existing
outer-weight Gaussian failure union.

`InitializationHiddenQuadraticPointKernelRowHoeffdingTail.lean` pays the
finite `5 x 5` union once.  It gives the fixed-fiber raw-Gram entrywise tail
around that exact truncated mean with charge

```text
outer-weight Gaussian union + 50 * Hoeffding(R, W, epsilon).
```

`InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport.lean`
then transports any such uniform fiberwise measurable event to the original
initialization law, adding only the complement charge of the chosen
common-environment event.  It supports environment-dependent matrix centers,
which is necessary for the truncated fiber mean.

Consequently the hidden-score determinant lower-tail route now has all
finite/probabilistic plumbing: factorization, exact fiber mean, bounded-row
concentration, `25`-entry union, determinant stability, and conditional
integration.  The single remaining nonstandard step is analytic: a usable
strict determinant lower bound for the relevant truncated fiber mean on a
measurable common-environment event, with a compatible residual cap and
environment-complement rate.  No such bound has been asserted here.

All files in this batch are source-only.  Static hygiene passed (no
`sorry`/`admit`, no Lean source line over 100 characters, and clean whitespace
checks).  The Lean source total is now **138,874** lines.  In accordance with
the active implementation-first instruction, no Lean/Lake verification has
run; a later check must be limited to these edited files and direct
dependencies, never the full project.

### Implemented next: determinant-tail closure conditional on the analytic margin

`InitializationHiddenQuadraticPointKernelDeterminantTail.lean` composes the
new concentration, stability, and conditional-law modules into the exact
pushforward determinant charge consumed by the hidden-score small-box ledger.
On a measurable common-environment event it assumes only:

```text
1. a fiber residual cap R;
2. a uniform entrywise radius rho for which the truncated fiber mean forces
   determinant >= d.
```

It then proves that the complement of the literal non-amplitude determinant
event is bounded by the common-environment complement mass plus the explicit
outer-weight union and `50`-entry Hoeffding charges.  The conclusion is on
the correct `nonAmplitudeEnvironmentTuple` pushforward measure, so it can be
substituted directly into the existing concrete-energy ENNReal ledger.

Thus the current remaining hidden-score obligation is no longer a Lean
probability composition gap: it is precisely the analytic construction and
rate calibration of that measurable environment event and its positive
truncated-mean determinant margin.

The source total after this addition is **139,030** Lean lines.  This remains
an implementation-only milestone; no compiler or whole-project verification
has been run.

### Implemented next: end-to-end conditional hidden-score small-box ledger

`InitializationHiddenQuadraticPointKernelConcreteTail.lean` installs the
new determinant tail directly into the existing concrete-energy ENNReal
small-box ledger.  Its initialized five-score probability bound now displays
every charge in one place:

```text
common-environment complement
+ outer-weight truncation Gaussian union
+ 50-entry Hoeffding term
+ full-entry Gaussian budget
+ quadratic Chernoff remainder
+ five-dimensional Gaussian small-box factor.
```

The determinant event is handled on the correct non-amplitude pushforward
measure before it is inserted.  Consequently there is no remaining hidden
score event-conversion or extended-real bookkeeping gap.  The only open
ingredient in this branch is the explicitly named analytic environment/margin
construction, together with a manuscript-scale calibration of the displayed
charges.

The Lean source total is now **139,150** lines.  These additions remain
unverified by Lean at the user's current implementation-first checkpoint.

### Implemented next: direct-Taylor truncated-mean reference bridge

`InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceBridge.lean`
advances the more central two-target direct-Taylor branch.  On the canonical
common-environment event, it compares every entry of the row-truncated
direct-Taylor fiber mean with the deterministic target-test population
reference.  The error is the explicit sum of:

```text
Taylor correlation remainder
+ discarded outer-row Gaussian charge
+ common-environment Gaussian-chord approximation error.
```

This uses the existing bounded target-test reference and truncation results,
instead of rebuilding another covariance model.  It still does not assert a
positive reference determinant, a tail for the Gaussian-chord approximation,
or compatible quantitative parameters.  Those remain the real analytic
inputs before the existing direct-Taylor determinant and stopped-path ledgers
can close.

The Lean source total is now **139,268** lines.  The module has passed static
hygiene only; compiler verification remains deferred as requested.

### Audit: economical direct-Taylor and stopped-ball boundary

The new truncated-mean comparison is a valid alternate route, but it must not
be extended into a second parallel determinant ledger.  The existing
`InitializationDirectTaylorTargetBasisTestReferenceTransfer.lean` already
uses the compactified Gaussian-chord mesh tail, the bounded actual target-test
Gram, and the same deterministic population reference to reach a raw
direct-Taylor determinant tail.  Repeating that route through the random
truncated mean would add a fourth tail decomposition without removing an
analytic premise.

The stopped-ball issue is also now narrower than a generic moving-feature
claim.  `InitializationFullEntryResidualL2StoppedBallRelativeTransport.lean`
already transports an initial target-projection ratio through the full-entry
trainable ball, with an explicit residual floor, ceiling, and movement budget.
`InitializationFullEntryCanonicalResidualLocalHighShellHitting.lean` feeds
the projected-high source shell and a direct-Taylor high-Gram determinant into
the resulting finite-horizon hitting conclusion.  What remains is the
manuscript-scale simultaneous calibration of that shell/determinant event and
of the displayed scalar floor--movement inequality; it is not another
abstract stopped-trajectory interface.

The separate post-kick strict-reference route remains conditional for three
different reasons: it needs joint `Lp`-valued measurability of the frozen-high
post-kick synthesis, a shellwise comparison between the literal post-kick
covariance and that candidate, and a usable effective-dimension estimate.
The first is a missing parametric Bochner/outer-feature lifting theorem; the
latter two are analytic estimates, not event bookkeeping.

### Implemented next: measurable actual strict-complement compression shell

`InitializationActualCompressionStrictEnergyShell.lean` makes the strict
spectral-complement route usable as an actual initialization event.  For the
literal environment-dependent complement matrix, it identifies the squared
finite-Hilbert compression norm with the finite coordinate-Gram quadratic
form

```text
< G(e) C_minus(e) xi, C_minus(e) xi >.
```

Both factors are measurable finite matrix actions.  Hence the resulting
strict-complement compression shell is measurable under nonnegative cutoff
and radius.  The pre-existing standardized-amplitude energy shell is included
in it, so its complement pays only the already available coordinate Gaussian
union charge.

This removes the former `Lp`-valued measurability obstruction for this shell;
no post-kick random-field lifting or new concentration inequality is needed.
It does **not** supply `Lp`-valued measurability for the frozen-high post-kick
feature synthesis, nor prove the covariance comparison or effective-dimension
bound.  Those remain the genuine obligations of the strict-reference branch.

The Lean source total is now **139,578** lines.  This is source-only progress:
no Lean compiler, Lake build, or axiom audit has run in the current
implementation-first batch.

### Implemented next: universal finite-source ridge-dimension bound

`FiniteSourceRidgeEffectiveDimension.lean` proves directly from the finite
Gram-resolvent equation that every finite source map has ridge effective
dimension at most its source width.  The proof is termwise: the `k`th
contribution is `1 - mu <R e_k, e_k>`, and the same positive shifted equation
proves the remaining quadratic form is nonnegative.

`InitializationPostKickStrictReferenceCandidateDimensionWidth.lean` installs
this result in the literal frozen-high candidate condition, so its
effective-dimension premise is no longer needed when the (coarse) bound
`dimensionBound = n` is acceptable.  Its candidate measurability and
shellwise covariance-comparison premises remain explicit.

This is intentionally not a manuscript-scale closure: `n` is much larger
than the required polylogarithmic effective-dimension estimate.  It cleanly
separates that analytic sharpening from the standard finite-dimensional fact.

### Next economical route: compact-source parametric `L²` lifting

The remaining candidate-measurability premise is no longer an unspecified
Bochner obstacle.  A source audit identified a short reusable Mathlib route
for a jointly continuous scalar field `F : P × [-1,1] -> ℝ`:

```text
P -> C([-1,1], ℝ)
  -> [-1,1] ->ᵇ ℝ
  -> ℝ ->ᵇ ℝ              (precompose with `projIccCM`)
  -> Lp ℝ 2 normalizedIntervalMeasure.
```

The first arrow follows from
`ContinuousMap.continuous_of_continuous_uncurry`; compactness turns continuous
functions into bounded continuous functions; and
`BoundedContinuousFunction.toLp` is continuous linear.  On the normalized
source law, the interval-projected extension agrees almost everywhere with the
original field by the existing `Icc` support witness and
`ContinuousMap.IccExtendCM_of_mem`.  Hence this produces the desired
`Lp`-valued continuity, and therefore measurability, without a new general
Bochner theorem.

For the literal frozen-high first-kick candidate, the economical proof order
is coordinatewise: establish joint continuity of the four scalar
`populationGradient` coordinates in `(environment, high)` using
`continuous_parametric_integral_of_continuous`, assemble the finite updated
parameter fields, and apply the preceding compact-source lifting to each
outer-feature coordinate before taking the finite synthesis.  This avoids
inventing topology on the bare `FixedParameters` and `TrainableParameters`
records.  It is an implementation plan, not a completed measurability proof:
the needed joint continuity of the post-kick coordinate integrands and the
final `Lp` equality bridge remain to be formalized.

### Implemented next: reusable parametric source regularity primitives

The planned compact-source route is now implemented in three reusable layers.

* `ParametricL2Icc.lean` constructs a continuous and measurable map into
  `Lp ℝ 2 normalizedIntervalMeasure` from a jointly continuous field on
  `P × [-1,1]`.  It uses exactly the compact-open curry, clamped bounded
  continuous extension, and Mathlib `toLp` composition described above.  A
  support-based theorem identifies its representative almost everywhere with
  any supplied global field that agrees on the source interval.
* `ParametricNormalizedIntervalIntegral.lean` proves the corresponding scalar
  statement for normalized population integrals.  Thus later proofs need not
  repeat the `Icc` restriction and support transport around each integral.
* `InitializationDecodedJointRegularity.lean` works directly with a
  continuous map into the finite initialization-coordinate space, avoiding
  topology on parameter records.  It proves joint continuity of decoded
  inner/outer/network/residual/tangent fields and then each of the four scalar
  `populationGradient` coordinates by the new integral lemma.

This removes the generic topological and compact-source integration work from
the literal frozen-high candidate.  Still open is the final specialization:
prove continuity of the frozen-high coordinate sample, package the four
updated coordinates into the synthetic post-kick sample, and use the new
`Lp` lift to identify the resulting finite outer-feature synthesis with the
candidate feature map.  The covariance comparison and a polylogarithmic
effective-dimension estimate remain separate analytic obligations.

Static hygiene passed for these modules (no `sorry`/`admit`, no Lean source
line over 100 characters, and clean whitespace).  The Lean source total is
now **140,017** lines.  Consistently with the implementation-first checkpoint,
no Lean/Lake compiler verification or axiom audit has been run; later checks
must be confined to these edited files and their direct dependencies.

### Implemented next: literal frozen-high candidate measurability

`InitializationFrozenHighScalarContinuity.lean` completes the postponed
specialization of the new compact-source route.  It proves that the literal
frozen-high sample is continuous in its non-amplitude environment and exposed
strict-high Euclidean amplitude; derives continuity of all four coordinates
of the exact simultaneous population-gradient update; and obtains joint
continuity of every fixed-source scalar representative of the frozen-high
post-kick feature synthesis.

The module then applies `ParametricL2Icc` and proves, by an almost-everywhere
representative equality, that this lifted field is exactly
`initializationPostFirstKickStrictReferenceCandidateFeatureMap` applied to
the fixed complementary source vector.  Therefore the actual candidate is
jointly continuous and Borel measurable in its conditioning pair.  No
`Lp`-valued measurability assumption remains.

`InitializationPostKickStrictReferenceCandidateDimensionWidth.lean` now
offers `initializationPostFirstKickStrictReferenceConditionOfCandidate_of_width_of_comparison`,
which installs both the literal measurability theorem and the generic
finite-source bound `effectiveDimension <= n`.  In that coarse structural
version, the **only** explicit input is the shellwise covariance comparison.
This does not yet meet the manuscript's polylogarithmic effective-dimension
scale, and it does not prove the covariance comparison itself; those are now
the two clean remaining analytic estimates in the strict-reference branch.

Targeted static hygiene passed for the five parametric/frozen-high modules and
the modified wrapper (no `sorry`/`admit`, no Lean source line over 100
characters, clean whitespace).  The Lean source total is now **140,421**
lines.  Compiler and axiom verification remain intentionally deferred under
the active implementation-first instruction.

### Implemented next: strict frozen-high covariance reduction

The post-kick comparison is now reduced to an exact scalar stability problem,
without a remaining fixed-parameter or operator-level interface.

* `InitializationPostKickStrictFrozenHighFixed.lean` proves that replacing an
  initialization sample by the literal frozen-high sample preserves every
  non-amplitude coordinate, its decoded fixed block, and its initial hidden
  curve.  It also shows that the actual-minus-frozen post-kick hidden
  coordinate is exactly `-eta` times the difference of the corresponding
  hidden population-gradient score fields.
* `InitializationPostKickStrictCovarianceReduction.lean` applies the existing
  outer-feature Lipschitz and covariance perturbation theorems.  Given a
  uniform post-kick hidden displacement `E` and a common outer-row bound
  `sum_i |W_{ki}| <= L`, it proves the literal operator estimate
  `||B_actual - B_frozen|| <= 2 * (L * E)`.

Thus the remaining comparison input is no longer an opaque covariance claim:
it is a shellwise bound for one explicit hidden-score difference.  The
currently installed strict-complement energy shell is not sufficient for that
purpose because its `tau * sqrt(n)` scale loses `sqrt(n)`.  The economical
next analytic tail is instead a Hilbert--Schmidt estimate for the actual
strict-complement source field, followed by conditional Gaussian
concentration.  This is the same finite-rank/small-singular decomposition as
the manuscript, and it avoids replacing the measurable actual projection by
the non-measurable direct-Taylor threshold construction.

Targeted static hygiene passed for both new reduction modules (no
`sorry`/`admit`, no line over 100 characters, clean whitespace).  The Lean
source total at this checkpoint is **140,702** lines.  No Lean/Lake compiler,
LSP, or axiom verification has run in this implementation-first batch.

### Implemented next: strict-complement Hilbert--Schmidt and score tail reductions

Two independent source modules now close the deterministic part of the
strict-reference comparison at the manuscript's correct scales.

* `InitializationStrictComplementHilbertSchmidtReduction.lean` defines the
  coordinate Hilbert--Schmidt norm for a map from the finite Euclidean
  amplitude space.  It proves that right composition by the actual measurable
  strict-complement projection is contractive for this norm, then proves
  ```text
  HS(L o Q) <= rho + tau * sqrt((r + 1) * (M + 1)).
  ```
  Here `L` is the literal source field, `Q` is the actual strict complement,
  and the only remaining premise is the unprojected ambient tail
  `HS(L - C) <= rho` for the true Legendre compression `C`.  Thus neither the
  source width nor an unproved projection substitution appears in this step.
* `InitializationFirstKickScoreComplementDifference.lean` expands the exact
  nonlinear point score for `a_high + a_complement` into four literal terms.
  Kernel multiplication followed by `L²` Cauchy--Schwarz gives
  ```text
  |Z(a_high + a_complement) - Z(a_high)|
    <= 2 * E * (D + 2 * H + E).
  ```
  The module specializes this at the literal measurable strict-high split and
  `etaKick`, yielding the actual-versus-frozen post-kick hidden-coordinate
  error
  ```text
  sqrt(r) * |expansion| * (2 * E * (D + 2 * H + E)).
  ```

Combined with the preceding outer-row covariance reduction, these theorems
give the explicit operator error
```text
2 * L * sqrt(r) * |expansion| * (2 * E * (D + 2 * H + E)).
```
on any shell carrying the row bound and the three source-field bounds.  The
remaining analytic task is consequently precise: establish the ambient
columnwise Hilbert--Schmidt Legendre tail `HS(L - C) <= rho`, and apply the
existing conditional Gaussian framework to obtain a polylogarithmic `E` for
the strict complement (along with compatible `D`, `H`, and outer-row shell
bounds).  The coarse energy shell is deliberately not used because it pays
an avoidable `sqrt(n)` factor.

Static hygiene passed for all four strict-reference reduction modules (no
`sorry`/`admit`/axiom or debug directives, no line over 100 characters, and
clean whitespace).  The Lean source total is now **141,651** lines.  As
requested, no Lean/Lake compiler, LSP, or axiom audit has been run; later
verification must be confined to these changed files and direct dependencies.

### Implemented next: economical strict-complement analytic and conditional tail

The strict-reference route now has one canonical finite-width tail chain.
The coarse full-entry and row-energy variants were deliberately not retained:
the coordinatewise radius-seven mesh route has the smaller response factor
and is the one that can plausibly meet the manuscript's logarithmic ledger.

* `InitializationSourceDirectTaylorHilbertSchmidtTail.lean` removes the last
  abstract ambient-tail premise.  It identifies the actual direct-Taylor
  column sum exactly, transfers it through the true shifted-Legendre best
  compression, and proves that the strict complement is bounded by the
  literal smooth-core `H^10` Hilbert--Schmidt tail plus
  `tau * sqrt ((r + 1) * (M + 1))`.
* `InitializationMeshResolvedStrictComplementH10Tail.lean` feeds that result
  through the existing coordinatewise full-hidden Cauchy event, deterministic
  mesh-resolution certificate, and mesh-resolved degree certificate.  On the
  literal event it yields
  ```text
  HS(L o Q) <= tolerance + tau * sqrt ((r + 1) * (M + 1)),
  ```
  where `Q` is the measurable actual strict complement.  It does not replace
  `Q` by a nonmeasurable direct-Taylor projection.
* `InitializationActualStrictComplementSourceFiberMarkovTail.lean` proves the
  reusable exact identity
  ```text
  E ||T xi||^2 = (1/3) HS(T)^2
  ```
  for any deterministic finite source map and the standardized initialized
  Gaussian amplitude.  Markov then gives the dimension-free tail
  `(1/3) rho^2 / radius^2` from `HS(T) <= rho`.  The same bound is transported
  to every literal `(environment, high-amplitude)` strict-complement fiber;
  no ambient `n`-coordinate Chernoff product is paid.
* `InitializationMeshResolvedStrictComplementFiberTail.lean` composes the
  preceding two facts.  Thus the actual conditional complement source field
  has the displayed Markov tail with
  `rho = tolerance + tau * sqrt ((r + 1) * (M + 1))` on the mesh-resolved
  Cauchy event.

This closes the deterministic/conditional **form** of the missing analytic
tail.  The remaining analytic work is quantitative and explicit: prove a
joint width-scale calibration for the coordinatewise mesh event (its failure
budget, mesh resolution, and phase bound), prove that its named degree is a
power of `log n`, and choose `tolerance`, `tau`, and `radius` so the Markov
charge is inverse-logarithmic.  The still-separate strict-reference inputs
are polylogarithmic effective dimension and compatible high/residual/outer-row
shell bounds before the existing entry-to-descent bridge can be applied.

Targeted static hygiene passed for this source-only batch: clean whitespace
and no placeholders, axioms, or debug directives.  Two calls retain existing
unbreakable declaration identifiers longer than 100 columns.  The Lean source
total is now **142,414** lines.  As requested, no Lean/Lake compiler, LSP, or
axiom audit has run; subsequent verification is limited to these changed
files and direct imports.

### Implemented next: Hilbert--Schmidt effective-dimension reduction

`FiniteSourceRidgeEffectiveDimensionHilbertSchmidt.lean` proves the finite
source resolvent identity and the economical standard estimate
```text
d_eff(T, mu) <= ||T||_HS^2 / mu.
```
`InitializationPostKickStrictReferenceCandidateHilbertSchmidt.lean` applies
it to the literal frozen-high post-kick candidate, and
`InitializationPostKickStrictReferenceCertificateHilbertSchmidt.lean` feeds
that result directly into the paired general-`delta` certificate.  Thus the
former effective-dimension interface has been reduced to one uniform
Hilbert--Schmidt envelope for the actual candidate feature map.

That envelope is still an essential analytic estimate: the universal source
width bound is not a substitute for it.  The strict-reference support batch
now comprises 40 modules and **4,609** source lines.  Static hygiene only has
run; Lean/Lake/LSP verification and any commit remain deferred until the
requested targeted verification phase.

### Implemented next: normalized candidate closes effective dimension

The previous Hilbert--Schmidt interface can now be discharged rather than
left analytic.  `InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound.lean`
uses the existing fact that every outer sine feature has normalized `L²` norm
at most one.  Since the candidate source synthesis has the exact
`n^{-1/2}` normalization, its coordinate Hilbert--Schmidt norm is at most
one at every nonzero width.  Therefore its ridge effective dimension is at
most `mu^{-1}`.  The specialization
`InitializationPostKickStrictReferenceCertificateNormalized.lean` feeds this
uniform estimate into the literal general-`delta` certificate, eliminating
the former effective-dimension premise completely.

The remaining strict-reference requirements are now genuinely different:
the cutoff/rank/degree scale inequalities and the literal post-kick
covariance comparison must still be established at the manuscript's selected
parameters, then connected to the positive finite-width reference margin and
stopped dynamics.  The strict-reference support batch now has 42 modules and
**4,731** source lines.  Only static hygiene has run; no compiler, LSP, axiom
audit, commit, or push has occurred.

### Implemented next: fully split strict-reference certificate

`InitializationPostKickStrictReferenceCertificateScaleSplit.lean` composes
the normalized-candidate certificate with the existing split-scale algebra.
It removes both the raw Hilbert--Schmidt-scale hypothesis and the
effective-dimension hypothesis from the strict-reference certificate.  The
strict-complement tail now asks only for the explicit Taylor-tolerance,
cutoff, rank, and degree schedule inequalities; the separate full-entry
threshold calibration remains intentionally visible in its failure charge.

Consequently, no further conditional-Gaussian or effective-dimension
bookkeeping is needed on this branch.  The remaining work is quantitative and
global: prove the four schedule bounds and the full-entry failure budget at a
common logarithmic choice, then connect the resulting certificate to the
positive finite-width reference margin and stopped-dynamics closure.  The
strict-reference support batch is 43 modules and **4,773** source lines.
Static hygiene only has run; Lean verification, commits, and publication are
still deferred by the active implementation-first instruction.

### Implemented next: calibrated strict-complement fiber-tail ledger

The strict-complement tail now consumes the existing finite-event ledger
directly, instead of requiring a separate probability interface.

* `InitializationTailCalibratedStrictComplementFiberMarkovTail.lean` unfolds
  membership in the radius-seven tail-calibrated event and feeds its existing
  mesh and degree certificates to the actual strict-complement fiber Markov
  theorem.  Its general-`delta` specialization installs the canonical mesh
  resolution and reuses the existing general-`delta` degree certificate.
* `InitializationHalfProbabilityStrictComplementFiberMarkovTail.lean`
  combines the existing half-probability event at its named logarithmic degree
  with that fiber result.  Thus a single theorem gives the event's lower
  probability and the conditional source-field tail on every one of its
  environment samples.  This is a finite event-and-fiber statement, not an
  unconditional tail probability.
* `InitializationStrictComplementMarkovTailRate.lean` provides the scalar
  end of the ledger.  If the explicit HS scale is bounded by
  `(log n)^A`, then the selected radius `(log n)^(A + D + 1)` makes the
  Markov charge at most `(log n)^(-D)`.  The HS-scale premise deliberately
  remains explicit: this module neither claims a polylogarithmic degree nor
  makes an unsupported width calibration.
* `InitializationNonAmplitudeLiftMeasurable.lean` records measurability of
  the canonical representative of a non-amplitude environment.  It is a
  necessary primitive for placing environment-only analytic events on the
  base of the conditional strict-complement kernel.

### Implemented next: global actual strict-complement source tail

The preceding structural gap is now closed.  The actual strict-complement
source tail is a measurable initialization event, not just a fiberwise
statement.

* `InitializationSourceHilbertBasisMeasurability.lean` and
  `InitializationSourceHilbertJointMeasurability.lean` build measurability of
  the literal normalized source Hilbert map from compact `L²` lifts and its
  finite Euclidean basis expansion.
* `InitializationActualStrictComplementSourceHSEventMeasurable.lean` makes
  the actual environment-level inequality `HS(L o Q) <= rho` measurable;
  this uses the measurable continuous strict cutoff itself, not an abstract
  spectral selector.
* `InitializationActualStrictComplementSourceGlobalTail.lean` transports the
  fiber Markov bound through the actual conditional kernel.  A raw good event
  need only imply the environment HS condition; it need not be invariant under
  high or complementary amplitudes.  Thus the tail is bounded by the raw
  good-event complement plus its dimension-free Markov charge.
* `InitializationMeshResolvedStrictComplementGlobalTail.lean` and
  `InitializationTailCalibratedStrictComplementGlobalTail.lean` apply that
  transport to the literal mesh event and its named calibrated version.
  `InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEventMeasurable.lean`
  supplies the finite-event Borel proof needed to turn the existing real lower
  probability ledger into the corresponding ENNReal complement charge.
* `InitializationHalfProbabilityStrictComplementGlobalTail.lean` consequently
  proves an actual initialization-measure tail at the existing half-probability
  logarithmic degree.  Its right side is `1/2` plus the displayed Markov
  charge; it is an unconditional finite-width tail statement, but not yet the
  manuscript's high-probability inverse-log regime.
* `InitializationTailCalibratedStrictComplementGlobalTailRate.lean` lifts the
  scalar inverse-log calculation to the global tail: from an explicit
  logarithmic HS-scale premise it yields mesh-event failure plus
  `(log n)^(-D)` at the selected radius.
* `InitializationGeneralDeltaStrictComplementGlobalTail.lean` attaches the
  existing general-`delta` mesh ledger at its named log degree, yielding the
  actual tail charge `2 * delta` plus Markov.  Its polynomial-width
  specialization installs `delta = n^(-q)`, while
  `InitializationGeneralDeltaStrictComplementGlobalTailRate.lean` gives the
  fully assembled conditional scalar form
  `2 * delta + (log n)^(-tailD)`.
* `InitializationGeneralDeltaStrictComplementGlobalTailScaleSplit.lean`
  records the minimal two-budget interface for the last scale calculation:
  if the direct-Taylor tolerance and the cutoff contribution each use at most
  half of `(log n)^A`, their sum supplies the global
  `2 * delta + (log n)^(-tailD)` tail.  Its exponent form further reduces the
  cutoff bound to a log-power bound for `tau`, a log-power bound for the
  square root of the rank-degree dimension, and one exponent comparison.
  It also derives that square-root bound directly from separate log-power
  rank and degree estimates.  It does not assert those scale inequalities;
  deriving them from the manuscript rank, cutoff, and degree schedules is
  precisely the remaining analytic-scale task.
* `InitializationPostKickStrictReferenceConditionSourceBounds.lean` feeds
  the literal strict-complement high and global-tail bounds directly into the
  frozen-high candidate constructor.  It replaces the former opaque
  shellwise covariance-comparison premise with the exact residual, high-field,
  complement-field, and outer-row bounds, producing the deterministic error
  `2 * L * sqrt(r) * |expansion| * 2 * E * (D + 2 * H + E)`.  The separate
  effective-dimension input remains explicit, as it must until its
  polylogarithmic estimate is proved.
* `InitializationActualStrictHighSourceTail.lean` shows that the literal
  strict-high source field needs no separate Gaussian concentration: the
  actual cutoff splitting makes it at most the full source field plus the
  strict-complement field.  Its tail is therefore bounded by the existing
  full-source and strict-complement tails.  The companion
  `InitializationPostKickStrictReferenceConditionTailBounds.lean` feeds the
  exclusions of exactly those two tail events into the frozen-high reference
  condition, eliminating its former independent high-field premise.
* `InitializationGeneralDeltaStrictHighSourceTail.lean` makes this reduction
  quantitative at the general mesh budget: at the sum of the existing source
  and complement radii, the literal high-field tail has charge
  `(log n)^(-sourceD) + 2 * delta + (log n)^(-tailD)`.  Its source-output
  norm measurability is now derived from the compact `L²` source map, so this
  global high-tail statement has no remaining measurability interface.
* `InitializationResidualOffsetL2FullEntry.lean` identifies the score-side
  and residual-side amplitude-free `L²` offsets, allowing the existing
  full-entry residual estimate `B + coefficientSum` to serve the strict-score
  comparison.  `InitializationPostKickStrictReferenceConditionFullEntryTailBounds.lean`
  then also obtains its outer-row ℓ¹ envelope from full entry, so a shell
  contained in full entry and outside the two literal source tails installs
  the frozen-high covariance condition without separate residual, high-field,
  or row assumptions.  Only the effective-dimension bound is still external.
* `InitializationPostKickStrictReferenceGoodEvent.lean` names precisely that
  common shell and proves its three-charge lower real-probability ledger from
  any full-entry, full-source, and strict-complement tail bounds.  On this
  literal event, the strict-reference covariance condition now has no
  eventwise input beyond its effective-dimension estimate.  The remaining
  probability task is to instantiate this generic ledger with the calibrated
  full-entry and general-delta tail rates in one common exponent selection.

The remaining analytic tail is now a scale-selection problem: choose the
rank, cutoff, tolerance, and exponents so that
`tolerance + tau * sqrt ((r + 1) * (M + 1))` is polylogarithmic at the
already-named degree.  Event transport, its polynomial failure budget, and
the inverse-log scalar conversion are no longer gaps.  The separate
high-field, residual-offset, outer-row, effective-dimension, and
stopped-dynamics estimates remain necessary before the certificate bridge can
establish the manuscript theorem.

No Lean/Lake compiler, LSP, or axiom audit has been run in this
implementation-first phase.  A later checkpoint must verify only these new
files and their direct imports before any commit.  Static source hygiene has
been checked for the thirty-four current strict-reference modules: there are
no placeholders, axioms, debug directives, or whitespace errors.  The only
over-100-column source lines are six references to pre-existing declaration
names or import paths that cannot be split.  These modules comprise **4,184** Lean source
lines; the mixed-worktree total is intentionally not used as a progress
metric.

### Implemented next: concrete strict-reference probability ledger

`InitializationPostKickStrictReferenceGoodEventRate.lean` now instantiates
the literal three-charge shell directly.  At a general mesh failure budget it
combines the existing full-entry Gaussian charge, ordinary source-output
inverse-log charge, and strict-complement charge into
```text
1 - (fullEntryFailure + (log n)^(-sourceD)
       + 2 delta + (log n)^(-tailD))
```
for `initializationPostKickStrictReferenceGoodEvent`.  The ENNReal
strict-complement rate is converted to a real-measure charge locally, so the
generic intersection ledger stays reusable and no independence is asserted.

This eliminates the prior bookkeeping-only rate-instantiation gap.  The
remaining strict-reference work is genuinely quantitative: derive the
polylogarithmic cutoff/rank/degree scale, prove the effective-dimension bound,
and connect the resulting covariance condition to the positive finite-width
reference margin and stopped-dynamics certificate.  This new source-only
module has 89 lines; the current strict-reference batch is 35 modules and
**4,273** lines.  Static hygiene only has run: no Lean/Lake compiler, LSP, or
axiom audit has been invoked, and any future checkpoint must verify these
edited modules and their direct imports before a commit.

### Implemented next: strict-reference split-scale ledger

`InitializationPostKickStrictReferenceGoodEventScaleSplit.lean` removes the
last duplicated scale premise from the common-shell probability theorem.  It
uses the existing split-budget algebra to derive the required
Hilbert--Schmidt scale from four visible schedule bounds: Taylor tolerance,
cutoff, rank, and direct-Taylor degree.  The resulting good-event theorem has
the same three-charge probability lower bound and no raw `rho` or aggregate
scale hypothesis.

This is the economical stopping point for the tail ledger: the outstanding
work is to prove those four schedule inequalities from the manuscript's
chosen parameters, not to add another event split.  The strict-reference
batch is now 36 modules and **4,334** source lines.  This remains
implementation-only work; verification is still intentionally limited to a
future targeted pass over edited files and their direct imports.

### Implemented next: paired strict-reference certificate

`InitializationPostKickStrictReferenceCertificate.lean` packages the two
outputs required by the downstream conditional-Gaussian argument: the literal
frozen-high strict-reference condition and a lower real probability for its
same shell.  Its general-`delta` constructor internalizes the full-entry,
source-output, and strict-complement charges, together with every pointwise
shell bound supplied by the event.  It deliberately leaves visible only the
uniform effective-dimension estimate and the strict-complement scale bound;
neither is inferred from finite-dimensionality alone.

The strict-reference batch is now 37 modules and **4,429** source lines.  All
new material remains source-only and unverified under the implementation-first
instruction; no commit is eligible before a targeted Lean check of changed
files and direct imports.

### Implemented next: shared-quantile full-entry Gaussian calibration

`InitializationFullEntryGaussianBudgetCalibration.lean` closes the finite
coordinate-union part of the full-entry probability ledger economically.  It
counts the exact charged scalar Gaussian tails, gives every trainable tail and
every outer-weight tail the same `delta / count` share, and proves that the
literal `fullEntryGaussianFailureBudget` is at most `delta`.  Consequently
the actual `fullEntryEvent` has real probability at least `1 - delta` at the
named square-root-log thresholds.

This is deliberately only a finite Gaussian calibration.  It removes no
deterministic envelope requirement: the selected thresholds still must be
shown compatible with the post-kick covariance margin and stopped-dynamics
estimates.  The subsequent zero-cutoff specialization also makes a separate
strict cutoff/rank scale unnecessary.  The new module has 143 source lines.
Static hygiene has passed; Lean/Lake/LSP verification, axiom auditing,
commits, and publication remain deferred until the requested targeted
verification phase.

### Implemented next: zero-cutoff logarithmic strict-reference certificate

The tail ledger no longer needs a separate rank-degree calibration.  The
new modules make the following economical, literal specialization:

* `InitializationGeneralDeltaStrictComplementGlobalTailZeroCutoff.lean`
  observes that `tau = 0` makes the strict-complement Hilbert--Schmidt scale
  exactly the Taylor tolerance, removing cutoff, rank, degree, and exponent
  premises from that tail calculation.
* `InitializationPostKickStrictReferenceCertificateZeroCutoff.lean` carries
  the same specialization through the normalized strict-reference certificate.
* `InitializationPostKickStrictReferenceGoodEventSharedQuantile.lean` and
  `InitializationPostKickStrictReferenceCertificateSharedQuantile.lean`
  replace the expanded full-entry union charge by the named shared quantile.
* `InitializationPostKickStrictReferenceCertificateLogarithmic.lean` chooses
  all finite tail budgets as the same inverse logarithmic quantity and the
  Taylor tolerance as an inverse log power.  Thus the final strict-reference
  certificate has no rank, degree, cutoff, raw HS-scale, or
  effective-dimension premise.

This is a structural simplification, not a proof of the paper theorem.  A
zero cutoff remains valid in the existing finite-split interface, but it does
not establish the essential target-aligned positive reference covariance
margin.  That margin must control the actual post-kick residual, and the
resulting entry PL field must then be propagated through a stopped path.

### Implemented next: target-local post-kick covariance-to-PL bridge

`InitializationPostKickStrictReferenceCovarianceMargin.lean` defines the
literal sample-level finite-source reference covariance selected by a
strict-reference certificate.  It applies the existing operator-norm
perturbation lemma at one vector and then the output-covariance PL bridge.
Consequently, on the certificate shell, a lower reference quadratic margin
only at the exact post-kick residual yields the concrete first-kick
population-gradient PL inequality with coefficient
`2 * (margin - covarianceError)`.

This avoids the incorrect stronger demand for coercivity over all ambient
`L²`; a finite-rank reference cannot provide that.  The remaining analytic
obligation is now explicit: construct a positive, high-probability,
target-aligned reference margin for this literal frozen-high candidate, and
then establish a ballwise/stopped-path version for later iterates.  The seven
new modules in this extension comprise **574** source lines; relative to the
43-module, 4,773-line strict-reference batch, the support now totals **50
modules and 5,347 source lines**.  Static hygiene only has run.  Lean/Lake
verification, axiom auditing, commits, and pushes remain intentionally
deferred until the requested targeted verification phase.

### Implemented next: literal post-kick ridge transfer

The preceding covariance-margin route is not the manuscript's target-control
mechanism.  The manuscript instead bounds a target ridge resolvent and then
uses it in its low-residual filter estimate.  Two source-only modules now
expose the exact finite-rank part of that route at the literal post-first-kick
network:

* `InitializationPostKickActualFeatureMap.lean` gives the actual post-kick
  output covariance its normalized Euclidean source map, proves the exact
  covariance identity, and reuses the standard positive-ridge inverse and
  Woodbury formulas.
* `InitializationPostKickStrictReferenceRidgeTransfer.lean` uses the existing
  real-Hilbert inverse-order theorem to transfer the half-ridge resolvent of
  the selected frozen-high reference map to the actual post-kick covariance
  whenever the certificate's covariance error is at most `mu / 2`.  A literal
  reconstruction `v = C_ref h + remainder` then gives the concrete actual
  ridge-energy bound by the existing finite-rank parametrix lemma.

This closes only deterministic operator plumbing; it does not introduce a
new analytic assumption.  The genuine next theorem is a uniform frozen-high
post-kick target parametrix/reconstruction on `span {1, g}`, together with
the shell geometry and empirical-to-population covariance comparison that
prove its hypotheses.  The manuscript's compact low-spectral filter has not
yet been formalized; an economical rational-ridge-filter alternative is being
examined separately and must still be shown compatible with stopped dynamics.
These two modules add **246** Lean source lines.  Static hygiene only has
run: Lean/Lake/LSP verification, axiom auditing, commits, and pushes remain
deferred until the requested targeted verification phase.

### Implemented next: rational ridge filter and compactified post-kick chord

Two economical deterministic bridges now replace two former structural
interfaces without treating either as an analytic conclusion.

* `PositiveRidgeLowFilter.lean` proves, for every positive self-adjoint
  operator, that the rational low filter `mu * (K + mu I)^(-1)` has norm
  controlled by its ridge quadratic form and that its complement has a
  `mu`-scale energy lower bound.  A relative low-filter bound consequently
  gives a relative high-pass energy bound.
* `PositiveRidgeFiniteRankBridge.lean` identifies this filter with the exact
  finite-source covariance resolvent already used by the literal post-kick
  network.  Hence the preceding abstract inequalities apply without an
  infinite-dimensional eigenbasis or a new functional-calculus assumption.
* `InitializationPostKickStrictReferenceRationalFilter.lean` composes the
  strict-reference reconstruction transfer with that finite-rank filter.  It
  yields a literal first-kick output-covariance PL inequality from a relative
  rational-low-filter estimate at the actual post-kick residual.
* `InitializationCompactifiedPostKickHiddenCurve.lean` supplies the missing
  exact compactified identity
  `Delta Theta_post = Delta Theta_initial + Delta D`, including the diagonal
  derivative branch, and then rewrites `Delta D` by the existing score chart.

The rational filter is an economical alternative to the manuscript's compact
spectral selector, not a silent replacement of its stopped-path argument:
its propagation and compatibility with the later trajectory still require a
proof.  Likewise, the compactified identity is only the prerequisite for the
actual frozen-high `H10/C8` comparison and the uniform compactified score
lower bound needed to establish the shell.  The six source-only modules in
this ridge/compactified extension total **902** lines.  Static hygiene has
passed; Lean/Lake/LSP verification, axiom auditing, commits, and pushes remain
deferred until the requested targeted verification phase.

### Implemented next: compactified score-to-hidden-chord energy bridge

`InitializationPostKickCompactifiedScoreEnergy.lean` now makes the exact
first-kick geometry usable at the finite-row norm level.  It packages the
compactified hidden chord as a Euclidean vector and proves, for the literal
simultaneous update,
\[
 \Delta\Theta_1=\Delta\Theta_0-\sqrt r\,\Lambda Z_q.
\]
It also proves the exact norm identity for the chord displacement and the
triangle-inequality lower transfer from the compactified score norm to the
post-kick chord norm, paying only the initialized-chord norm.  This closes
the deterministic score-to-shell-geometric bridge for the `C^0` compactified
chord; it neither supplies the required uniform score lower bound nor the
`H^{10}/C^8` control needed for the full shell.

The new source-only module is **124** Lean lines.  It is deliberately separate
from the analytic frozen-high comparison: that remaining comparison must
control the actual-minus-reference compactified score in derivatives through
order eight, not merely restate a pointwise covariance condition.  Static
hygiene only has run; Lean/Lake/LSP verification, axiom auditing, commits, and
pushes remain deferred until the requested targeted verification phase.

The adjacent source-only module
`InitializationCompactifiedScoreComplementBridge.lean` adds **94** lines of
the exact actual-versus-frozen-high score algebra.  For a literal amplitude
split `a_high + a_complement`, it identifies their compactified-score
difference with the complement's compactified source-linear response plus the
difference of the two displayed quadratic remainders.  Its Euclidean-row form
composes directly with the score-to-hidden-chord bridge.  Hence the next
quantitative theorem has a sharply delimited target: an `H^{10}` bound for
those two terms after the strict projection.  The existing strict-complement
Hilbert--Schmidt tail is relevant to its linear term but does not by itself
bound this nonlinear compactified score expression.

`InitializationCompactifiedNonlinearScoreDecomposition.lean` adds a further
**188** lines that identify the compactified quadratic remainder with the
genuine divided-difference chart of the point quadratic remainder, including
the diagonal derivative-kernel branch.  Thus the full physical point-score
divided difference is now exactly a compactified source-linear term plus that
literal nonlinear chart.  This rules out an invalid off-diagonal-only shortcut
at the diagonal, but it does not supply the uniform derivative estimates.

Together, this compactified score/chord extension is **406** source lines
after the preceding 902-line ridge/compactified batch.  All of it remains
source-only pending the requested targeted verification phase.

`InitializationCompactifiedQuadraticRemainderDifferenceBound.lean` adds
**137** source lines of complement-sensitive nonlinear control.  It expands
the quadratic remainder difference into its three exact bilinear terms and
bounds each by an unweighted first-block `ell¹` norm times a weighted
second-block `ell¹` norm.  In particular, this error now vanishes exactly
when the strict complement vanishes; the older whole-remainder estimate did
not record that fact.  This is the required `C^0` nonlinear input to the
frozen-high comparison.  The genuinely remaining analytic work is its
uniform derivative-through-order-eight analogue (or an economically stronger
`H^{10}` estimate) compatible with the strict-complement source tail.

The compactified-score/chord work introduced in this pass totals **543**
source lines.  It is still source-only: no Lean/Lake/LSP check, axiom audit,
commit, or push has been performed under the implementation-first instruction.

### Implemented next: literal smooth representative for the finite compression

`InitializationShiftedLegendreSmoothRepresentative.lean` resolves a precise
typing obstruction in the genuine `H^10/C^8` route.  The literal
shifted-Legendre compression was an orthogonal projection into a finite
normalized-`L^2` Hilbert subspace.  An arbitrary `L^2` element has no
pointwise value or derivative, so a later Sobolev or derivative comparison
could not legitimately be stated directly for that projected field.

The new module defines the normalized `L^2` representative selected by a
componentwise `C^{10}` function, proves that the concrete shifted-Legendre
generators have precisely their existing polynomial representatives, and
shows closure under Hilbert-field addition and scalar multiplication.  A
literal `Submodule.span_induction` then proves that **every** element of the
existing finite shifted-Legendre Hilbert subspace has a componentwise
`C^{10}` representative.  In particular, the actual
`initialShiftedLegendreL2HilbertCompression` and its standardized Euclidean
form used by the literal singular-value split now have such representatives;
this is not a replacement projection and introduces no analytic hypothesis.

This makes the next estimate well-posed: bound the finite projection's
representative in `H^{10}` (or directly in derivatives through order eight)
from its finite coefficients, then combine it with the already explicit
strict-complement Taylor tail.  It does **not** prove the required finite
coefficient estimate, an `H^{10} -> C^8` embedding, a covariance margin, or
the stopped-path transport.

the active implementation-first instruction no Lean/Lake/LSP check, axiom
audit, commit, or push has been performed.

### Implemented next: scale-stable compactified quadratic complement bound

The preceding `ell¹` expansion was exact but not economical: its coefficient
envelope can lose a width factor even when the actual source fields are small
in `L²`.  `InitializationCompactifiedQuadraticRemainderL2Bound.lean` now
uses the existing output/hidden-response `L²` source components directly.
It represents the compactified quadratic remainder as their kernel-weighted
product, expands the high-plus-complement difference into its three exact
products, and applies the unit compactified-kernel bound and Cauchy--Schwarz.

Consequently a high-field bound `H` and strict-complement bound `E` give the
sharp deterministic nonlinear estimate `E * (2 * H + E)`.  Together with the
already proved source-linear estimate `D * E`, the full **pointwise**
compactified-score difference is bounded by
`E * (D + 2 * H + E)`, with no coefficient `ell¹` premise.  The two reusable
component estimates in `InitializationFirstKickScoreComplementDifference.lean`
are now public, avoiding a duplicate source-field argument.

This closes the artificial `C⁰` nonlinear-tail obstruction only.  It does
not give derivative-through-order-eight control, a finite chart margin, a
target-aligned post-kick covariance lower bound, a failure budget, or the
stopped-GD transport required by the main theorem.  The new module has
**357** source lines and remains unverified by design: only static hygiene
has run under the active implementation-first instruction.
The new module adds **162** source lines.  Static hygiene only has run; under
the active implementation-first instruction no Lean/Lake/LSP check, axiom
audit, commit, or push has been performed.

### Implemented next: smooth-core `H^10` additive algebra

`BoundedIntervalSobolev10Algebra.lean` supplies the exact missing algebra for
the project’s finite smooth-core jet: the `H^10` jet of a sum is the sum of
the two jets, and the corresponding `H^10` norm satisfies its literal
triangle inequality.  The proof reuses Mathlib’s iterated-derivative
additivity and `Lp` addition rather than treating the norm as an opaque
functional.

This is the coefficient-assembly step required after selecting the new smooth
representative of the finite Legendre projection: a finite polynomial
representative can now be estimated by adding its coefficientwise jets.  It
does not yet prove a numerical coefficient-to-`H^10` bound or the one-
dimensional `H^{10} -> C^8` inequality.  The latter remains a real, small
analytic lemma: choose an anchor inside the normalized interval, use FTC and
Hölder to control variation by the next derivative, and use the two adjacent
jet coordinates.  It is not available as a directly reusable Mathlib result.

The new module adds **86** source lines.  It is source-only and has only
static hygiene under the active implementation-first instruction; no
Lean/Lake/LSP check, axiom audit, commit, or push has been performed.

### Implemented next: literal finite coefficient synthesis for the actual compression

The `C^10` representative result alone was insufficient for a genuine finite
compression estimate: it established that a representative exists, but did
not expose the coefficient vector from which its `H^10` norm can be bounded.
The new source-only pair closes that finite-dimensional identification.

* `InitializationShiftedLegendreH10Synthesis.lean` defines the scalar
  shifted-Legendre synthesis and proves its exact `H^10` bound by the weighted
  coefficient `l^1` sum of the individual polynomial-test norms.  It reuses
  the new jet triangle inequality and the existing constant-multiple theorem.
* `InitializationShiftedLegendreCoordinateSynthesis.lean` proves, by literal
  span induction, that every component of the finite Hilbert subspace has
  explicit shifted-Legendre coefficients.  In particular, the actual
  standardized Euclidean compression has these coefficients, and each
  component satisfies the preceding exact coefficientwise `H^10` bound.

This is not an inverse-Legendre estimate: no bound yet relates the selected
coefficient `l^1` norm to the compression's `L^2` norm, the strict-complement
tail, or a source envelope.  Thus it makes the analytic target precise rather
than silently replacing it.  The two modules add **257** source lines; with
the smooth-core additive algebra, this is a **343**-line finite-jet/coefficient
assembly batch.  Static hygiene only has run under the active
implementation-first instruction; Lean/Lake/LSP verification, axiom audit,
commit, and push remain deferred.

### Parallel prerequisite work: exact compactified scores and conditional rows

`InitializationCompactifiedNonlinearScoreDecomposition.lean` identifies the
literal compactified point-score divided difference—including its derivative
value on the diagonal—with its source-linear term plus the exact quadratic
remainder chart.  This removes a representation mismatch in the point-score
route; it provides neither an `H10` bound nor a probability estimate.

`InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport.lean`
transports a uniform fiberwise row-Gram event through the exact conditional
law of the exposed outer-feature environment, including environment-dependent
events.  It is now consumed by the existing literal point-score determinant
tail.  The needed uniform fiber margin and the environment-complement charge
remain explicit, so this does not yet furnish the strict-reference determinant
charge used by the four-charge closure.

These parallel modules have **188** and **167** source lines.  They passed
scoped static hygiene only; Lean/Lake/LSP verification, axiom audit, commit,
and push remain deferred.

### Implemented next: `L²` compactified source-complement score bound

`InitializationCompactifiedScoreComplementL2Bound.lean` replaces one part of
the prospective `H^10/C^8` route with a smaller exact estimate.  On the
unit-frequency event, a compactified kernel section has absolute value at most
one.  Therefore its residual-weighted normalized-`L²` section has norm at
most the amplitude-free residual norm, and the source-linear response to the
actual strict complement is at most `D * E`, where `D` bounds that residual
and `E` bounds the literal complementary source field.

Combining this with the existing exact three-bilinear expansion yields a
uniform pointwise compactified-score comparison: the only remaining nonlinear
terms are the displayed high/complement and complement/complement weighted
coefficient `ell¹` products.  Thus an eventual complement estimate need not
first construct an inverse Legendre or generic Sobolev embedding just to
control the linear score error.  It must still control those nonlinear
coefficient products (or prove a genuinely stronger source norm bound), and
must then supply the target-aligned covariance margin and stopped-path
transport.

The new module adds **114** source lines.  Static hygiene only has run under
the active implementation-first instruction; Lean/Lake/LSP verification,
axiom audit, commit, and push remain deferred.

### Implemented next: smooth-core `H^10`-to-`C^8` embedding

`BoundedIntervalSobolev10Embedding.lean` formalizes the elementary analytic
sublemma on the smooth core: for every globally `C^10` scalar source field,
each derivative of order `0, …, 8` is bounded pointwise on `[-1,1]` by three
times its normalized bounded-interval `H^10` norm.  The proof uses a
probability-space `L¹ ≤ L²` estimate to choose a low-norm anchor point, then
the interval fundamental theorem of calculus and the successor derivative's
normalized `L²` norm to control variation.  This avoids a weak-Sobolev
completion construction and keeps the numerical constant explicit.

This removes a genuine smooth-core regularity sublemma, but it does **not**
turn the actual strict-complement source `L²` tail into an `H^10` field, nor
does it differentiate the actual compactified score through order eight.
Those remain the strict-tail analytic gap before this embedding can feed the
frozen-high covariance comparison.  The module adds **153** source lines.
Static hygiene only has run under the active implementation-first instruction;
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.
the active implementation-first instruction no Lean/Lake/LSP check, axiom
audit, commit, or push has been performed.

### Implemented next: direct-Taylor `H^10` operator route

`InitializationDirectTaylorH10Operator.lean` begins an economical alternate
route around the unformalized quantitative inverse-Legendre inequality.  It
defines the actual standardized direct Taylor map directly into the finite
Hilbert sum of smooth-core `H^10` jets, together with the literal
actual-minus-direct-Taylor remainder map in the same space.  At derivative
order zero, the latter is proved to be exactly the already-used source-minus-
direct-Taylor normalized-`L²` field operator, component by component.

Most importantly, the new operator's Hilbert--Schmidt quantity is identified
exactly with the existing direct-Taylor remainder `H^10` jet sum.  Thus the
existing Cauchy/Taylor certificate is now genuinely an `H^10` operator-tail
certificate rather than only a collection of scalar columns.  A future
strict high/small/null cutoff can therefore be formed for this direct Taylor
operator in its native `H^10` geometry; its small side has the required
Sobolev control without lifting an `L²` Legendre projection through an inverse
inequality.

This does not yet replace the current measurable cutoff: the direct-Taylor
operator still needs its finite-rank factorization, measurable Gram/cutoff,
conditional Gaussian split, and connection to the frozen-high covariance
comparison.  It removes the prior structural reason that those steps had to
wait for a quantitative inverse-Legendre estimate.  The new module adds
**247** source lines.  Static hygiene only has run under the active
implementation-first instruction; Lean/Lake/LSP verification, axiom audit,
commit, and push remain deferred.

### Implemented next: direct-Taylor `H^10` finite-rank factorization

`InitializationDirectTaylorH10FiniteRank.lean` now supplies the exact finite
rank factorization that the direct `H^10` operator route needed.  It sends an
affinely evaluated polynomial to its literal smooth-core jet, transports the
existing shifted-Legendre degree-span theorem through that map, and injects
the resulting scalar finite spaces into every output and hidden-response
component.  The direct Taylor field column is then identified exactly with
the sum of those component injections.

Consequently the existing standardized direct-Taylor `H^10` source map now
has a finite-subspace-valued version whose range has the explicit rank bound
`(r + 1) * (M + 1)`.  This is the same dimension budget used by the old
Legendre cutoff, but it is obtained in the native smooth-core geometry, so it
does not require an inverse-Legendre inequality to interpret the small side
in `H^10` or `C^8`.

The factorization is only deterministic algebra.  The next required bridge is
a measurable finite-coordinate Gram and spectral cutoff for this new
subspace, followed by the conditional Gaussian split and a covariance/margin
comparison with the frozen high field.  It does not itself prove a strict
tail event, a probability bound, or stopped-GD transport.  The module adds
**276** source lines and is deliberately source-only: static hygiene passed,
while Lean/Lake/LSP verification, axiom audit, commit, and push remain
deferred under the active implementation-first instruction.

### Implemented next: direct-Taylor `H^10` Euclidean Gram

`InitializationDirectTaylorH10EuclideanGram.lean` transports the newly
finite-codomain direct `H^10` compression to the standard Euclidean amplitude
domain and forms its literal `T†T` Gram operator.  The new Gram is symmetric
and positive, has the same kernel as the smooth-core compression, and its
quadratic form is exactly the squared smooth-core `H^10` norm.  Its range
retains the explicit `(r + 1) * (M + 1)` budget.

This is the precise finite Euclidean object on which the existing continuous
positive-part/finite-matrix-selector cutoff machinery can be reused.  The
remaining obstacle is now isolated to a measurable matrix representation of
this `H^10` Gram from the environment-dependent Taylor coefficients.  The
module now also records its exact standard-Euclidean matrix representation,
including Hermitian positivity and the rank budget after conversion back to a
matrix action.  Thus the continuous positive-part and finite-matrix-selector
cutoff API has a literal input object once that entrywise measurability bridge
is supplied.  No measurability claim, strict-cutoff event, conditional
Gaussian law, covariance margin, or dynamics transport is asserted.  It adds
**203** source lines and remains source-only: static hygiene passed;
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.

### Implemented next: measurable direct-Taylor `H^10` Gram coordinates

`InitializationDirectTaylorH10GramMeasurability.lean` supplies the previously
missing finite-coordinate bridge.  It expands the smooth-core jet of every
Taylor polynomial into its monomial jets, and expands each scalar direct-column
Gram entry into a finite real sum of products of boundary Taylor coefficients
and fixed monomial-jet inner products.  The project already proves those
boundary coefficients measurable in the non-amplitude environment.

The module then identifies the standard-basis matrix entry of the literal
`H^10` `T†T` Gram with the finite sum over output/hidden components of those
scalar entries.  It therefore gives an entrywise and matrix-valued
measurability theorem for the actual direct-Taylor `H^10` Euclidean Gram.  No
measurable structure is imposed on the infinite ambient jet field; only its
fixed finite monomial inner products occur in the measurable formula.

This removes the finite-coordinate measurability obstacle to applying the
existing continuous positive-part and finite-matrix-selector cutoff machinery
to the native `H^10` Gram.  Still absent are that specialized cutoff's
deterministic estimates, its conditional Gaussian split, the comparison with
the frozen-high covariance margin, and stopped-GD transport.  The module adds
**261** source lines.  It is source-only: static hygiene passed, while
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.

### Implemented next: measurable native-`H^10` strict cutoff

`InitializationDirectTaylorH10SpectralCutoff.lean` applies the existing
continuous positive-part construction to the now-measurable direct-Taylor
`H^10` Gram matrix.  It uses the matrix hinge
`(G - a I + |G - a I|) / 2` and the project's finite Gram selector, producing
a measurable Euclidean orthogonal projection onto its range at every rank.

At threshold `tau^2`, the module defines measurable strict-high and
complement matrices.  Their images sum to the amplitude and are orthogonal;
the equality eigenspace is deliberately retained in the complement.  Thus no
measurable eigenspace basis and no random spectral-gap event are required for
the Gaussian split to be formulated.

The module now also transfers the positive-part order identities into the
literal direct `H^10` compression: the strict-high image has the threshold
lower bound and the complementary image has the weak `≤ tau` upper bound.
For nonnegative `tau`, the latter is also exposed as an ordinary norm
contraction, so downstream tail estimates need not repeatedly convert squared
bounds. These are the deterministic estimates needed to use the same split in
the smooth-core tail route. Its conditional Gaussian interface is now recorded
below; the next substantive gap is the frozen-high covariance comparison. The
module adds **388** source lines and is intentionally source-only: static
hygiene passed, while Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred.

### Implemented next: native-`H^10` strict-split conditional complement law

`InitializationDirectTaylorH10StrictGaussianConditional.lean` gives the
conditional-probability interface for the measurable direct-Taylor `H^10`
strict cutoff.  Conditional on the non-amplitude environment, it constructs
the joint strict-high/complement Gaussian pair kernel.  Each fiber is exactly
the pushforward of the standardized-amplitude law by the corresponding fixed
orthogonal pair, and the two fiber coordinates are independent.

Consequently, the module derives the complement's `HasCondDistrib` given the
non-amplitude environment together with the strict-high amplitude.  This is
the filtration needed by a later conditional tail estimate; it does not assert
that tail bound, a post-kick covariance margin, a width/failure ledger, or any
stopped-GD transport.  It adds **342** source lines and is source-only: static
hygiene passed, while Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred.

### Implemented next: pointwise `C^8` direct-Taylor remainder envelope

`InitializationDirectTaylorH10PointwiseTail.lean` connects the existing
native smooth-core Taylor-remainder certificate to the already formalized
local `H^10 -> C^8` embedding. For each standardized output or hidden-response
column, every derivative of order `0, ..., 8` at a point of the source
interval is at most three times its `H^10` remainder-jet norm. The same
estimate is then assembled over all component/column pairs into a finite
Hilbert--Schmidt pointwise derivative envelope. A Cauchy--Schwarz step also
controls each amplitude-weighted remainder synthesis by the exact amplitude
energy times that envelope.

This is a genuine pointwise consequence of the direct analytic tail, but it
is deliberately before the native strict-complement projection is applied.
It therefore does not prove an actual complement `C^8` tail, derivative
bounds for the compactified score, the frozen-high covariance margin, or
stopped-GD transport. It adds **203**
source lines and is source-only: static hygiene passed, while Lean/Lake/LSP
verification, axiom audit, commit, and push remain deferred.

### Implemented next: pointwise native-`H^10` strict-complement contraction

`InitializationDirectTaylorH10PointwiseCompression.lean` identifies the
literal finite Taylor synthesis in every output/response component with the
corresponding coordinate of the native jet-valued direct-Taylor map. It uses
finite-sum jet algebra, not an inverse-Legendre estimate. Applying the
smooth-core embedding and the native cutoff contraction then gives a pointwise
derivative-through-order-eight bound of
`3 * tau * ||strictComplement xi||` for the direct Taylor part.

Together with the preceding direct-Taylor remainder envelope, this supplies
the two exact analytic pieces needed for a later triangle inequality on the
actual source complement. It does not yet make that triangle identification,
control the projected Gaussian norm at the required probability level, or
prove the compactified-score derivative/covariance/stopped-dynamics claims.
It adds **135** source lines and is source-only: static hygiene passed, while
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.

### Implemented next: literal actual-source strict-complement `C^8` split

`InitializationDirectTaylorH10ActualComplementC8.lean` defines the literal
standardized actual source synthesis and identifies it exactly as the sum of
the direct Taylor synthesis and its Taylor remainder.  On the native strict
complement, the preceding smooth-core contraction and remainder envelope now
give the resulting pointwise derivatives through order eight the explicit
bound
`(3 * tau + 3 * remainderH10HS) * ||Q xi||`.

This removes any ambiguity about which function is controlled: it is the
actual source field, not an auxiliary polynomial reconstruction.  The bound
is intentionally not yet a probability estimate, because its ambient
Euclidean `||Q xi||` factor is not rank-effective.  The next module replaces
that factor by a finite-rank Hilbert--Schmidt estimate before applying the
already constructed conditional complement law.  The module adds **127**
source lines and is source-only: static hygiene passed, while Lean/Lake/LSP
verification, axiom audit, commit, and push remain deferred.

### Implemented next: rank-effective direct-Taylor strict-complement mass

`InitializationDirectTaylorH10StrictComplementHilbertSchmidt.lean` applies
the existing generic finite-dimensional Hilbert--Schmidt reduction directly
to the native `H^10` cutoff contraction.  It proves that the strict-complement
direct-Taylor map has Hilbert--Schmidt norm at most
`tau * sqrt ((r + 1) * (M + 1))`, using the literal polynomial-jet output
rank rather than an ambient amplitude dimension.

This is the economic bridge from the deterministic strict cutoff to a
conditional Gaussian tail: the conditional-law module can now consume a
rank-effective operator norm certificate.  It does not yet combine the
Taylor-remainder operator with this direct part, establish a fiber-tail
probability, or prove the frozen-high covariance/margin and stopped-GD
claims.  The module adds **37** source lines and remains source-only: static
hygiene passed, while Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred.

### Implemented next: full direct-plus-remainder `H^10` complement mass

`InitializationDirectTaylorH10ActualComplementHilbertSchmidt.lean` puts the
direct polynomial and literal Taylor-remainder operators into one ambient
`H^10` jet field with the Euclidean amplitude domain. The remainder's
coordinate Hilbert--Schmidt norm is identified exactly with the existing
Taylor-remainder column sum. Because the strict complement is an orthogonal
contraction, the remainder mass cannot grow under complementing.

The resulting full-source estimate is
`tau * sqrt ((r + 1) * (M + 1)) + remainderH10HS`. It is the economic
replacement for a tail that would otherwise pay for the full amplitude
dimension. It remains deterministic; it does not itself convert the norm
bound into probability or prove a post-kick covariance margin. The module
adds **144** source lines and is source-only: targeted static hygiene passed,
while Lean/Lake/LSP verification, axiom audit, commit, and push remain
deferred.

### Implemented next: rank-effective conditional native-`H^10` tail

`InitializationDirectTaylorH10StrictComplementFiberMarkovTail.lean` packages
the direct-Taylor environment/high complement kernel and reuses the project's
existing Gaussian second-moment Markov theorem. Each environment/high fiber
now has the explicit conditional tail
`P(||sourceComplement|| >= radius) <= (1/3) *
(tau * sqrt ((r + 1) * (M + 1)) + remainderH10HS)^2 / radius^2`.

This is a genuine fiberwise probability bound whose scale is governed by the
finite polynomial rank plus the analytic remainder, rather than the ambient
amplitude norm. It has not yet been translated from its `H^10` field norm to
the exact compactified-score derivative event, calibrated against a frozen
high-field covariance margin, or transported through stopped gradient
dynamics. The module adds **168** source lines and is source-only: targeted
static hygiene passed, while Lean/Lake/LSP verification, axiom audit, commit,
and push remain deferred.

### Implemented next: exact actual-source `H^10` to `C^8` realization

`InitializationDirectTaylorH10ActualPointwiseTail.lean` proves that the full
direct-plus-remainder `H^10` operator is the literal `H^10` jet of each
actual source component. Consequently the local Sobolev embedding bounds any
derivative through order eight by three times the norm of that very field.
The statement is also specialized to the native strict complement, matching
the operator occurring in the conditional Markov estimate exactly.

This is the missing identification between the probabilistic `H^10` tail and
the actual source functions used by the score. It does not yet control the
nonlinear compactified-score map, furnish a covariance margin, or handle
stopped gradient dynamics. The module adds **117** source lines and is
source-only: targeted static hygiene passed, while Lean/Lake/LSP verification,
axiom audit, commit, and push remain deferred.

### Implemented next: actual-source conditional `C^8` fiber tail

`InitializationDirectTaylorH10ActualC8FiberTail.lean` applies the preceding
derivative-to-field inequality as an event inclusion. For every exposed
environment/high fiber, component, source point, and derivative order through
eight, it derives the explicit rank-effective Markov tail at field threshold
`radius / 3`.

This is the direct conditional analytic tail for the literal source field;
its remaining use requires a deterministic compactified-score perturbation
bound and a calibrated conversion into the frozen-high covariance/margin
event. The module adds **71** source lines and is source-only: targeted static
hygiene passed, while Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred.

### Implemented next: native-`H^10` compactified score-complement bridge

`InitializationDirectTaylorH10L2Bridge.lean` identifies the zeroth jet of
the full direct-plus-remainder native `H^10` field with the literal normalized
`L²` source field used by the compactified score. Rather than proving an
unneeded global comparison of the two field norms, it applies that identity
only at the postcomposition coordinate. The residual-weighted compactified
section is already bounded by the amplitude-free residual norm, so the
source-linear compactified score error is at most
`D * ||fullH10Complement||`.

Combining this with the pre-existing exact score expansion gives an immediate
full compactified-score comparison for a direct-Taylor complement: the linear
term is governed by the rank-effective conditional `H^10` tail, and the only
remaining terms are the three literal finite `ell¹` quadratic products. This
is the narrowest valid connection between the analytic tail and the true
nonlinear score; it neither claims that those quadratic terms are small nor
supplies the frozen-high covariance margin, a common failure ledger, or
stopped-GD transport.

The module additionally proves that extracting order zero from the finite
jet field is contractive for the full output/hidden-response Hilbert sum.
Thus the literal joint source `L²` norm is bounded by the same full native
`H^10` norm, with no component-count or width loss. The module now has
**249** source lines. Static hygiene only has run under the active
implementation-first instruction; Lean/Lake/LSP verification, axiom audit,
commit, and push remain deferred.

### Implemented next: conditional compactified-score tail at the source scale

`InitializationDirectTaylorH10SourceL2ScoreTail.lean` turns the new
order-zero contraction into a rank-effective conditional tail for the entire
literal source `L²` field. It then reuses the already present compactified
quadratic `L²` estimate, rather than paying the earlier coefficient `ell¹`
bound. For a frozen high Euclidean block whose literal source field has radius
`H`, every complement fiber obeys
`P(scoreError > E * (D + 2 * H + E)) <=
 (1/3) * (tau * sqrt((r+1)(M+1)) + remainderH10HS)^2 / E^2`.

This is a genuine conditional, nonlinear compactified-score perturbation
tail, not just an interface for a future comparison. Its scope is deliberately
limited: it is pointwise in the compactified chart and still presumes the
frozen-high source radius. Establishing that high event uniformly, turning
score control into a finite covariance margin, scheduling failures across
width and time, and transporting it along stopped GD remain open.

The new module has **156** source lines. Static hygiene only has run under the
active implementation-first instruction; Lean/Lake/LSP verification, axiom
audit, commit, and push remain deferred.

### Implemented next: measurable literal compactified-score pair event

`InitializationCompactifiedScoreMeasurability.lean` proves joint
measurability of the actual compactified first-kick score in the exposed
non-amplitude environment and physical amplitude. It uses the existing finite
linear-plus-quadratic coefficient expansion, whose coefficients were already
proved measurable, rather than attempting measurability directly through the
integral definition. The module also provides the measurable score functions
obtained after splitting a standardized Euclidean amplitude into a high and a
complementary physical block.

This is the precise measure-theoretic prerequisite for globalizing the
nonlinear fiber tail. It does not provide a high-probability event or any
covariance lower bound. The new module has **111** source lines and is
source-only: static hygiene passed, while Lean/Lake/LSP verification, axiom
audit, commit, and push remain deferred.

### Implemented next: global direct-Taylor compactified-score tail interface

`InitializationDirectTaylorH10CompactifiedScoreGlobalTail.lean` combines the
measurable literal score event with the direct-Taylor high/complement
conditional law. Given a measurable exposed condition that supplies both a
high-source radius `H` and residual radius `D`, plus a uniform bound for the
analytic Taylor remainder charge, it transports the nonlinear fiber tail to
the initialization law. The conclusion is exactly the condition-event
complement charge plus the rank-effective Markov charge.

The hypotheses are intentional: proving a common condition event with those
two radii and a uniform remainder bound is the remaining analytic calibration,
not something that follows from the tail transport alone. A frozen-high
covariance margin, a common width/failure schedule, and stopped-GD transport
still remain. The new module has **148** source lines and is source-only:
static hygiene passed; Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred.

### Implemented next: Cauchy calibration on the conditional environment

`InitializationDirectTaylorH10CauchyEnvelope.lean` pulls the existing
radius-seven full-hidden Cauchy event back along the canonical
zero-amplitude lift. This places the analytic certificate on exactly the
non-amplitude environment exposed by the direct-Taylor strict conditional
kernel. On that measurable event, it bounds the native remainder
Hilbert--Schmidt norm by the pre-existing finite Cauchy envelope and then by
its geometric-times-polynomial explicit form. It additionally promotes this
to a uniform conditional Markov charge.

`InitializationDirectTaylorH10CompactifiedScoreGlobalTail.lean` now consumes
that certificate directly: any measurable environment/high condition contained
in the pulled-back Cauchy event receives the nonlinear compactified-score
global tail with an explicit, environment-independent Cauchy charge. This
closes the remainder-envelope part of the analytic calibration without
inventing a new Cauchy argument. It does *not* bound the condition-event
failure probability, the strict-high source radius, or the residual radius;
those remain the genuine common-event and covariance/dynamics gaps.

The new Cauchy module has **150** source lines, and the global-tail module is
now **415** lines. These changes are source-only under the active
implementation-first instruction: static hygiene is pending after this update;
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.

### Implemented next: measurable residual and concrete common condition

`InitializationResidualOffsetL2Measurable.lean` writes the amplitude-free
initial residual as `outputBias * 1 - target` in normalized `L²`, for any
continuous target, and proves that its norm is measurable in the
non-amplitude environment. This is a small but essential measure-theoretic
step: it avoids assuming measurability of an arbitrary ambient `Lp` field.

The global compactified-score module now packages three constraints into a
single measurable exposed event: the pulled-back Cauchy certificate, the
literal strict-high source radius, and the literal residual-offset radius.
The tail theorem specializes directly to this event and leaves exactly its
complement measure plus the explicit Cauchy Markov charge. Thus the analytic
remainder and measurability portions of the common-condition interface are
complete at source level. Bounding that named complement measure uniformly,
converting the resulting score control into frozen covariance/margin control,
and the adaptive stopped-GD argument remain open.

`InitializationResidualOffsetL2Measurable.lean` now adds **109** source lines.
Static hygiene is pending after this update; Lean/Lake/LSP verification,
axiom audit, commit, and push remain deferred by the implementation-first
instruction.

### Implemented next: the residual ledger is a standard Gaussian tail

The residual-offset module now proves the economical deterministic cap
`||offset|| <= |outputBias| + ||target||_L2`. Consequently the complement of
the exposed residual-radius event at
`D = B + ||target||_L2` is bounded by the existing raw output-bias Gaussian
tail. This discharges the third of the three common-condition charges using a
pre-existing theorem, with no new concentration proof.

The two still-unquantified terms are therefore sharply isolated: the
pulled-back Cauchy-environment failure and the direct-Taylor strict-high source
radius failure. The latter needs a direct-high/source-tail comparison; the
former needs transfer of the calibrated raw Cauchy event to its environment
representative. Neither has been claimed here.

The edited modules have no `sorry`/`admit` markers and clean scoped whitespace;
the appended roadmap section is within the line-width convention. The Cauchy
adapter retains three unavoidable over-width references to pre-existing,
exceptionally long declaration names. Lean/Lake/LSP verification, axiom audit,
commit, and push remain deferred by the active implementation-first
instruction.

### Implemented next: explicit three-charge common-event ledger

The concrete common condition is now split by a finite union bound into three
separate named failure measures on the exposed environment/high law:

- the Cauchy-environment certificate fails;
- the strict-high literal source radius exceeds `H`;
- the amplitude-free residual-offset radius exceeds `D`.

The resulting global compactified-score tail is the sum of precisely those
three charges plus the explicit rank-effective conditional Cauchy charge. The
union ledger is intentionally qualitative at this stage: it avoids hiding the
remaining quantitative work behind an opaque common-event complement. The
next analytic milestone is to bound these three terms under one width/failure
schedule, then convert the literal compactified-score tolerance into the
frozen covariance margin required by the dynamics theorem.

This adds **97** source lines to the global-tail interface. Static hygiene is
pending after this documentation update; Lean/Lake/LSP verification, axiom
audit, commit, and push remain deferred by the implementation-first
instruction.

### Implemented next: calibrated direct strict-high source ledger

The direct-Taylor high-source failure now consumes the raw Cauchy calibration
directly. At a split source radius it is bounded by the ordinary full-source
tail, the raw radius-seven Cauchy-good-event failure, and the explicit
rank-effective complement Markov charge. This removes the last exposed
environment probability term from that high-source ledger.

The result is still a first-kick source-tail statement, not a covariance
margin: the existing deterministic covariance installation applies once a
compatible strict-reference shell and effective-dimension input are supplied.
The score-global-tail module has **639** source lines. Static hygiene only;
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.

### Implemented next: direct-Taylor strict-complement source globalization

`InitializationDirectTaylorH10StrictComplementSourceGlobalTail.lean` now
globalizes the literal direct-Taylor strict-complement source `L²` tail on the
same exposed environment/high conditional law used by the compactified score.
It reuses the generic pair-event conditional-distribution transport and the
already formalized Cauchy remainder envelope. Its precise conclusion is

`P(complement source > R) <= P_map(Cauchy environment fails) + CauchyMarkov(R)`.

No new Gaussian moment or analytic Cauchy estimate is introduced. The module
then combines this with the exact high-plus-complement source decomposition.
Thus, at `H = H_full + H_complement`, the direct strict-high source failure is
bounded by three visible terms: the existing full-source tail, the pulled-back
Cauchy-environment failure, and the direct-complement Cauchy Markov charge.

The compactified-score tail interface consumes that corollary directly. The
high-source component of its common-condition complement is no longer a bare
unquantified strict-cutoff event. What remains genuinely open is transfer of
the calibrated *raw* Cauchy event to the canonical zero-amplitude environment
representative, selection of the shared width/failure schedule, conversion of
the score tolerance to the frozen covariance margin, and adaptive stopped-GD
transport. The new globalization module has **168** source lines and the
score-global-tail module now has **523** lines. Only static hygiene has run:
these two files have no `sorry`/`admit`, no over-width lines, and a clean scoped
whitespace diff. Lean/Lake/LSP verification, axiom audit, commit, and push
remain deferred by the active implementation-first instruction.

### Implemented next: raw Cauchy calibration to the conditional environment

`InitializationCauchyEnvironmentInvariance.lean` proves the missing
amplitude-invariance chain for the radius-seven raw Cauchy event.  It descends
through the finite hidden mesh event, hidden-bias and row-energy tails,
outer-row lattice tails, outer-weight cap, and uniform fixed support.  Each
component uses only non-amplitude coordinates.  Therefore a raw Cauchy-good
sample remains good after canonical zero-amplitude lifting of its exposed
environment.

The compactified-score global-tail module now turns that deterministic fact
into the exact probability bridge

`P_map(Cauchy environment fails) <= P(raw Cauchy good event fails)`.

It also converts any existing real lower bound `1 - b <= P(raw good)` into
the ENNReal charge `P_map(Cauchy environment fails) <= ofReal b`.  The
pre-existing explicit Cauchy lower-bound ledger can therefore feed the
conditional score and source-tail interfaces without an additional
independence or concentration argument.

This closes the raw-to-environment calibration gap at source level.  The
remaining main gaps are now the frozen covariance/margin conversion, a
compatible common width/failure schedule, and adaptive stopped-GD transport;
all remain separate from the finite first-kick tail ledger.  The invariance
module has **277** source lines and the score-global-tail module now has
**588** lines. Scoped static checks found no `sorry`/`admit`, no new
over-width lines, and no whitespace errors. Lean/Lake/LSP verification, axiom
audit, commit, and push remain deferred by the implementation-first
instruction.

### Implemented next: calibrated direct-Taylor conditional Cauchy charge

`InitializationDirectTaylorH10CauchyEnvironmentTailCalibration.lean` now
instantiates the generic raw-to-environment transport with the existing
radius-seven finite Cauchy ledger.  Under its already named finite mesh,
hidden-energy, bias, output-row, and outer-weight budget inequalities, the
exposed direct-Taylor Cauchy condition fails with the concrete charge
`ofReal (2 * delta)`.

The same module first discharges the literal direct-Taylor strict-complement
source tail with `ofReal (2 * delta)` plus the explicit Cauchy Markov term.
The strict-high statement is then only the pre-existing deterministic
high-plus-complement split: at a split radius it is bounded by the ordinary
source-output tail, `ofReal (2 * delta)`, and that Markov term.  This removes
the opaque raw-event and exposed-environment failure terms without repeating
their transport proof.

This is an economical finite-probability assembly, not the missing analytic
tail theorem: a common width/failure schedule must still make the displayed
Markov term small, and the resulting compactified-score tolerance still
needs conversion into the frozen covariance/target margin.  The new module
has **239** source lines.  Scoped static checks found no `sorry`/`admit`, no
trailing whitespace, and a clean diff; one line exceeds 100 characters only
because the imported, pre-existing calibrated Cauchy theorem's identifier is
itself 110 characters.  Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred by the implementation-first instruction.

### Implemented next: common-event first-kick PL handoff

`InitializationPostKickStrictReferenceDeterminantTargetResidual.lean` turns
the common-event actual covariance margin into the literal first-kick
population-gradient PL inequality.  The proof uses only the target-space
margin, contraction/self-adjointness of the post-kick output covariance, and
the exact nearby-vector estimate.  Its explicit coefficient is the common
margin multiplied by `(1 - epsilon)^2`, minus `2 * epsilon` for a relative
target-projection defect `epsilon` at the post-kick residual.

This closes the deterministic first-kick PL handoff for the strict-reference
route.  It deliberately retains the relative post-kick target-projection
bound as an input: proving that bound, transporting it over the stopped
trajectory, calibrating the margin and all failure charges on one width
schedule, and assembling the horizon remain required for the unconditional
main theorem.  The module has **176** source lines and has only undergone
scoped static hygiene; Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred by the implementation-first instruction.

### Implemented next: literal frozen-high target determinant certificate

`InitializationPostKickStrictReferenceCandidateTargetGram.lean` now gives the
strict frozen-high candidate its concrete two-coordinate target Gram: the
Gram of the candidate feature-map adjoint on the centered basis of
`span {1, g}`.  Its quadratic form is proved equal to the literal frozen-high
post-kick covariance form.  The existing normalized-output-feature contraction
then discharges the Gram trace bound by
`1 + ||g - mean(g)||_L2^2`, so a single supplied lower bound for this Gram
determinant yields an explicit target-subspace covariance margin.

Finally, the already formalized actual-versus-frozen-high covariance
comparison transfers that margin to the literal post-kick covariance, losing
only its displayed operator-norm error.  Thus the target-side strict-reference
gap is no longer an unspecified parametrix: it is one uniform lower-tail
estimate for this named finite determinant (or an equivalent reconstruction).
The determinant lower tail itself, target-relative residual control, the
shared width/failure schedule, and stopped-GD transport remain open.  The new
module has **253** source lines and passes source-only static hygiene (no
`sorry`/`admit`, no trailing whitespace or over-width lines, clean scoped
diff).  Lean/Lake/LSP verification, axiom audit, commit, and push remain
deferred by the active implementation-first instruction.

### Implemented next: Borel frozen-high target-margin event

`InitializationPostKickStrictReferenceCandidateTargetGramMeasurability.lean`
uses the already proved `L²` continuity of every fixed-source candidate field
to prove continuity of its finite Euclidean adjoint coordinates.  Therefore
the complete frozen-high candidate target Gram and its determinant are Borel
in the full exposed pair `(environment, strict-high amplitude)`.  The module
defines both this determinant lower event and its literal pullback to the
initialization coordinates; both are measurable.

This makes the target-margin condition eligible for the same finite
probability intersection as the strict-reference source tails.  It does not
estimate the event's probability or establish a positive uniform determinant
threshold.  The new module has **130** source lines; scoped static hygiene
passes with no `sorry`/`admit`, trailing whitespace, or over-width lines.
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred by
the active implementation-first instruction.

### Implemented next: candidate-determinant target-residual PL handoff

`InitializationPostKickStrictReferenceCandidateTargetResidual.lean` extends
the literal candidate-determinant margin from `span {1, g}` to an arbitrary
post-kick residual with a relative target-projection defect.  The exact loss
is the deterministic factor
```text
(candidateMargin) * (1 - epsilon)^2 - 2 * epsilon.
```
It then feeds this covariance energy lower bound into the existing normalized
covariance-to-gradient calculation, producing a literal first-kick
population-gradient PL inequality.  This is the missing deterministic handoff
between the new frozen-high determinant certificate and the descent layer.

It deliberately does not prove that the post-kick residual has the required
relative target projection, nor that this condition persists under stopped
GD.  Those adaptive residual and moving-covariance estimates, together with
the determinant lower-tail probability and common scale schedule, remain the
substantive open portions.  The module has **182** source lines and passes
source-only static hygiene with no `sorry`/`admit`, trailing whitespace, or
over-width lines.  Lean/Lake/LSP verification, axiom audit, commit, and push
remain deferred by the active implementation-first instruction.

### Implemented next: eventual diagonal Cauchy raw-PL probability ledger

`InitializationCauchyDiagonalRawPLProbabilityEventually.lean` preserves the
all-sufficiently-large-width quantifier already available in the diagonal
relative-band mesh selector.  Positive centered target energy now chooses one
fixed triple of Cauchy/reference tolerances and, for every sufficiently large
diagonal width, supplies the literal initialized raw-PL event with the exact
lower bound assembled from the full-entry, trigonometric residual-shell,
amplitude, Cauchy row-energy, and relative-band reference charges.

Previously the corresponding source theorem selected one arbitrarily large
width, even though its input data were eventual.  This removes that quantifier
loss.  It does **not** prove that the displayed combined charge is
inverse-logarithmic under the manuscript hyperparameters, and it does not
transport the initial PL event along the stopped trajectory.  Those remain
the essential schedule and dynamics gaps before the unconditional main
theorem.

The new module has **141** source lines.  Only scoped static hygiene has run:
there are no `sorry`/`admit` occurrences, no trailing whitespace, and a clean
scoped diff.  Four long lines are unavoidable project declaration names or
their applications.  Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred by the active implementation-first instruction.

### Implemented next: zero-step anchor for the strict frozen-high target Gram

`InitializationPostKickStrictReferenceCandidateZeroStep.lean` removes a
spurious conditional determinant problem at the base of the strict-reference
route.  It first extends the candidate target-Gram/covariance identity from
the diagonal to every matrix entry.  At learning rate zero, it then proves the
entire frozen-high candidate covariance equals the initialized output-source
covariance of the exposed non-amplitude environment.  Consequently the
candidate's `2 x 2` target Gram equals the pre-existing literal initialized
target Gram at that environment's canonical zero-amplitude lift, independently
of the exposed high amplitude.

This is the economical correct anchor for a determinant lower tail: existing
initialized target-Gram concentration can now be reused at zero step rather
than reproved conditionally on the high field.  It is not yet a first-kick
lower-tail theorem: a quantitative perturbation from this zero-step anchor to
the nonzero manuscript kick, synchronized with the strict high/complement
event, remains necessary.  The new module has **127** source lines.  Only
scoped static hygiene has run; Lean/Lake/LSP verification, axiom audit,
commit, and push remain deferred by the implementation-first instruction.

### Implemented next: zero-step to first-kick frozen-high margin transport

`InitializationPostKickStrictReferenceCandidateKickTransport.lean` now
eliminates the need for a separate determinant lower tail for the nonzero
frozen-high candidate.  Its zero-amplitude score identity and the existing
four-term source-score bound show that a strict-high source radius `H` moves
each frozen-high hidden coordinate by at most
`sqrt(r) * |expansion| * 2 H (D + H)`, with `D` the existing residual-offset
radius.  This uses no coordinatewise amplitude cap.

The generic covariance perturbation then transports a determinant bound for
the initialized zero-step target Gram to a target-subspace lower covariance
form after the actual first kick, losing twice that explicit movement radius.
Thus the available initialized target-Gram concentration and strict-high
source tail now meet at a deterministic first-kick margin.  The remaining
strict-reference work is to synchronize their events and rates, combine this
frozen margin with the already available actual-versus-frozen comparison, and
establish the relative residual/stopped-GD part of the main theorem.  The new
module has **195** source lines.  Only scoped static hygiene has run; no
Lean/Lake/LSP verification, axiom audit, commit, or push has been performed.

### Implemented next: initialized determinant invariance and actual covariance assembly

`InitializationActualTargetGramNonAmplitudeInvariance.lean` proves that the
literal initialized target Gram factors through the non-amplitude environment.
Thus membership in the existing raw target-Gram determinant event is exactly
the determinant lower bound at the canonical lift needed by the zero-step
first-kick transport.  This closes a representation mismatch; it adds no new
concentration estimate.

`InitializationPostKickStrictActualCovarianceTransport.lean` combines that
transported determinant with the source-radius frozen-high margin and the
existing actual-versus-frozen covariance estimate.  On the stated determinant,
residual-offset, strict-high, strict-complement, and outer-row inputs, it
gives a lower form for the *actual* post-kick covariance on the target
subspace.  The loss is exactly the sum of the frozen-high motion and
actual/frozen comparison charges.

### Implemented next: one common strict-reference/determinant event

`InitializationPostKickStrictReferenceDeterminantGoodEvent.lean` packages the
existing strict source shell with the initialized target-Gram determinant
event.  On this event, full entry supplies the residual and outer-row bounds,
the existing high/complement decomposition supplies the strict-high source
radius, and the assembled theorem yields the literal actual first-kick
target-subspace covariance margin.  Its probability lower bound is the direct
two-event union bound: strict-shell failure plus determinant-event failure;
no independence or new analytic tail is assumed.

These three modules add **238** Lean source lines (58, 72, and 108).  They
remove the formerly separate frozen-candidate determinant-tail and
actual/frozen synchronization tasks at the deterministic and finite-union
levels.  Still required for the unconditional main theorem are a common
quantitative width/rate choice that makes this margin positive, a relative
target-projection estimate at the post-kick residual and its stopped-GD
transport, and the final trajectory/horizon assembly.  Only static hygiene
has run on these files; Lean/Lake/LSP verification, axiom audit, commit, and
push remain deferred by the implementation-first instruction.

### Implemented next: concrete common-event determinant probability

`InitializationPostKickStrictReferenceDeterminantProbability.lean` specializes
the common strict-shell/determinant union bound to the existing relative
Gaussian-chord determinant tail.  Positive centered target energy invokes the
already formalized near-identity two-row witness, so the deterministic
population-reference determinant is positive at every width `2 + m` and rank
`1 + s`; no new positivity or Fourier witness hypothesis remains.  The
resulting common-event failure charge is exactly the strict-shell charge plus
the explicit four-entry Hoeffding and Gaussian-chord reference charges.

This synchronizes the determinant probability with the strict-reference shell
at the finite-union level.  It does not show that the resulting determinant
floor, after its entrywise loss and first-kick motion losses, is positive on a
single inverse-logarithmic schedule; nor does it establish the post-entry
adaptive trajectory tail.  The new module has **80** source lines and has
only undergone scoped static hygiene.  Lean/Lake/LSP verification, axiom
audit, commit, and push remain deferred by the implementation-first
instruction.

### Implemented next: literal first-kick entry translation

`InitializationPostKickStrictReferenceDeterminantEntry.lean` names the exact
common-event covariance margin and the literal post-kick residual projection
condition.  It translates the assembled deterministic first-kick PL inequality
to time zero of `initializedMMNNPostEntryLoss` and
`initializedMMNNPostEntryGradientSq`.  In particular, any positive `nmu` no
larger than twice this margin times the width supplies the non-capture branch
of the actual initialized entry alternative, with no informal reindexing from
the first update to the post-entry run.  Its specialization chooses the
natural width-times-margin PL constant as soon as the margin is strictly
positive.

The file is intentionally a bridge, not a claim that its premises have been
established: positivity of the common-event margin and the relative residual
projection condition remain the quantitative first-kick gaps.  The strictly
later adaptive PL/descent tail is also still independent work.  The new module
has **128** source lines and has only undergone scoped static hygiene; Lean,
Lake, LSP, axiom audit, commit, and push remain deferred.

### Implemented next: synchronized event to the actual entry-tail endpoint

`InitializationPostKickStrictReferenceDeterminantEntryCertificate.lean`
packages the common strict-reference/determinant event, its probability lower
bound, the positive first-kick margin, and the literal residual condition as
an `InitializedMMNNEntryTailCertificate`.  Its conclusion is the exact
paper-horizon first-hitting probability theorem for the initialized run with
the width-scaled first-kick margin as `nmu`.

This is endpoint wiring only: its remaining `ScheduledTrajectoryTailConditions`
argument is deliberately quantified for every sample on the common event, so
the adaptive stopped-GD tail has not been replaced by an interface claim.  The
module has **102** source lines and has only undergone scoped static hygiene;
Lean, Lake, LSP, axiom audit, commit, and push remain deferred.

### Implemented next: lower-shell transport to the literal first-kick residual

`InitializationPostKickRelativeTargetResidualTransport.lean` derives the
relative target-projection condition used by the strict-reference first-kick
certificate from an initial lower-shell projection condition.  It applies the
existing full-entry residual movement estimate at the actual post-entry time
zero, so the `simultaneousStep` residual and the initialized-run residual are
identified exactly rather than by an informal first-step argument.

The required initial lower shell, initial projection ratio, and scalar
movement/floor comparison remain explicit hypotheses.  This is therefore a
deterministic transport of the residual premise, not its missing probabilistic
or adaptive proof.  The module has **61** source lines and has only undergone
scoped static hygiene; Lean, Lake, LSP, axiom audit, commit, and push remain
deferred.

### Implemented next: direct-Taylor high shell discharges the first-kick residual premise

`InitializationPostKickDirectTaylorHighResidual.lean` composes the existing
projected direct-Taylor high-shell implication with the new lower-shell
first-kick transport.  On that concrete high shell, the initial off-target
source estimate yields the initial relative residual condition, and the
explicit full-entry displacement then yields the literal post-kick condition
required by the strict-reference determinant entry theorem.

The same module now composes that event with the strict-reference determinant
event itself: whenever the common covariance margin is positive, it yields
the exact initialized post-entry time-zero PL inequality with no separate
relative-residual premise.

The deterministic high-shell budget and the subsequent residual movement
comparison remain visible scalar hypotheses.  Their joint probability with
the strict-reference/determinant event, a compatible quantitative schedule,
and the later adaptive stopped-GD tail are not supplied.  The module has
**100** source lines and has only undergone scoped static hygiene; Lean, Lake,
LSP, axiom audit, commit, and push remain deferred.

### Implemented next: candidate-ball scheduled tail

`InitializationFullEntryPostEntryBallBridge.lean` now has exact, rather than
only one-half, Taylor descent for a full-entry candidate segment and for the
actual initialized post-entry step.  It reuses the quadratic curvature
envelope already formalized in the project and converts the forward candidate
parameterization to the true negative-time Taylor segment exactly.

`InitializationPostKickStrictReferenceDeterminantHighShellTail.lean` combines
that descent with the four-charge high-shell ballwise PL result.  It defines
the displayed ballwise curvature and PL constants and produces
`ScheduledTrajectoryTailConditions` for the literal initialized run from one
remaining dynamic premise: every post-entry candidate segment stays in the
declared radius-`rho` ball.  Thus the entry-tail certificate's former opaque
descent and positive-time-PL fields have been reduced to concrete deterministic
consequences of candidate containment.

The final tail gap is consequently a finite stopping/energy closure: prove
candidate-ball containment on the paper horizon under the same scalar budget,
and verify that the resulting ballwise PL constant is positive.  This is not
a claim of global-in-time cavity stability, and no leave-one-out inference has
been used.  The new tail module has **131** source lines; the expanded
post-entry bridge has **308**.  All edits have only scoped static hygiene;
Lean, Lake, LSP, axiom audit, commit, and push remain deferred.

### Implemented next: one four-charge first-kick good event

`InitializationPostKickStrictReferenceDeterminantHighShellGoodEvent.lean`
defines a single event containing the direct-Taylor projected-high residual
shell, the ordinary source-output tail complement, the strict-complement tail
complement, and the initialized target-basis determinant event.  On it, the
new direct-Taylor residual bridge and strict-reference determinant certificate
give the exact post-entry time-zero PL inequality at the natural
width-scaled margin.

Its probability theorem starts from the projected-high shell and successively
subtracts the two source-tail charges and the determinant-event complement.
Thus it produces the precise four-charge union bound without assuming
independence or requiring measurability of the full intersection.  Remaining
work is quantitative: make the margin and the two residual scalar budgets
positive on one common schedule, calibrate the four charges, and prove the
later adaptive stopped-GD tail.  The module has **133** source lines and has
only undergone scoped static hygiene; Lean, Lake, LSP, axiom audit, commit,
and push remain deferred.

### Implemented next: economical half-initial-error calibration

The existing general theorem
`halfInitialRelativeError_transport_of_ceiling_and_movement` is now reused by
`InitializationPostKickDirectTaylorHighResidual.lean`; it is not reproved.
The strict-reference first-kick PL route therefore no longer takes the opaque
relative-residual transport inequality as an input.  It requires only the
following three displayed scalar obligations: the direct-Taylor high-shell
error is at most `beta / 2` times the residual floor, the initial residual
ceiling is at most `3 / 2` times that floor, and twelve times the explicit
first-kick movement cap is at most `beta` times the floor.  The standard
half-error theorem derives the needed moving-residual inequality exactly.

`InitializationPostKickStrictReferenceDeterminantHighShellGoodEvent.lean`
exposes the same calibrated result directly on the four-charge common event.
Consequently, a future common schedule need only prove these three numerical
inequalities, positivity of the covariance margin, and the four probability
charges before it reaches the literal first-kick PL condition.  This does not
solve any of those schedule estimates, and it does not address the separate
adaptive stopped-GD tail.  The two edited modules now have **144** and
**169** source lines, respectively; both have only undergone scoped static
hygiene.  Lean, Lake, LSP, axiom audit, commit, and push remain deferred.

### Implemented next: exact stopped-ball Taylor descent

`InitializationFullEntryStoppedBallQuadraticDescent.lean` now exposes
`fullEntryEvent_populationGradientStep_le_of_stoppedBallQuadraticEnvelope`.
It reuses the existing uniform negative-time Taylor estimate and its existing
quadratic curvature majorant to prove the exact descent coefficient required
by `ScheduledTrajectoryTailConditions`, rather than only the older coarser
one-half decrease.  Thus a later trajectory argument needs to establish that
each actual candidate segment remains in the declared full-entry ball; the
deterministic descent inequality itself is no longer an independent analytic
tail premise.

This narrows, but does not remove, the later-time gap.  Uniform candidate-ball
control and the target-aligned PL inequality at every positive time are still
required on the same adaptive trajectory.  In particular, this result does
not validate a leave-one-out argument without a cavity-stability proof.  The
edited descent module has **155** source lines and has only undergone scoped
static hygiene; Lean, Lake, LSP, axiom audit, commit, and push remain deferred.

### Implemented next: target-local covariance transport on a stopped ball

`OuterCovarianceTargetResidualStoppedBallPL.lean` supplies the missing
deterministic moving-covariance mechanism.  A covariance lower form on the
two-dimensional target subspace at a ball center, together with a relative
target-residual bound at a later parameter, is first converted to a local
covariance lower form.  The existing outer-feature `L²` perturbation theorem
then transports it to that later parameter.  On full entry, the feature loss
is explicitly `2 * r * W * (n + 1) * radius`; no independence,
leave-one-out, or unproved covariance continuity is used.

`InitializationPostKickStrictReferenceDeterminantStoppedBallPL.lean`
specializes this to the actual strict-reference determinant margin at the
literal first-kick iterate.  Finally,
`InitializationPostKickStrictReferenceDeterminantHighShellStoppedBallPL.lean`
uses the direct-Taylor high shell to transport its initial relative-residual
ratio through the sum of the kick radius and the stopped-ball radius.  Hence
the four-charge event now gives a ballwise PL coefficient with exactly three
visible losses: target-residual error, outer-feature drift, and the two
first-kick covariance transport errors already contained in the margin.

This resolves the *form* of the analytic tail without asserting its global
closure.  Remaining obligations are to make the ballwise coefficient and the
common scalar schedule positive, prove the finite stopping/energy budget that
keeps all candidate segments in the ball, and then use the resulting PL field
in the first-hitting induction.  The new modules have **170**, **66**, and
**117** source lines; all work has only scoped static hygiene.  Lean, Lake,
LSP, axiom audit, commit, and push remain deferred.

### Implemented next: finite four-charge stopping closure

`InitializationPostKickStrictReferenceDeterminantHighShellHitting.lean`
feeds the four-charge direct-Taylor/strict-reference event into the existing
finite manuscript-prefix induction.  The local PL field at time zero and at
each accepted positive-time endpoint is supplied by the newly formalized
ballwise covariance transport, while the prefix supplies candidate containment
and half-descent.  It therefore gives the literal `HitsBy` conclusion at the
paper horizon; it no longer assumes an infinite or global candidate tail.

`InitializationPaperStoppedRadiusBudget.lean` proves the reusable scalar
bridge: if the entry loss is still above the target, the exact `paperHorizon`
is monotone in its energy argument.  Consequently an energy cap `E`, the
existing manuscript stopped radius, and its scalar step/log tests give the
required finite candidate-path budget for the actual run.

`InitializationPostKickStrictReferenceDeterminantHighShellCanonicalHitting.lean`
specializes the closure to the full-entry energy cap and this stopped radius.
It uses the existing first-kick energy theorem and tangent-envelope margin, and
splits off the already-captured case at time zero.  Thus the eventwise theorem
no longer assumes either a post-entry energy bound or a sample-dependent
horizon budget.  In the non-captured branch, positivity of the energy cap is
derived rather than assumed; the remaining inputs are uniform scalar schedule
tests.

`InitializationPostKickStrictReferenceDeterminantHighShellHittingProbability.lean`
then transports the existing real-valued four-charge event lower bound to the
literal initialized paper-first-hitting event by set inclusion.  It makes no
independence or additional concentration assertion; any future charge
calibration can be plugged into this final probability bridge directly.

The remaining quantitative work is now sharply delimited: choose one schedule
that proves the strict determinant and ballwise PL scales are positive,
establish the residual, candidate-step, stability, and horizon scalar tests,
and calibrate the four probability charges.  No leave-one-out or global
adaptive concentration claim has been introduced.  The new closure modules
have **140**, **69**, **128**, and **56** source lines.  These are source-level
changes only;
scoped static hygiene has run, while Lean/Lake/LSP verification, axiom audit,
commit, and push remain deferred.

### Implemented next: ridge-parametrix entry budget

`InitializationPostKickStrictReferenceRationalFilterEntry.lean` names the
literal residual after the first simultaneous population-gradient update and
packages the precise frozen-high parametrix datum needed by the economical
rational-filter route.  The new theorem converts a reconstruction
`v = C_ref h + remainder` and the displayed scalar cost bound

`2 mu ||h|| (||v|| + ||remainder||) + 4 ||remainder||^2 <= delta^2 ||v||^2`

into the concrete first-kick population-gradient PL inequality.  Its proof
reuses the existing ridge-resolvent transfer and rational-low-filter algebra;
it does not use the dimension-losing full standardized-amplitude norm shell.

The same module now feeds that first-kick inequality directly into the
existing initialized entry-tail certificate and paper-horizon probability
bridge.  Consequently a future analytic proof need provide only one
measurable good-event probability bound for this reconstruction budget and
the already explicit later stopped-trajectory conditions; there is no
additional reindexing or certificate-wiring gap on the rational-filter route.

Its scalar helper further reduces that budget to four named analytic bounds:
an upper reference-coefficient bound, an upper remainder bound, an upper
post-kick residual bound, and a nonnegative residual floor.  One displayed
scalar comparison then discharges the composite budget exactly.  This is the
intended schedule interface for the missing parametrix tail.

This sharply identifies the remaining analytic first-kick task: construct
that reconstruction for the literal residual and prove its cost bound on a
measurable high-probability event.  It is not a proof of the reconstruction,
a probability estimate, or an adaptive stopped-GD transport theorem.  The new
237-line module passes scoped static hygiene; Lean/Lake/LSP verification and
the standard-axiom audit remain deferred under the active implementation-first
instruction, as do commit and push.

### Implemented next: finite-rank covariance/Gram ridge bridge

`FiniteSourceRidgeEffectiveDimensionHilbertSchmidt.lean` now also contains
the exact finite-dimensional algebra behind the economical conditional-
Gaussian route.  For every finite source map `T`, its existing pointwise
intertwining identity is extended to the map-level relation

`(T T† + mu I)^(-1) (T x) = T (T† T + mu I)^(-1) x`.

The associated covariance-resolvent quadratic energy is therefore exactly the
source-Gram form

`⟨(T† T + mu I)^(-1) x, T† T x⟩`.

This avoids an ambient Hilbert-space inverse when expressing the frozen-high
complement field as a finite Gaussian quadratic form.  It is a deterministic
bridge only: it does not yet build the source quadratic matrix for the actual
strict complement, compare its trace to effective dimension, establish a
conditional concentration bound, or prove the parametrix reconstruction.
The two additional lemmas use 25 source lines and are source-only.  Scoped static hygiene has
run; Lean/Lake/LSP verification and the axiom audit remain intentionally
deferred, as do commit and push.

### Implemented next: concrete finite-source ridge quadratic

`FiniteSourceRidgeQuadraticSpectral.lean` builds the finite real matrix for
the exact covariance-resolvent energy of any frozen source field `S` against
a reference feature map `T`.  Its quadratic form is literally

`⟨(T T† + mu I)^(-1) (S xi), S xi⟩`.

The matrix is proved positive semidefinite and is supplied directly to the
existing concrete Hermitian spectral-diagonalization construction.  Thus the
conditional Gaussian route no longer needs an unspecified quadratic matrix,
its positivity proof, or an abstract diagonalizer: after a frozen-high field
has been supplied as `S`, the standard Chernoff engine has a concrete source
matrix to consume.

When `S = T`, the matrix trace and its spectral eigenvalue sum are now proved
equal to the existing finite-source ridge effective dimension exactly.  This
is the trace budget used by the reference condition, with no infinite-
dimensional trace argument.

More importantly for the strict complement, the trace is now bounded by the
coordinate Hilbert--Schmidt mass of `S` divided by `mu`.  Since the literal
strict-complement projector is norm-contractive, the projected source
`S = T P_complement` has no larger such budget than `T`.  This replaces the
formerly planned projection trace-contraction theorem by the existing,
shorter Hilbert--Schmidt route.

For fixed `T` and `S`, the same concrete data now feed the existing
standardized-amplitude Chernoff theorem and give its exact energy tail.  This
is a genuine finite-source Gaussian concentration theorem.  The literal
strict-complement conditional kernel now inherits the same bound on each
fixed environment/high fiber, with `S = T` postcomposed by the strict
complement projector.  No informal Gaussian-conditioning step remains in
this fiber reduction.

The scalar trace half-domain now controls every eigenvalue and the entire
Chernoff product, so the literal strict-complement conditional kernel receives
the width-independent bound

`exp (-(c * threshold / 2) + c * traceBound / 3)`.

For the literal frozen-high candidate, the already-proved Hilbert--Schmidt
bound is at most one.  The projected quadratic trace is therefore at most
`mu⁻¹`; taking `c = mu` gives the actual conditional-fiber tail

`exp (-(mu * threshold / 2) + 1 / 3)`.

This removes the adaptive Gaussian-concentration gap for the candidate
reference field at the fiber level, without invoking a leave-one-out claim.

The global conditional-kernel integration step is now also implemented in a
generic form.  It requires only measurability of the exposed-pair ridge energy
and a uniform projected-trace budget.  That formerly open candidate premise is
now discharged source-level: `FiniteSourceRidgeQuadraticMeasurability.lean`
represents the intrinsic finite-source Gram resolvent by the total inverse of
its Euclidean Gram-shift matrix.  Matrix inversion is Borel by the existing
adjugate/determinant theorem, and the candidate's fixed source columns are
already continuous in the exposed environment/high pair.  Hence
`InitializationPostKickStrictReferenceCandidateProjectedEnergyGlobalTail.lean`
instantiates the generic integration theorem for the literal candidate and
proves its global energy-tail statement with exponent
`-(mu * threshold / 2) + mu * mu⁻¹ / 3`.

This closes the conditional Gaussian tail for the literal frozen-high
candidate itself: its Hilbert--Schmidt bound, scalar half-domain, pair-energy
measurability, and global kernel integration are all now represented.  It is
not a global solution of the manuscript theorem because that tail has not yet
been converted into a literal residual reconstruction or joined to one common
quantitative schedule.  The direct determinant/high-shell branch already has
the corresponding eventwise hitting and finite-union probability bridges; its
remaining substantive gap is the simultaneous calibration of its full-entry,
source-tail, determinant, stopping-radius, and horizon charges.  The
alternative rational-filter branch still needs the literal first-kick
parametrix reconstruction and its probability bound.  No actual theorem-scale
probability rate or stopped-path closure is claimed here.  The generic
quadratic module has 519 source lines, the candidate fiber specialization has
92, the generic global transport module 112, the finite measurability bridge
177, and the candidate global instantiation 73.  All are source-only.  Scoped
static hygiene has passed; Lean/Lake/LSP verification and axiom audit remain
deferred, as do commit and push.

The strict-reference condition constructor has also been specialized to this
literal candidate with `dimensionBound = mu⁻¹`.  Its effective-dimension
premise is discharged by the existing candidate Hilbert--Schmidt theorem, so
on a full-entry shell only the two actual source-tail exclusions remain before
the deterministic covariance-comparison input.  This does not estimate either
tail or establish that comparison.  The specialization adds 46 source lines
and is likewise source-only.  The same inverse-ridge specialization is now
available directly on `initializationPostKickStrictReferenceGoodEvent`, adding
39 source lines and removing the effective-dimension premise from that common
shell constructor as well.

### Implemented next: exact candidate energy-tail rate calibration

`InitializationPostKickStrictReferenceCandidateProjectedEnergyTailRate.lean`
now chooses the candidate's energy threshold explicitly as

`(2 / mu) * (D * log (log n) + 1 / 3)`.

The already-proved global Chernoff charge then satisfies the exact scalar
identity

`exp (-(mu * threshold / 2) + mu * mu⁻¹ / 3) = (log n)^(-D)`.

Consequently the literal frozen-high candidate's global strict-complement
covariance-resolvent energy event has the requested inverse-logarithmic
probability charge.  The 68-line module reuses the candidate global-tail
theorem and `Real.rpow_def_of_pos`; no new concentration theorem or
infinite-dimensional measurable-inverse argument is introduced.

This calibrates one candidate-only probability ledger entry.  It does not
prove that the candidate reconstructs the actual first kick, bound the
resulting residual, establish the common full-entry/determinant/stopping/
horizon schedule, or close the adaptive stopped-GD transport.  It therefore
does not imply the manuscript theorem or a theorem-scale probability rate.
Scoped static hygiene has passed.  Lean/Lake/LSP verification and the
standard-axiom audit remain deferred under the current implementation-first
instruction, as do commit and push.

### Implemented next: direct-Taylor Cauchy Markov rate calibration

`InitializationDirectTaylorH10CauchyEnvironmentTailRate.lean` reuses the
existing `strictComplementMarkovRadius` scalar lemma for the actual
direct-Taylor strict-complement source tail.  If the explicit Cauchy scale

`tau * sqrt ((r + 1) * (M + 1)) + remainderEnvelope`

is bounded by `(log n)^A`, choosing the existing radius
`(log n)^(A + D + 1)` turns its Markov contribution into exactly
`(log n)^(-D)`.  The separate calibrated raw-Cauchy charge `2 * delta`
remains explicit, so a later common schedule must still allocate it.

This 94-line module uses only the already-proved conditional Cauchy tail and
the generic scalar Markov-rate theorem.  It neither proves the logarithmic
scale bound, selects the Cauchy mesh/cutoff schedule, converts score control
to a frozen covariance margin, nor establishes adaptive stopped-GD control.
It is source-only: scoped static hygiene has passed, while Lean/Lake/LSP
verification, axiom audit, commit, and push remain deferred under the active
implementation-first instruction.

### Current unverified conditional block-amplification primitive

`FiniteIndependentAmplification` now also contains
`ae_measure_kernel_iInter_preimage_le_pow_of_iIndepFun`.  Unlike the earlier
unconditional product lemma, it works under a probability kernel and produces
an almost-everywhere bound in the common environment.  If every disjoint
anchor block has conditional failure probability at most `q`, their joint
failure probability is at most `q^m` for `m` blocks.

This is the correct algebraic form for the route identified above: first prove
a uniform conditional anchor-margin success bound on a high-probability common
environment event, then amplify over disjoint outer-row blocks, and finally
integrate the kernel bound.  It does not assert that the present anchor events
satisfy the required conditional independence or uniform `q < 1`; establishing
those model-specific facts remains the analytic tail.  The added source is
unverified under the active implementation-first instruction.

### Implemented next: direct-Taylor split covariance transport

`InitializationFirstKickScoreComplementDifference.lean` now first proves the
nonlinear first-kick score comparison for an arbitrary exact split of the
standardized output amplitude.  The prior measurable strict-compression
version is a short specialization.  This removes a duplicate four-term
calculation and makes any source-space high/complement decomposition eligible
for the literal first-kick comparison.

`InitializationDirectTaylorH10CovarianceTransport.lean` instantiates that
generic bridge with the native direct-Taylor `H^10` strict high/complement
split.  Source `L^2` bounds `H` and `E`, the initial residual radius `D`, and
an outer-row `ell^1` envelope `L` now give the deterministic estimate

`||actualCovariance - frozenHighCovariance|| <=
  2 * L * sqrt(r) * |etaKick| * 2 * E * (D + 2 * H + E)`.

Thus the existing direct-Taylor high and strict-complement tail modules can
feed the *actual* first-kick covariance comparison, rather than only a
reference-source proxy.  This is a deterministic handoff, not a probability
closure: it does not yet provide a common scale schedule, a frozen covariance
margin, a residual reconstruction, or adaptive stopped-GD transport.  The
refactor and its 66-line transport module are source-only.  Scoped static
hygiene has passed; Lean/Lake/LSP verification, axiom audit, commit, and push
remain deferred under the active implementation-first instruction.

### Implemented next: direct-Taylor actual target-margin assembly

`InitializationDirectTaylorH10ActualCovarianceTransport.lean` combines the
existing raw target-Gram determinant event, the zero-step-to-frozen-high
first-kick transport, and the new native direct-Taylor covariance comparison.
On the direct-Taylor source-radius and row-envelope hypotheses it gives a
literal target-subspace lower form for the actual post-kick covariance.  Its
margin is the determinant margin less two explicit charges: frozen-high
first-kick movement and actual-versus-frozen high/complement transport.

This is the economical direct-Taylor version of an existing strict-compression
assembly theorem: it reuses the determinant event rather than building a new
conditional determinant law.  The new module has 73 source lines and is
source-only.  It still requires a common probability schedule that supplies
the determinant, source-radius, row-envelope, and residual premises with a
positive remaining margin; it also does not establish residual reconstruction
or adaptive stopped-GD transport.  Scoped static hygiene has passed while
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.

### Implemented next: direct-Taylor four-charge covariance event

`InitializationDirectTaylorH10ActualCovarianceGoodEvent.lean` defines the
literal direct-Taylor first-kick event as the intersection of full entry, the
direct-Taylor high-source tail complement, the direct-Taylor strict-complement
tail complement, and the initialized target-Gram determinant event.  On this
single event, the actual covariance now has the explicit target-subspace lower
form from the preceding direct-Taylor assembly.

The module also gives the exact four-charge lower probability ledger by three
applications of the existing intersection-with-a-tail-complement lemma.  It
uses no independence and introduces no new concentration estimate.  This
removes the event-packaging gap: the remaining initial-margin task is to give
all four charges one compatible quantitative schedule that leaves a positive
margin.  The 144-line module is source-only; scoped static hygiene passed,
while Lean/Lake/LSP verification, axiom audit, commit, and push remain
deferred under the active implementation-first instruction.

### Implemented next: direct-Taylor logarithmic first-kick ledger

`InitializationDirectTaylorH10ActualCovarianceGoodEventRate.lean` specializes
the four-event union bound to radii
`sourceOutputMarkovRadius + strictComplementMarkovRadius` and
`strictComplementMarkovRadius`.  It combines the existing full-entry rate,
ordinary source Markov rate, and calibrated direct-Taylor Cauchy rate.  The
high event pays ordinary source and complement; the complement event pays the
latter once more.  Two raw-Cauchy charges remain visible, with no independence
assertion, and the determinant failure stays a supplied charge.

`InitializationDirectTaylorH10ActualCovarianceStoppedBallPL.lean` transports
the actual covariance margin to the generic full-entry stopped-ball PL theorem.
The 117-line rate ledger and 78-line transport are source-only.  A common
schedule still must make the margin positive and supply the residual alignment;
Lean/Lake/LSP verification, axiom audit, commit, and push remain deferred.

### Implemented next: direct-Taylor covariance plus residual-shell closure

`InitializationDirectTaylorH10ActualCovarianceHighShellStoppedBallPL.lean`
intersects the four-charge covariance event with the projected-high residual
shell.  It transports initial target alignment through the first kick and an
arbitrary declared post-entry ball, then applies the actual covariance margin
to obtain PL.  It also reduces the common-event probability to covariance
failure plus the residual-shell complement failure.

The remaining literal shell task is a compatible lower probability bound for
`fullEntryDirectTaylorHighResidualShellEvent`; no independence or adaptive
concentration assertion is used.  This 206-line source-only module leaves
Lean/Lake/LSP verification, axiom audit, commit, and push deferred.

### Implemented next: projected-high analytic tail enters the common ledger

`InitializationDirectTaylorH10ActualCovarianceHighShellTail.lean` combines the
direct covariance logarithmic ledger with the existing trigonometric-five
projected-high shell estimate.  All charges are visible: entry, direct source,
raw Cauchy, determinant, five-row residual tail, finite small-ball, and
standardized-amplitude tails.  The repeated entry charge is retained honestly
because the composition only invokes a union bound between packaged events.

The sole technical premise is Borel measurability of the literal projected-high
shell, required to turn its lower probability into a complement charge.  The
substantive residual input is the existing five-row determinant tail.  This
97-line source-only module still needs compatible scalar choices, the ultimate
five-row rate, and Lean verification.

### Implemented next: direct-Taylor scheduled-tail reduction

`InitializationDirectTaylorH10ActualCovarianceHighShellScheduledTail.lean`
defines the direct-Taylor curvature and PL constants and derives
`ScheduledTrajectoryTailConditions` on the common covariance/residual event.
It reuses full-entry Taylor descent and the new ballwise PL theorem at every
positive endpoint.  At this general interface, literal candidate containment
is the only dynamic premise.

The 136-line source-only module separates that dynamic premise from all static
initialization work.  It does not claim a global adaptive concentration bound;
verification, axiom audit, commit, and push remain deferred.

### Implemented next: finite stopped-prefix closure for actual covariance

`InitializationDirectTaylorH10ActualCovarianceHighShellHitting.lean` removes
the stronger all-times containment premise at the theorem-relevant finite
paper horizon.  It reuses the existing manuscript stopped-prefix induction to
prove candidate containment from the entry-energy, radius, step-margin, and
curvature scalar budgets, then feeds the actual direct-Taylor covariance PL
field into the existing generic first-hitting theorem.

Its canonical wrapper supplies the project’s standard entry-energy cap and
paper stopped radius.  Thus the dynamic finite-horizon gap is now reduced to
explicit scalar schedule inequalities, not an unproved adaptive concentration
claim.  The new 249-line module is source-only; targeted Lean verification,
then parameter selection and probability-rate discharge, remain before a
commit.

### Implemented next: common-event probability reaches paper hitting

`InitializationDirectTaylorH10ActualCovarianceHighShellHittingProbability.lean`
adds the economical final monotonicity bridge: any lower probability for the
literal direct-Taylor common event transfers to the exact initialized
paper-horizon first-hitting event after eventwise stopped-prefix closure.
It reuses `measureReal_mono` and adds no concentration, parameter selection,
or adaptive dynamics assertion.

The 56-line source-only bridge makes the remaining quantitative work precise:
select one positive-margin scalar schedule and discharge the listed
determinant, projected-high-shell measurability, and five-row tail inputs.
Targeted Lean verification, axiom audit, commit, and push remain deferred.

### Implemented next: fixed logarithmic-horizon bridge

`InitializationDirectTaylorH10ActualCovarianceHighShellLogarithmicHitting.lean`
transfers the same direct-Taylor common event to the literal fixed
`logarithmicHorizon n M_T` conclusion of the main theorem.  It consumes the
already-isolated eventwise paper-horizon comparison and reuses the existing
`HitsBy` witness; it adds no new trajectory or probability estimate.

This 62-line source-only endpoint leaves one explicit scalar condition:
bound the paper horizon on the common event by the selected logarithmic
horizon.  The existing ceiling lemma reduces that to the displayed positive
rate and logarithmic budget.  The remaining main gaps are still parameter
selection, determinant and five-row tail rates, projected-shell
measurability, and targeted Lean verification.

### Implemented next: shell-first covariance ledger

`InitializationDirectTaylorH10ActualCovarianceHighShellProbability.lean`
starts the finite union ledger with the projected-high residual shell itself.
That shell already contains full entry, so successive intersections with the
high-source tail complement, strict-complement tail complement, and target
Gram event need only their upper-tail bounds.  In particular, the proof never
turns the old direct-Taylor high shell's lower probability into its complement
probability and therefore does not assume a Borel theorem for its
noncontinuous spectral selector.

`InitializationDirectTaylorH10ActualCovarianceHighShellTail.lean` now gives
the corresponding trigonometric-five logarithmic bound with no residual-shell
measurability premise and only one full-entry failure charge.  This removes a
technical probability-composition gap; it does not supply the outstanding
determinant or five-row rates, the common positive scalar schedule, or Lean
verification.  The new 97-line ledger and 152 added tail lines are
source-only; scoped static hygiene passed under the implementation-first
instruction.

### Implemented next: relative-reference determinant charge enters the shell-first route

`InitializationDirectTaylorH10ActualCovarianceHighShellReferenceDetTail.lean`
instantiates the shell-first covariance ledger with the existing finite
two-target relative-reference determinant tail.  A positive deterministic
reference determinant and the explicit relative-band mesh assumptions now
supply the literal target-Gram threshold and its Hoeffding, mesh-rank, and
Gaussian-chord charges directly; the direct route no longer has an abstract
determinant-failure argument at this interface.

This 132-line source-only transport reuses the standard determinant theorem.
It does not select the relative-reference parameters or prove that their
three displayed charges meet an inverse-log budget.  The all-width schedule,
the compatible five-row residual rate, positivity of the resulting covariance
margin, and targeted Lean verification remain open.

### Implemented next: general-width five-row tail enters the H10 ledger

`InitializationDirectTaylorH10ActualCovarianceHighShellRelativeBandTail.lean`
eliminates the final opaque five-row tail premise from the shell-first H10
route.  At arbitrary positive widths it invokes the implemented relative-band
five-Gram estimate, using a quantitative source population determinant floor
and the explicit mesh slack, then inserts its Hoeffding, rank-mesh, and
all-hidden-row-energy charges into the literal common-event ledger.

This is a structural all-width transport, not an unsupported rate claim.  The
manuscript uses `r = ceil((log n)^R)`, whereas the prior eventual five-row
rate was diagonal only.  What remains is therefore sharply defined: prove a
polylogarithmic determinant floor and choose the relative-band mesh, energy,
and row parameters so the displayed charges meet the requested
inverse-logarithmic tolerance.  Targeted Lean verification remains deferred
under the implementation-first instruction.

### Implemented next: cofinal five-test determinant floor

`InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestCofinalLimit.lean`
removes the artificial diagonal restriction from the deterministic five-row
reference floor.  It proves that, along any width and rank sequences tending
to infinity, the normalized reference five-test matrix and its determinant
converge to the already-positive Gaussian-chord limit.  Hence every such
schedule eventually has a fixed positive normalized determinant floor.

The key economical observation is exact: at the finite profile mean, the
variance-normalized Gaussian factor depends on rank but not width; the
reference-centering error vanishes as width grows uniformly over positive
ranks.  This makes the manuscript's polylogarithmic rank regime compatible
with the source determinant mechanism once its elementary rank schedule is
shown cofinal.  It does not yet select the relative-band mesh or show its
tail charges meet the inverse-log target.  The new 293-line module is
source-only; targeted Lean verification remains deferred.

### Implemented next: cofinal target-reference determinant floor

`InitializationOuterFeatureMatrixFiberTargetBasisTestCofinalReferenceLimit.lean`
uses the cofinal Gaussian-chord kernel limit to transport the actual
two-target population reference through dominated convergence.  For every
width/rank schedule tending to infinity, its determinant tends to the already
formalized diagonal target-reference limit.  Positive centered target energy
therefore supplies an eventual fixed target determinant floor on the
polylogarithmic-width regime as well as on the old diagonal regime.

This removes the second structural diagonal-only obstacle from the
relative-reference determinant tail.  It does not calibrate that tail's mesh,
row-energy, or Hoeffding charges, and it does not cover the separate constant
target mode where centered energy vanishes.  The new 172-line module is
source-only; targeted Lean verification remains deferred.

### Implemented next: manuscript logarithmic-rank specialization

`LogarithmicHiddenRank.lean` defines the manuscript schedule
`ceil((log n)^R)` and proves its cofinality for every positive `R` using the
standard logarithm, positive-real-power, and natural-ceiling limit theorems.
`InitializationLogarithmicRankReferenceFloors.lean` applies the two cofinal
reference limits to this literal schedule.  Thus the source five-test floor,
and (for positive centered target energy) the target-reference determinant
floor, are now available eventually at the manuscript's polylogarithmic
second-layer width.

This closes the reference-floor mismatch with the stated width regime.  The
remaining analytic tail work is quantitative: choose a mesh and row-energy
budget with an explicit mesh-cardinality bound, then show its rank and
Hoeffding charges are below the requested inverse-logarithmic failure budget.
`LogarithmicHiddenRank.lean` also records the eventual square-log rank lower
bound when `R >= 2`; the new modules contain 45 and 49 source lines
respectively and remain
unverified under the implementation-first instruction.

### Implemented next: polylogarithmic rank charges beat the mesh

`LogarithmicHiddenRankTailRate.lean` proves the scalar estimate needed for
the all-width relative-band route: for `R >= 2`, a fixed exponential charge
in `ceil((log n)^R)` beats any fixed polynomial factor in `n` and every
inverse-logarithmic tolerance.  The proof first reduces to square-log decay,
then uses the existing real-power times exponential-decay theorem rather than
rebuilding an asymptotic comparison.

This removes the rank-Chernoff part of the rate gap even after the explicit
mesh has polynomial cardinality.  It remains to make the mesh choice itself
quantitative, calibrate its row-energy failure, and combine the resulting
rank and profile charges in the literal five-row and target-determinant
ledgers.  The module now has 256 source lines and is source-only pending
targeted Lean verification.

### Implemented next: all-width mesh cardinality at logarithmic rank

`InitializationLogarithmicRankMeshCardinality.lean` extracts the invariant
behind the old diagonal mesh calculation.  With cutoff equal to the width,
the explicit compactified-mesh resolution is quadratically bounded in width,
independently of any nonzero hidden rank.  The module then applies the
existing logarithmic-rank Chernoff estimate to show that the squared mesh
cardinality times the universal relative-band charge meets every fixed
inverse-logarithmic failure budget when `R >= 2`.

The same module now transfers every fixed width-exponential charge through
the squared mesh factor, and specializes this to the global profile Hoeffding
term with `eta = 9 rho n`.  It still does not assemble the source and target
determinant ledgers.  The 238-line module and its small scalar-prefactor
extension remain source-only pending the requested targeted Lean verification.

### Implemented next: width-cutoff all-hidden-row energy decay

`LogarithmicHiddenRankTailRate.lean` now records an eventual linear upper
bound for `ceil((log n)^R)`, using mathlib's implemented
`(log x)^R = o(x)` comparison.  It converts the all-hidden-row energy charge
at cutoff `tau = n` into a fixed quadratic-polynomial times
`exp(-3 n / 2)`, and therefore into every fixed inverse-logarithmic failure
budget.

Together with the mesh-cardinality result, the explicitly chosen width cutoff
now has both its unweighted energy charge and its rank-mesh charge controlled.
The remaining source-tail issue is ledger assembly with the explicit mesh;
the target-reference ledger has a separate quantitative calibration, and the
constant-target branch remains open.  These additions are source-only pending
targeted Lean verification.

### Implemented next: source five-row profile-slack selection

`InitializationLogarithmicRankSourceProfileSlack.lean` makes the source
determinant scaling quantitative.  A normalized lower bound `d` yields the
actual floor `n^5 d`, whose explicit entry radius is exactly `n d / 6250`.
The width factor in the five-row profile budget cancels against this radius.
The module selects fixed positive `delta, rho`, proves eventual rank
admissibility at `ceil((log n)^R)`, and supplies the required profile slack
with `eta = 9 rho n`.  It reserves half the entry radius for the compactified
mesh excess.

This closes source-side parameter existence for the explicit five-row tail.
It does not yet calibrate the target determinant tail or cover constant
targets.  The new 128-line module is source-only pending targeted Lean
verification.

### Implemented next: explicit source mesh and combined reference rate

`InitializationLogarithmicRankSourceFiveExplicitMesh.lean` combines the
cofinal source floor, the half-radius profile slack, and cutoff `tau = n`.
With the explicit mesh resolution at budget `d / 100000`, the combined
profile-plus-mesh budget is eventually strictly inside the source entry
radius.  The all-hidden-row energy convergence used here is now recorded in
`LogarithmicHiddenRankTailRate.lean`.

`InitializationLogarithmicRankMeshCardinality.lean` also combines the mesh
rank-Chernoff and profile-Hoeffding terms: four times their literal
relative-band reference charge meets every fixed inverse-logarithmic budget.
The proof uses one extra inverse-log power to absorb the finite ledger
prefactor, rather than hiding a "sufficiently small" choice.

This gives the source five-row tail all of its explicit deterministic mesh,
slack, and rate ingredients.  Remaining work is the final probability-ledger
assembly with these choices, the independent target-reference calibration,
the scheduled dynamics tail, and the constant-target branch.  The new
explicit-mesh module has 120 source lines; all additions remain source-only
pending targeted Lean verification.

### Implemented next: positive-energy target-reference calibration

`InitializationLogarithmicRankTargetExplicitMesh.lean` gives the target
relative-reference tail an explicit width-cutoff mesh calibration.  It selects
fixed relative-band parameters under the squared target-envelope budget,
combines them with the cofinal positive target determinant floor, and proves
the literal target determinant-event complement has every fixed inverse-log
failure rate when the centered target energy is positive.

The target ledger now includes its centered four-entry Hoeffding term,
mesh-weighted relative-band charge, and all-hidden-row energy term in one
rate theorem.  What remains is compatibility of its lower determinant
threshold with the later H10 covariance-margin choices, the final common
probability ledger, scheduled dynamics, and the distinct zero-centered-energy
(constant-target) branch.  The new module has 332 source lines and remains
unverified under the implementation-first instruction.

### Implemented next: explicit polylogarithmic source five-row tail

`InitializationLogarithmicRankSourceFiveExplicitTail.lean` closes the
remaining source-side rate gap without using the older existential
mesh/failure-budget wrapper.  It fixes the already selected cutoff `tau = n`,
chooses the literal five-row Hoeffding tolerance `n*d/12500`, and proves the
resulting determinant threshold is the width-independent `(d/2500)^5`.
The direct finite tail is the sum of exactly three charges: the five-entry
Hoeffding term, squared explicit-mesh relative-band term, and all-hidden-row
energy term.

The module combines the existing exponential width, logarithmic-rank mesh,
and cutoff-energy estimates to put that complete source five-row complement
below every fixed inverse-logarithmic tolerance at
`r = ceil((log n)^R)` for `R >= 2`.  Thus the direct H10 route no longer has
an unproved source five-row *rate*; it still needs the common H10 parameter
schedule, target-threshold/margin compatibility, the remaining residual-shell
probability input, the constant-target branch, and targeted Lean verification.
This new 185-line module is source-only pending that verification.

### Implemented next: positive target threshold at logarithmic rank

`InitializationLogarithmicRankTargetThreshold.lean` removes the remaining
ambiguity in the positive-energy target tail.  The existing uniform reference
entry envelope bounds the finite `2 x 2` determinant loss by
`4 H q + 2 q^2`.  From any positive cofinal determinant floor `d`, the module
chooses a fixed `q > 0` with this loss strictly below `d`, uniformly in width
and rank.  Splitting `q` evenly between the target Hoeffding tolerance and
mesh budget yields the literal retained determinant threshold `d - loss > 0`.

It also exports a supplied-floor form of the explicit target-tail proof, so
the selected tolerance and the determinant floor are necessarily compatible
rather than independently existential.  Thus, for positive centered target
energy, both source and target determinant events now have explicit
inverse-logarithmic lower tails at the manuscript rank and the target
threshold is positive.  What remains is the common H10 scalar schedule
(including a positive covariance margin), the projected residual-shell
probability estimate, the constant-target branch, and targeted Lean
verification.  This new 221-line module is source-only pending that
verification.

### Implemented next: common determinant-tail data for direct H10

`InitializationLogarithmicRankDirectTaylorH10DeterminantTails.lean` places
the source five-row and positive-energy target determinant tails in one
eventual package at the identical literal rank
`r = ceil((log n)^R)`.  It records the width-independent source threshold,
the positive retained target threshold, and an inverse-logarithmic complement
bound for each event under one requested failure exponent.

This is the maximal honest common-event assembly available from the two
implemented determinant mechanisms.  It does not conflate the distinct
source and target relative-band parameters, nor invent the still-open
residual-shell probability or a covariance-margin schedule.  The new module
has 63 source lines and is source-only pending targeted Lean verification.

### Implemented next: constant-mode covariance tail at logarithmic rank

`InitializationLogarithmicRankConstantModeCovarianceTail.lean` now treats the
previously separate zero-centered-energy branch through the scalar constant
covariance coordinate.  It selects the direct Gaussian-chord threshold
`16 r`, whose lower level is the rank-independent
`exp(-8/3) / 2`, and uses the explicit cutoff `tau = n` mesh to retain a
fixed positive covariance floor.  The centered-entry allowance is then a
fixed positive fraction of that floor times `n`.

The exact direct lower-tail ledger has three charges: the compactified-grid
Gaussian factor, the all-hidden-row energy factor, and one centered Hoeffding
factor.  The new module proves the grid factor is at most `exp(-3 r)` after a
coarse but sufficient product estimate, and uses the width-cutoff mesh-rate
lemmas to absorb both grid-weighted exponential charges.  Therefore the
literal constant covariance lower-tail event has every fixed inverse-log
failure rate at `r = ceil((log n)^R)`, `R >= 2`.

The shared mesh-cardinality file adds two economical generic rate lemmas for
`mesh^2 * exp(-c r)` and for polynomial-width times exponential-width
charges, preventing duplicated cardinality algebra in later ledgers.  This
closes only the constant *covariance* rate.  The constant-mode source-output
projection tail and its scheduled-trajectory tail remain independent open
analytic interfaces, and all 290 new constant-tail lines plus the mesh-rate
extensions remain source-only pending targeted Lean verification.

### Implemented next: constant raw-covariance interface reduction

`InitializationLogarithmicRankConstantModeRawTail.lean` uses the new scalar
constant-covariance rate to reduce the full constant-mode raw covariance bad
event to one exact remaining initialization interface: the standardized
source-output target-projection relative event.  The reduction is by the
already proved deterministic union, so it neither assumes independence nor
changes the residual event.

More precisely, it selects the positive covariance level above and proves
that an inverse-log bound for the named source-output complement at one extra
logarithmic power yields the same rate for the literal raw covariance event.
Thus the zero-centered-energy branch no longer has a hidden covariance-rate
gap; its remaining probability obstruction is a single, explicit source
projection tail, followed separately by the scheduled-trajectory condition.
The 85-line bridge is source-only pending targeted Lean verification.

### Implemented next: exact compactified nonlinear-score decomposition

`InitializationCompactifiedNonlinearScoreDecomposition.lean` identifies the
literal compactified divided difference of the first-kick point score with
the already available compactified source-linear functional plus the exact
quadratic divided-difference remainder.  Crucially, the diagonal is the
genuine derivative-kernel value and the off-diagonal chart is the literal
point-score quotient, so no artificial singular quotient or replacement
score is introduced.

This 188-line algebraic bridge makes the nonlinear compactified score the
correct input for a future (H^{10})-jet or small-ball estimate.  It supplies
neither such an estimate nor a covariance margin, and remains source-only
pending targeted Lean verification.

### Implemented next: conditional point-score row-Gram tail transport

`InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport.lean`
adds the probability transport needed after an exposed-environment argument.
For any Borel pair event and a measurable good environment set, a uniform
fiberwise row-Gram bound now transports through the exact conditional law,
paying only the environment-complement charge.  A fixed-event specialization
applies directly to determinant and reference-neighborhood events.

The 167-line module is deliberately conditional: it does not invent the
missing population determinant floor, fiber concentration estimate, or
analytic score lower-tail.  It removes only the kernel-integration wiring
once those genuine estimates are supplied.  It is source-only pending
targeted Lean verification.

### Audit checkpoint: pointwise (H^{10}) control is available but not yet decisive

The reusable smooth-core bounded-interval `(H^{10} -> C^8)` embedding is now
available in `BoundedIntervalSobolev10Embedding.lean`, and
`InitializationDirectTaylorH10PointwiseTail.lean` already applies it to the
native direct-Taylor remainder.  No additional generic Sobolev lemma is
needed.  The remaining issue is model-specific: the literal compactified
nonlinear score still lacks the needed compatible `(H^{10})`-jet/covariance
estimate, so the existing embedding cannot by itself supply the missing
analytic tail.

### Implemented next: direct-H10 source relative-band scalar calibration

`InitializationLogarithmicRankSourceFiveRelativeBandCalibration.lean` turns
the existing cofinal source floor and profile-slack data into the literal
parameters consumed by the direct-Taylor H10 relative-band shell ledger.  At
width `n`, it takes the source floor to be `n^5 d`, the entry tolerance to be
`n d / 12500`, and a fixed positive Gaussian small-ball scale.  The retained
quadratic margin is then exactly `n d / 2500`; its fifth-power threshold,
after normalization by `n^5`, is the width-independent `(d / 2500)^5`.

The calibration also carries rank admissibility, nonnegative profile scale
`eta = 9 rho n`, and strict profile slack into the exact explicit-margin
interface.  Consequently, the positive-energy H10 route no longer has an
unselected source-side margin or small-ball scalar.  It still lacks the
source-output/H10 Cauchy calibration, the actual residual-shell tail,
target-side common margin compatibility, and stopped-dynamics transport.  The
new source-only module awaits the requested targeted Lean verification.

### Implemented next: common direct-H10 source-shell calibration

`InitializationLogarithmicRankDirectTaylorH10SourceShellCalibration.lean`
now joins the source five-row inverse-log tail to the *same* relative-band
margin and Gaussian small-ball parameters required by the direct-Taylor H10
high-shell ledger.  It selects `n^5 d` as the population floor and
`n d / 12500` as the entry tolerance, leaving margin `n d / 2500` and the
width-independent determinant threshold `(d / 2500)^5`.  A fixed positive
Gaussian scale has square at most that threshold divided by `1875`.

The source tail, rank condition, profile slack, margin, and small-ball scale
therefore coexist eventually at one literal rank
`ceil((log n)^R)`, for every `R >= 2`.  This removes a real compatibility
gap: downstream H10 high-shell work no longer needs to reconcile separately
chosen source-tail and small-ball constants.  It does not establish the
continuous residual small-ball probability, the Cauchy/H10 scale, target
determinant margin compatibility, or stopped-dynamics transport.  All new
source remains unverified under the implementation-first instruction.

To avoid duplicating the mesh algebra, the existing explicit-source-mesh
module now exports an `of_data` form: any supplied cofinal source floor and
half-radius profile slack can be extended by the fixed cutoff mesh.  The old
existential theorem is a direct one-line use of this reusable result.

### Implemented next: common positive-energy H10 shell data

`InitializationLogarithmicRankDirectTaylorH10CommonShellData.lean` packages
the newly synchronized source-shell calibration and the positive-energy
two-target reference-determinant tail under one inverse-logarithmic exponent.
It retains the literal positive target threshold after its finite `2 x 2`
loss and the exact source row-detector, covariance-margin, and Gaussian
small-ball inputs.  Thus both finite determinant mechanisms now use the
identical rank `ceil((log n)^R)` and one failure schedule.

This is a finite-probability interface only.  It intentionally does not
claim a common Cauchy/H10 scale, the continuous residual small-ball estimate,
or a stopped-dynamics probability bound; those are the next genuine analytic
obligations.  The new source remains unverified under the requested
implementation-first workflow.

### Implemented next: zero-cutoff direct-H10 Cauchy scale

`InitializationDirectTaylorH10CauchyZeroCutoffMeshResolvedLogDegree.lean`
connects the existing mesh-resolved Cauchy logarithmic degree directly to the
older direct-H10 strict-complement ledger.  At strict cutoff `0`, the latter's
Markov scale has no spectral-cutoff contribution; the explicit mesh-resolved
degree therefore bounds its literal H10 remainder envelope by the chosen
positive tolerance.  A tolerance already below `(log n)^A` consequently
discharges the direct ledger's separate Cauchy-scale premise, while retaining
the calibrated `2 delta` event charge and inverse-log Markov charge.

This is not a claim that the two pre-existing spectral decompositions are the
same: the generic full-hidden Cauchy event and the direct-H10 split were
checked to have distinct definitions.  The zero-cutoff specialization is a
valid direct route because it uses the direct-H10 ledger itself.  It still
requires a compatible mesh resolution and finite event budgets, and it does
not give the residual-shell small-ball estimate, a positive target covariance
margin, the constant source-output projection tail, or stopped-dynamics
transport.  The new source is intentionally unverified under the
implementation-first instruction.

The same file also exports the canonical general-`delta` version.  It obtains
the raw radius-seven event lower bound from the existing general-`delta`
certificate and transports it through the direct-H10 exposed environment,
so its caller need not reproduce the five elementary Cauchy union budgets.
Thus a canonical Cauchy mesh, positive tolerance below `(log n)^A`, and
zero cutoff give the strict-complement inverse-log tail directly.  This is
the closest available reusable Cauchy/H10 input to the common high-shell
ledger; it remains source-only pending targeted Lean verification.

### Implemented next: canonical zero-cutoff covariance ledger

`InitializationDirectTaylorH10ActualCovarianceZeroCutoffLogDegree.lean`
threads the canonical general-`delta`, mesh-resolved Cauchy degree through the
literal four-charge actual-covariance event.  It reuses the existing source
tail, strict-high tail, full-entry probability, and target-determinant ledger;
the only new step is to use the already established zero-cutoff complement
tail in place of the older five-budget Cauchy input.  Thus a caller now needs
only `delta`, a positive mesh tolerance below `(log n)^A`, and the target
determinant charge to obtain the full covariance-event probability ledger.

The same module exports the real-valued strict-complement and strict-high
tail charges as reusable lemmas, then applies them to the existing
trigonometric-five projected-high residual shell.  This gives the literal
combined covariance/high-shell event with the canonical zero-cutoff degree;
the row-determinant tail, residual small-ball factor, and amplitude-energy
tail stay explicit.

This is a probability-wiring improvement, not a margin or dynamics result.
The target determinant floor must still dominate the first-kick transport
losses on one schedule; the continuous residual small-ball, constant
source-output projection tail, and adaptive stopped-GD transport remain open.
The new source is intentionally unverified under the implementation-first
instruction.

### Implemented next: two-sided full-entry compactified chord transfer

`InitializationFirstKickCompactifiedChordEnergyBridge.lean` now has matching
lower and upper deterministic transfers from exact compactified score energy
to the literal post-first-kick hidden chord.  The upper half follows directly
from the exact vector identity and the norm triangle inequality, with no new
probabilistic assumption.  `InitializationFullEntryCompactifiedHiddenChordEnergy.lean`
then combines it with the common full-entry initial-row envelope to give an
upper squared compactified-chord energy shell.  A future uniform nonlinear
score tail can therefore bound both collapse and explosion in its genuine
diagonal-aware point/chord chart through one deterministic interface.

This closes only the deterministic two-sided transfer.  It does not establish
the continuous nonlinear-score small-ball estimate, a useful sharp initial
envelope at the final schedule, covariance-margin compatibility, or adaptive
stopped-GD transport.  The source remains deliberately unverified under the
implementation-first instruction.

### Implemented next: nonlinear compactified finite-net small-ball transport

`InitializationCompactifiedChordRemainderAmplitudeBound.lean` separates the
compactified quadratic score remainder from the raw full-entry sample.  It
works for a frozen full-entry environment and **any** amplitude vector outside
the common output-amplitude tail, which is the form needed after conditioning.
`InitializationCompactifiedExactScoreSmallBallBridge.lean` then proves the
correct direction for small balls: an exact nonlinear score of radius `u`
forces its source-linear score into radius
`u + sqrt(r * (n^2 A^2 W)^2)`.

`InitializationSourceAmplitudeFiveMinorRestrictedFiniteNetOnGood.lean` adds
the good-set form of the existing finite-net lemma.  Consequently,
`InitializationFullEntryCompactifiedExactFiniteNetTail.lean` combines the
nonlinear reduction with the compactified endpoint mesh while charging the
output-amplitude tail only once.  It gives a literal uniform compactified
endpoint small-ball bound conditional on the existing explicit finite
five-minor covariance certificate.

This is a substantial tail-transport closure, not a proof of the missing
analytic certificate: the positive uniform five-minor floor itself remains
unproved, as do its quantitative inverse-log calibration, compatibility with
the target covariance margin, constant-mode projection tail, and stopped-GD
transport.  All four modules remain source-only under the implementation-first
instruction.

The older roadmap audit still applies: this source-linear finite-net route
cannot be the unconditional provider because its five-minor may vanish when,
for example, the target and output bias vanish.  It is retained only as a
correct conditional transport.  The main-theorem route must instead use the
amplitude-dependent frozen hidden-Taylor candidate and its independent normal
component.

### Implemented next: selected five-row score-energy anti-concentration

`InitializationSelectedScoreEnergyAntiConcentration.lean` supplies the
missing detector between the existing frozen-candidate five-score box tail
and a true full hidden-score energy shell.  If the sum of squares of all
hidden score coordinates is at most `t^2`, any selected five coordinates lie
in the radius-`t` box.  The new theorem composes this elementary fact with the
existing factor-certificate anti-concentration result, without rebuilding its
conditional Gaussian proof or its factorial-tail ledger.

It also specializes to the genuine diagonal-aware compactified chord score:
a factor certificate for five selected rows of one fixed compactified kernel
section gives the explicit fifth-power tail for that score's complete row
energy.  This feeds the first-kick chord-energy transfer directly once the
score is conditioned at that fixed block.

The remaining obstacle is not a bookkeeping lemma: the compactified kernel
section depends on the frozen fixed block.  The candidate conditional law and
five-factor margin must be extended to that environment-dependent section,
then supplied with a uniform positive covariance certificate and a chart
cover.  Those analytic steps, target-margin compatibility, constant-mode
projection tail, and stopped-GD transport remain open.  The new source is
unverified under the implementation-first instruction.

### Implemented next: environment-selected compactified frozen candidate

`InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw.lean`
extends the existing phase/normal Gaussian split to a finite source-section
family selected measurably by the exposed outer-weight environment.  It gives
the exact candidate conditional law, the corresponding fiber covariance
formula, and the same fifth-power small-box estimate under an explicit
uniform factor certificate.  Thus the law-and-transport mechanism now permits
the section to move with the frozen fixed block; it does not replace the
factor certificate by an assumption hidden inside a fixed-section theorem.

The same conditional transport now has its correct eventwise form: a factor
certificate may hold only on a measurable exposed environment/phase event,
and its mapped complement is charged explicitly.  A compact-chart argument
therefore need not assert a false uniform statement over every frozen fiber.

`InitializationEnvironmentDependentCompactifiedChordSection.lean` instantiates
that selector with the literal diagonal-aware compactified chord.  It proves
the raw-sample identity with the decoded inner kernel, fiberwise continuity,
joint environment/source measurability, and the equality of the selected
exact score with the manuscript compactified score.  The generic frozen
candidate therefore has the correct data dependence for this chart.

The remaining analytic tail is now precise: construct a positive general
five-dimensional covariance eigenfamily (or determinant) certificate for
these environment-selected sections on a measurable finite compactified
chart-good event, then calibrate its margin with the Taylor comparison, target
determinant, and common inverse-log failure schedule.  The factor certificate
implemented here is only the diagonal-covariance special case; it should not
be forced when the normal projection produces nonzero off-diagonal covariance.
The constant source-output projection tail and the stopped-GD transport remain
separate unresolved requirements.  The 592-line conditional law module and
182-line compactified-section module are source-only; scoped static hygiene
passed, while Lean/Lake/LSP verification, axiom audit, commit, and push remain
deliberately deferred.

### Implemented next: dynamic candidate-to-exact compactified-score transfer

`InitializationEnvironmentDependentActualScoreAntiConcentration.lean` joins
the dynamic candidate small-box law to the exact nonlinear hidden score on
the factorial hidden-good event.  Its generic theorem pays the explicit
Taylor comparison envelope and the already calibrated factorial-event
complement.  Its compactified specialization proves that the selected
environment-dependent exact family is exactly the manuscript's literal
diagonal-aware compactified chord score; compact fixed-block support supplies
the unit section bound without a new failure charge.

Thus an eventwise dynamic diagonal-factor certificate now gives a fifth-power
tail for the actual compactified scores themselves, rather than only for a
frozen surrogate.  Its selected-five detector also turns that box tail into a
full hidden compactified-score energy small-ball bound.  What remains is
genuinely analytic and quantitative: replace the diagonal special case by a
positive covariance-eigenfamily/determinant margin on a finite chart-good
event, choose one compatible inverse-log schedule, then combine the energy
tail with target/constant-mode control and stopped-GD transport.  This
349-line module is source-only; scoped static hygiene passed and Lean/Lake/LSP
verification remains deferred by instruction.

### Implemented next: general dynamic covariance-eigenfamily bridge

`InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw.lean`
now factors every full environment-selected frozen-score fiber as a
translation of its normal-response Gaussian kernel, and records Gaussianity
of that full fiber.  This is the law-level bridge required for a covariance
argument with nonzero off-diagonal entries; it introduces no coordinatewise
independence assumption.

`InitializationEnvironmentDependentFrozenHiddenTaylorEigenfamilySmallBall.lean`
packages the selected five scores in `EuclideanSpace R (Fin 5)`, reuses the
implemented Hilbert Gaussian eigenfamily small-ball theorem, and integrates
an eventwise covariance-eigenfamily certificate through the exact conditional
law.  Its certificate asks only for the genuine remaining analytic data: a
covariance representation, orthonormal five-eigenfamily, and common positive
eigenvalue floor on a measurable chart-good event.  The resulting
fifth-power box tail charges the chart complement explicitly.

The exact nonlinear transfer is now wired as well:
`measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_covariance_on`
combines that general candidate tail with the factorial Taylor comparison.
It charges precisely the factorial hidden-good complement, the selected
chart-good complement, and the Gaussian fifth-power term.  The next analytic
work is consequently to construct the compactified chord covariance
eigenfamily/determinant margin and calibrate it with the target margin and a
common inverse-log schedule.  The constant source-output projection tail
remains separate.  These additions are source-only; scoped static hygiene
passed, while Lean/Lake/LSP verification, axiom audit, commit, and push remain
deferred under the implementation-first instruction.

The eigenfamily route now also exposes its literal matrix.  The dynamic law
module proves that translation by the tangential response leaves every full
frozen-score covariance equal to the normal-response covariance.  The new
`initializationEnvironmentDependentFrozenCandidateCovarianceMatrix` records
those entries as the product of outer variance, selected coefficient-row Gram,
and projected-covector Gram.  Thus the chart-good analytic task is concretely
a positive determinant/eigenvalue margin for this displayed `5 x 5` matrix;
there is no remaining unspecified covariance normalization.  This additional
matrix identification is source-only and has only the scoped static checks.

The same module now applies the existing finite-five determinant/trace
eigenvalue theorem directly to that matrix.  Given a determinant lower bound
`d` and trace upper bound `T`, it produces the literal Euclidean orthonormal
eigenfamily with floor `d / T^4`; positive semidefiniteness is now derived
from the already-proved Gaussian covariance representation rather than passed
as another chart hypothesis.  The finite Euclidean covariance-bilinear
expansion likewise derives the required linear-combination representation
from the proved coordinate formula.  The remaining chart analysis is only a
measurable determinant/trace margin and its inverse-log probability ledger.
No such rate, positivity of the determinant, or measurability claim for the
chart event has been added.

The covariance matrix's determinant and trace are now measurably represented
using the finite normal-projection Gram selector; the canonical event
`d ≤ det` and `trace ≤ T` is therefore Borel without treating the
environment-dependent Taylor subspace itself as a measurable-valued object.
On that event the Gaussian covariance representation automatically supplies
positive semidefiniteness and the concrete eigenfamily certificate.  The
remaining analytic tail is narrowed to a quantitative positive determinant
floor and a trace ceiling with their common inverse-log complement bound;
chart measurability and PSD are no longer separate inputs.  This remains
source-only pending the deferred targeted Lean checks.

The trace side is also now exact rather than spectral: it is the sum of the
five displayed normal-response variances.  A common per-row bound `T / 5`
immediately supplies the trace ceiling `T`.  Thus the remaining chart
estimate can be formulated entirely through the literal coefficient energies
and normal projected covectors, plus one determinant floor.

The normal projection has now been eliminated from that upper-tail input.
Orthogonal-projection contraction turns the trace ceiling into five bounds
on the literal coefficient energies times the fixed selected covector norms;
the random environment-dependent Taylor subspace therefore appears only in
the determinant lower-bound problem.  This is the economical split: the
trace tail can use row-energy estimates already available for the coefficients,
whereas only nondegeneracy needs new analytic work.  It remains source-only
until the requested deferred targeted Lean verification.

The general candidate small-ball theorem is now specialized to this canonical
determinant/trace event.  Consequently the exact-score transfer can consume a
single Borel event and its complement probability, together with
`sigma^2 <= d / T^4`; it no longer needs separately assembled covariance,
PSD, eigenfamily, or trace certificates.  The remaining analytic deliverable
is therefore sharply stated: prove an inverse-log upper bound for the
complement of that displayed event, with a positive determinant floor and the
coefficient-energy trace ceiling above.

The trace condition has subsequently been removed from even that chart event:
`initializationEnvironmentDependentFrozenCandidateDetEnergyEvent` consists of
the literal determinant floor and the five unprojected coefficient-energy
ceilings.  It is Borel, implies the covariance trace ceiling by orthogonal
projection contraction, and feeds the Gaussian five-score small-ball theorem
directly.  The analytic tail is now exactly a common probability bound for
this determinant-plus-five-energy event; no random-subspace upper-tail or
additional PSD/chart argument remains.  As before, this new source is awaiting
only the explicitly deferred targeted Lean verification.

For the actual selected hidden-output coordinates the covectors have exact
unit Euclidean energy.  The five ceilings in that event consequently simplify
to `outerWeightVariance * sum_k coefficient(i,k)^2 <= T / 5`; this is the
literal row-energy quantity an analytic tail must control, with no hidden
norm factor.

`InitializationEnvironmentDependentFrozenHiddenTaylorEnergyUpper.lean` now
discharges the deterministic part of those five ceilings.  Under a standardized
output-amplitude cap, each selected coefficient energy is at most the cap
squared times the exact frozen residual-section `L²` energy.  The determinant
energy event therefore follows from one determinant floor, that amplitude cap,
and five residual-section bounds.  This leaves only their common probability
estimate (and, independently, the determinant floor); it does not mistake the
deterministic reduction for that missing analytic tail.  Both new modules have
only the permitted static hygiene so far.

### Implemented next: eliminate the residual-section tail from the covariance ledger

The standardized amplitude cap has now been pulled back exactly to the
all-outer-free environment.  Its existing finite Gaussian union bound can
therefore be charged directly after the projected outer-matrix selector,
rather than being hidden in a conditional hypothesis.  The selector itself
now has a named measurability theorem, which permits literal pushforward-event
calculations.

More importantly, `InitializationFrozenHiddenTaylorResidualSectionBound.lean`
proves the economical deterministic bound
`||residual * section||_L2 <= (biasCap + targetCap + n * amplitudeCap) *
sectionCap`.  It uses only the sine bound, normalized source mass one, and
ordinary physical output caps.  Thus no independence or adaptive
concentration assertion is used for the residual section.

`initializationEnvironmentDependentFrozenCandidateRawDetOutputCapEvent` now
packages exactly one covariance determinant floor with those output-bias and
output-amplitude caps.  On deterministic target/section envelopes and an
explicit trace calibration, its raw preimage maps into the Borel
determinant-energy covariance chart.  The corresponding map-complement
bound reduces the candidate small-ball failure to the complement of this raw
event.  Hence, after the already available coordinate Gaussian tails are
charged, the unresolved analytic probability statement is only a positive
determinant lower tail for the dynamic frozen covariance on the capped raw
chart.  This is source-only implementation progress; targeted Lean checks,
axiom audit, commit, and push remain deferred by the implementation-first
instruction.

For the manuscript's compactified chord sections, this reduction is now
connected to the existing full-entry event rather than assumed uniformly:
`mem_initializationEnvironmentDependentCompactifiedDetEnergyEvent_of_fullEntry`
uses its output caps and unit-frequency support to supply the bias, amplitude,
target, and section envelopes.  Thus full entry plus one displayed dynamic
determinant lower bound gives the determinant-energy chart directly.  The
remaining tail must bound failure of that determinant on full entry; the
full-entry/factorial failure is already budgeted separately and must not be
treated as independent of the determinant.

The corresponding pushforward complement inequality is also now present:
the compactified covariance-chart failure is at most the full-entry failure
plus the literal event that the displayed dynamic covariance determinant is
below its threshold.  Consequently there is no remaining uncharged trace,
residual-section, amplitude, bias, or frequency-tail term in this route.

### Implemented next: localize the covariance chart to avoid a duplicate entry charge

The conditional Gaussian small-ball transport now has a localized form: if a
raw comparison-good event lies in the covariance chart except on an explicit
bad event, the candidate small ball on that good event costs only the bad
event plus the Gaussian box term.  The perturbative five-coordinate transfer
was likewise sharpened to retain the candidate box on the factorial good
event.  These are general reusable measure-theoretic lemmas, not an
independence claim about the adaptive phase.

Their compactified specialization gives one source-level inequality for the
literal exact five selected chord scores.  Its right side is exactly the
already-calibrated factorial-good-event failure, the literal dynamic
covariance determinant lower tail, and the explicit five-dimensional
Gaussian box factor.  In particular, full-entry failure is no longer charged
both through the Taylor-comparison good-event complement and again through a
covariance-chart pushforward.  The unresolved analytic theorem remains the
same adaptive determinant lower-tail bound on that displayed covariance; no
such concentration, compatibility, or inverse-log calibration has been
asserted.  All of this remains source-only until the deferred targeted Lean
verification is authorized.

### Implemented next: four-charge strict-reference probability assembly

The strict-reference/direct-Taylor branch now has a single final
probability-to-hitting wrapper.  It composes the existing lower bound for the
intersection of its projected-high shell, initial-amplitude cap, strict
complement tail, and reference-determinant event with the already formalized
eventwise paper-horizon capture.  Thus a caller supplies the four literal tail
bounds and the deterministic capture hypotheses once, and obtains the exact
initialized paper-horizon hitting probability with their sum as failure.
This only removes duplicate final bookkeeping: the high-shell, strict
complement, determinant, scalar-calibration, and stopped-candidate inputs are
still explicit obligations.  It is source-only, with only static hygiene run
under the implementation-first instruction.

### Implemented next: derive the direct H10 logarithmic horizon from entry energy

The direct-Taylor `H^10` route no longer requires a separate pointwise
paper-horizon-to-logarithmic-horizon hypothesis.  Its common high-shell event
already contains full entry.  On the nontrivial branch where post-entry loss
exceeds the target tolerance, the existing full-entry energy cap monotonically
controls the actual paper horizon, and the standard ceiling comparison turns
one deterministic scalar budget at that cap into the fixed logarithmic
horizon.  On the time-zero capture branch, the new theorem stops immediately
without charging or comparing a paper horizon.  This is only a bookkeeping
reduction: the eventwise H10 hitting proof, its determinant and shell tails,
and the one displayed scalar horizon inequality all remain explicit.  The
addition is source-only pending the deferred targeted Lean checks.

### Implemented next: export prefix geometry with the hitting conclusion

`StoppedTrajectoryPrefix.lean` and `StoppedTrajectoryRegion.lean` now export
the exponential decay bound of their already proved finite contraction
certificates.  Any route which supplies local half descent or stopped-region
half descent, local PL, and the finite stopped-radius budget can obtain the
manuscript's post-entry geometric estimate through that same prefix; it no
longer needs a parallel scalar induction merely to state the decay conclusion.
The results are deliberately prefix-scoped and do not claim decay after the
first-hitting horizon.  They are source-only pending the deferred targeted
Lean verification.

At the initialized interface, the nontrivial `E > epsilon` branch now
exports this same exponential bound directly from the first-kick
capture-or-PL alternative and strictly-positive-time stopped-region PL field.
Thus the time-zero capture branch and the geometric-decay branch are separated
exactly as in the manuscript, without requiring the latter to manufacture a
PL estimate when the target has already been reached.

Finally, `InitializedMMNNStoppedRegionCertificate` exports that decay on its
own good event.  The conditional main-theorem bridge can now state both the
paper-horizon hit and the post-entry geometric estimate on one literal event;
only construction and probability control of that event remain external to
the deterministic certificate layer.

The literal event is now named
`initializedMMNNPostEntryPaperGeometricEvent`, and the stopped-region
certificate maps its existing good event into its intersection with
`initializedMMNNPaperFirstHittingEvent`.  Its one probability bound therefore
controls both manuscript conclusions on the same samples, not merely two
separately high-probability statements.  This closes deterministic final-event
bookkeeping only; the adaptive covariance tail, scalar calibration, and
construction of a quantitative stopped-region certificate remain open.

`InitializationStoppedDynamicsCalibrationLedger.lean` now carries that same
event through the fixed logarithmic-horizon selector.  Its joint theorem gives
the manuscript-shaped pair: hitting by the selected power-log horizon and,
when the entry loss exceeds the tolerance, geometric decay on every paper-prefix
time.  The scalar logarithmic budget is still a displayed hypothesis and the
probability is still exactly that of the stopped-region certificate's good
event; no tail comparison or trajectory property has been inferred from it.

### Analytic-tail audit: the remaining covariance margin is not a library lemma

The installed Lean `4.34.0-rc2` Mathlib contains no Carbery--Wright or other
multivariate polynomial anti-concentration theorem applicable to the adaptive
determinant.  The existing point-kernel row-Hoeffding modules already do the
legitimate finite-row work: they concentrate a truncated row Gram around its
fiber mean and, given a fiberwise determinant margin, transport the resulting
determinant tail through the conditional row law.  That Gram is an auxiliary
source-initialization object, however, not the literal compactified
environment-dependent frozen covariance used by the current five-score route.

Accordingly, the economical next analytic lemma is not another Hoeffding
union or a generic polynomial-small-ball placeholder.  It must define a
measurable environment event on which the displayed frozen covariance has a
uniform positive determinant margin, prove an inverse-log bound for that
event's complement by a model-specific comparison, and then use the existing
localized conditional Gaussian small-ball transport.  This preserves the
dependence between the selected candidate and its outer-weight environment;
neither leave-one-out nor unconditional row independence is valid here.

### Implemented next: Schur-product determinant reduction for the literal adaptive covariance

`InitializationEnvironmentDependentFrozenHiddenTaylorSchurMargin.lean` now
uses Mathlib's standard `Matrix.PosSemidef.hadamard` theorem to expose a
strictly weaker and more economical deterministic route to the missing
adaptive determinant margin. The literal five-score covariance is written
exactly as the outer-weight variance times the Hadamard product of (i) its
five-by-five coefficient-row Gram and (ii) the Gram of its five
environment-selected normal-projected covectors.

The new theorem
`initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_det_lower_of_schur_margin`
requires only a coefficient-Gram spectral floor
`A - a I >= 0` and five diagonal normal floors `||q_i||^2 >= b`. It then
derives the concrete determinant floor
`((outerWeightVariance r) * a * b)^5` by decomposing
`A ⊙ B = a * diagonal(B) + (A - a I) ⊙ B`, applying the Schur product theorem
to the positive-semidefinite remainder, and invoking the existing finite
five-dimensional quadratic-margin-to-determinant lemma. In particular, no
pairwise orthogonality of coefficient rows or moving normal projections is
assumed.

The same source composes this determinant bound with the existing
coefficient-energy trace bound and conditional Gaussian eigenfamily
constructor. Thus, on any selected event carrying those two Schur margins and
the already standard row-energy ceilings,
`hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_schur_margin`
directly provides the five-score small-ball certificate. No extra covariance
or random-subspace upper-tail condition is introduced at this join.

The coefficient spectral premise is not a new analytic object either:
`initializationEnvironmentDependentFrozenCandidateCoefficientGram_shift_posSemidef`
derives it from the standard finite five-by-five determinant/trace margin
already used throughout the repository. Consequently
`initializationEnvironmentDependentFrozenCandidateCovariance_det_lower_of_coeff_det_trace`
reduces the literal covariance determinant to a coefficient determinant,
coefficient trace, and the five normal diagonal floors. This is the smallest
valid certificate decomposition presently available.

This does **not** prove either lower-tail estimate. The remaining analytic
task is now more sharply split: establish an inverse-log common event for the
coefficient spectral floor and the five literal normal-projection diagonal
floors, while retaining their common adaptive environment. This source-only
addition has not been Lean-checked under the active implementation-first
instruction.

### Implemented next: direct H10 geometry on the logarithmic hitting event

The direct-Taylor actual-covariance high-shell route now exports its finite
stopped-prefix exponential loss bound, first with the literal energy and
radius inputs and then with the canonical full-entry energy and paper radius.
The latter derives the radius budget only on the branch `E > epsilon`, which
is exactly the branch where the manuscript requests geometric decay.

The fixed logarithmic-horizon probability bridge now transports both results
at once: on the same high-shell samples it gives the selected logarithmic
first hit and the paper-prefix exponential estimate.  The high-shell lower
tail, scalar budget, and all covariance-margin hypotheses remain explicit;
this is deterministic/probabilistic event wiring, not a claim that the
adaptive determinant tail has been proved.

The implementation now has a direct canonical endpoint:
`measureReal_directTaylorH10HighShell_sourceHitting_and_geometric_canonical`.
It consumes precisely the existing high-shell lower probability (so the
relative-band tail can be used without a second failure allocation), the
canonical stopped-prefix scalars, and the energy-cap horizon inequality with
one unit for the ceiling and one for the first-kick index shift.  Its
conclusion is one measure lower bound for the intersection of a
manuscript-indexed fixed-log hit,
`initializedMMNNSourcePaperGeometricEvent`, and
`initializedMMNNSourceEnergyCapEvent` at the full-entry energy cap.  These
are exact reindexings through `m = t + 1`, so the stated decay exponent is
the manuscript's `m - 1`, not an off-by-one post-entry surrogate.  The
time-zero captured case remains separate inside the inclusion, so no
artificial bound on its paper horizon or use of a union bound is introduced.
This closes the source-level route from any literal relative-band high-shell
estimate to all three manuscript conclusions; proving a feasible common
parameter choice and target-checking these edited Lean files are still
outstanding.

### Implemented next: common logarithmic H10 determinant data enters the actual shell ledger

`InitializationLogarithmicRankDirectTaylorH10CommonShellProbability.lean`
now instantiates the literal direct-Taylor actual-covariance high-shell
probability ledger with the existing common logarithmic-rank source and target
determinant-tail package.  The new theorem
`measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_of_commonShellData`
uses the standard algebraic calibration
`directTaylorH10SourceShell_smallBallThreshold_eq` to identify the source
five-row determinant threshold with its conditional Gaussian small-ball
threshold.  It then supplies the ledger's source row-tail and target-reference
determinant-tail charges directly by their two inverse-logarithmic bounds.

Consequently, the direct H10 probability conclusion no longer carries an
abstract source-row failure or target-determinant failure parameter at a
manuscript logarithmic rank.  Its only determinant-side inputs are the named
`directTaylorH10SourceShellCalibrationData` and
`directTaylorH10TargetDeterminantTailData`, which are already jointly
eventually available whenever the target has positive centered energy.

This is deliberately a substitution bridge rather than a spurious tail proof.
The continuous residual-shell small-ball charge, the Cauchy/H10 scale bounds,
the full-entry budget, and the feasibility of one positive remaining failure
margin are still displayed hypotheses.  In particular, it does not address
the adaptive environment-dependent covariance-margin tail or stopped-GD
transport.  The 145-line source addition has only undergone scoped static
hygiene; Lean/Lake/LSP verification remains deferred under the active
implementation-first instruction.

### Implemented next: deterministic normal-coordinate mass for the adaptive phase space

`InitializationOuterWeightNormalProjectionCoordinateTrace.lean` now removes a
dimension-counting ambiguity from the adaptive covariance tail.  The literal
hidden-Taylor phase space is the range of an `(M + 1)`-column matrix, hence has
dimension at most `M + 1`.  Using the existing orthogonal-complement and trace
theorems from Mathlib, the module proves that the squared normal-projection
norms of the standard `r` coordinate covectors sum exactly to the dimension of
the normal complement, and therefore are at least `r - (M + 1)` in total.

At the concrete width condition `2 * (M + 3) < r`, the same source now uses a
single reusable finite-sum pigeonhole lemma to select five *distinct*
coordinate covectors with squared normal-projection norm strictly above
`1 / 2`.  Consequently the five normal diagonal floors required by the Schur
certificate are no longer an analytic lower-tail problem: they are a
deterministic consequence of the phase rank bound.

The selection is intentionally only pointwise.  The later probability
argument must keep it valid by partitioning the environment into the finitely
many fixed coordinate charts and integrating there; it must not treat the
selected coordinate map as independent of its environment.  Thus this module
does not claim that finite-atlas transport, a coefficient spectral margin, an
adaptive determinant tail, or a small-ball result.  It supplies the exact
standard rank/trace and five-coordinate prerequisite, source-only and awaiting
the explicitly deferred targeted Lean verification.

### Implemented next: finite measurable atlas for the normal-coordinate floors

`InitializationOuterWeightNormalProjectionCoordinateCharts.lean` converts the
pointwise five-coordinate witness into a finite measurable atlas.  The
normal-projector diagonal is first identified exactly with the squared norm of
the corresponding normal projected coordinate.  Thus each fixed map
`a : Fin 5 -> Fin r` defines a Borel chart on which all five specified normal
diagonal masses exceed `1 / 2`.

The rank condition `2 * (M + 3) < r` gives a cover of the entire exposed
environment space by the union of those charts.  The indexing type is finite,
so downstream conditional Gaussian estimates can first work on a *fixed*
tuple and then sum the resulting charges across the atlas.  This removes the
invalid step of treating a coordinate tuple selected from the environment as
though it had been fixed before conditioning.

The atlas only resolves the normal diagonal part of the Schur certificate.  A
future transport lemma must combine a fixed-chart covariance estimate with the
finite union without discarding the common environment; coefficient spectral
control, the compactified-score analytic estimate, and the final small-ball
and dynamics steps remain open.  This implementation is source-only pending
the requested targeted Lean verification.

### Implemented next: fixed-chart Schur certificate with deterministic normal floors

`InitializationOuterWeightNormalProjectionCoordinateChartSchurMargin.lean`
defines the five coordinate covectors attached to a fixed chart and proves
that their literal adaptive normal covectors are exactly the corresponding
normal-projected Euclidean basis vectors.  Consequently a chart membership
discharges all five `1 / 2` normal-square lower floors of the existing Schur
covariance certificate automatically.

The module also lifts the finite atlas to the full environment-and-exposed-
phase conditioning space and proves that it still covers that space.  Its
certificate adapter leaves only two genuine chart-local hypotheses: the
coefficient Gram spectral floor and the already standard coefficient-energy
ceiling.  This is the economical form needed for a later finite-union
conditional-tail transport; no coordinate is selected after conditioning.

The remaining work is still substantial: establish one coefficient spectral
event compatible with the full conditioning environment, prove its
inverse-logarithmic charge on all fixed charts, integrate those charges over
the finite atlas, and supply the compactified-score analytic lower estimate.
As throughout this current implementation-first pass, the additions have not
been Lean/Lake/LSP verified.

### Implemented next: disjoint measurable normal-chart partition

`InitializationOuterWeightNormalProjectionCoordinateChartPartition.lean`
enumerates the finite five-coordinate charts and refines them using the
standard Mathlib `disjointed` construction.  The resulting natural-indexed
strata are measurable, pairwise disjoint, remain inside their associated
fixed chart, cover the whole environment under the same rank condition, and
are empty beyond the finite chart count.

This refinement is essential for an economical tail argument.  A direct union
bound over all ordered tuples would spend a factor of `r^5`; on disjoint
strata, a uniform conditional small-ball bound can instead be integrated with
the stratum masses and paid once.  The next transport module must retain that
measure factor rather than applying the older complement-charge interface
separately to every chart.

This is still only the chart geometry and measurable partition.  It does not
yet prove the coefficient spectral event, a weighted conditional small-ball
integration, or the compactified-score lower bound, and is source-only under
the deferred-verification instruction.

### Implemented next: chart-mass weighted conditional small-ball transport

`InitializationEnvironmentDependentFrozenHiddenTaylorWeightedSmallBall.lean`
adds the missing measure-theoretic form of the existing covariance
small-ball estimate.  On a measurable chart it bounds the Euclidean
five-score ball, and then the coordinatewise five-score box, by the usual
Gaussian small-ball factor *times the pushed-forward mass of that chart*.
It reuses Mathlib's `HasCondDistrib.measure_inter_preimage_le_mul`; no new
Gaussian inequality is introduced.

The same module packages the elementary disjoint-cover summation lemma: if
the local charge is at most `c * mass(stratum)` on pairwise disjoint
measurable strata, then their union costs only `c`.  Together with the new
partition this removes the otherwise fatal `r^5` chart-union loss.  The
stratum-specific Schur adapter in
`InitializationOuterWeightNormalProjectionCoordinateChartStratumSchurMargin.lean`
supplies the required covariance certificate on each fixed stratum, with its
normal floors again discharged deterministically.

What remains is now narrow and explicit: a uniform coefficient Gram spectral
floor and coefficient-energy ceiling on the disjoint strata, followed by one
application of this weighted transport to the actual compactified score
sections.  The analytic compactified-score comparison and GD propagation are
still separate open obligations.  These source additions are not yet Lean
verified under the requested implementation-first policy.

### Implemented next: coefficient interface reduced to determinant and trace

The stratum Schur adapter now has a second entry point,
`hasEnvFrozenCandidateCert_normalChartStratum_of_coeff_det_trace`.  It uses
the existing Mathlib-backed finite five-by-five spectral theorem to turn a
coefficient Gram determinant lower bound and trace upper bound into the PSD
coefficient floor required by the Schur argument.  Thus no new spectral-tail
or eigenvalue argument is required.

For a genuinely non-replicated five-section family, the unresolved
coefficient task is to prove, on the common exposed environment, a determinant
floor and trace ceiling for the literal coefficient Gram.  There is currently
no implemented theorem in this repository that yields that adaptive tail, so
it remains an explicit analytic obligation rather than an unsupported
completion claim.  The normal floors, finite chart selection, and measure
transport no longer contribute an additional lower-tail requirement on that
generic branch.  The source-specific replicated-section obstruction is
recorded below.

### Implemented next: actual-score transfer over the disjoint normal atlas

`InitializationEnvironmentDependentActualNormalCoordinateAtlasSmallBall.lean`
now transfers the disjoint normal-coordinate candidate atlas to the literal
environment-dependent hidden-kick score.  On each stratum it identifies the
standard coordinate covector with the covector used by the conditional frozen
candidate, applies the already proved pointwise factorial-Cauchy Taylor
comparison, and enlarges the selected five-score box by its explicit error
envelope.

The resulting probability bound pays exactly the factorial-good-event
complement plus the single weighted five-dimensional Gaussian box charge.
It does not sum fixed-chart bounds and therefore does not restore the
otherwise fatal `r^5` factor.  It is still conditional on the literal
coefficient-Gram determinant/trace and energy inputs on every disjoint
stratum.  It also reuses the standard finite selected-row energy detector in
its stratum-adaptive form and specializes the resulting full-energy event to
the literal compactified chord score.  Establishing the adaptive inputs,
specializing them to the compactified source score with a useful common rate,
and closing the stopped GD transport remain open.  This 219-line source-only
module has had scoped static hygiene only; targeted Lean verification remains
deferred by the active implementation-first instruction.

### Correction: replicated compactified sections make the coefficient Gram singular

`InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionRankOne.lean`
now proves the relevant structural obstruction.  If the five selected source
sections agree, the coefficient-Gram rows agree and its five-by-five
determinant is zero.  The literal compactified chord family is exactly such a
replicated family, so its coefficient-Gram determinant is identically zero at
every exposed environment and phase.

Consequently the generic coefficient-determinant/trace atlas cannot be
specialized to the compactified source score, despite being a valid conditional
result for distinct section families.  The economic replacement must lower
bound the determinant of the **normal-coordinate Gram** itself (using a
five-dimensional volume/principal-minor selection from the high-dimensional
normal projection), together with one scalar coefficient-energy floor.  A
mere collection of five normal diagonal floors is insufficient.  This is a
genuine route correction, not a completed analytic tail; the new 61-line
obstruction module has only scoped static hygiene under the active
implementation-first instruction.

### Implemented next: exact replicated-section covariance factorization

`InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionNormalGram.lean`
now supplies the replacement algebra.  For any replicated five-section
family, it identifies every coefficient-Gram entry with one scalar squared
coefficient energy and proves that the literal adaptive covariance equals
the outer variance times that energy times the normal-coordinate Gram.  Its
determinant is therefore exactly

\[
  (\mathsf{var}_{\rm out}\,E_{\rm coeff})^5
  \det\operatorname{Gram}(q_1,\ldots,q_5).
\]

Thus a normal-Gram determinant floor immediately yields the corresponding
literal covariance determinant floor; this is the valid source-specific
interface for the compactified chord family.  The remaining analytic work is
now sharply divided into: a scalar frozen coefficient-energy floor, a finite
measurable normal-coordinate **volume** atlas with a positive Gram-determinant
floor, and their common probability calibration.  The 119-line source-only
module has passed scoped static hygiene only; no Lean/Lake/LSP verification
has run under the active implementation-first instruction.

### Implemented next: measurable fixed normal-coordinate volume charts

`InitializationOuterWeightNormalProjectionCoordinateVolumeCharts.lean` now
defines, for every fixed five-coordinate tuple, the Gram matrix of its normal
projections and the chart on which its determinant exceeds a prescribed
threshold.  It proves the normal projections, Gram matrix, determinant, and
each threshold chart measurable by reusing the existing measurable normal
projection matrix.

Most importantly, it identifies this determinant with the normal Gram in the
conditional frozen-candidate covariance.  Thus the normal-volume event needed
by the replicated-section factorization is literally a finite measurable
coordinate-chart event; no subspace-valued measurability assertion is hidden.
The remaining geometric proof is the quantitative finite-cover statement: at
the required normal dimension, one fixed tuple must have a determinant bounded
below by an explicit positive width-dependent constant.  The new 134-line
module has scoped static hygiene only; Lean/Lake/LSP verification remains
deferred by the implementation-first instruction.

### Implemented next: qualitative positive-volume normal atlas

`InitializationOuterWeightNormalProjectionCoordinatePositiveVolume.lean`
now discharges the missing *qualitative* part of that finite-cover statement.
It first proves a reusable finite-dimensional selector: any finite family
whose span has rank at least five contains five distinct linearly independent
members.  Applied to the normal projections of the Euclidean coordinate
basis, the standard identity
`range(starProjection) = normalSubspace` shows that a hidden-Taylor normal
space of dimension at least five has an injective coordinate tuple with a
strictly positive five-by-five normal Gram determinant.  Mathlib's
`Matrix.posDef_gram_of_linearIndependent` gives positivity directly, avoiding
a bespoke Cauchy--Binet development.

At `2 * (M + 3) < r`, the existing phase-dimension bound supplies the needed
normal dimension, so the new source proves that the finite union of strict
positive-volume coordinate charts covers every exposed environment.  Each
chart is Borel.  This is deliberately only a qualitative atlas: it proves
that the replicated compactified-section covariance is not structurally
singular in the normal directions, but it does **not** provide the uniform
determinant floor or inverse-logarithmic tail rate needed by the Gaussian
small-ball and final theorem.  The 136-line source addition has only static
hygiene checks; Lean verification remains deferred by instruction.

### Implemented next: canonical zero-cutoff common-shell ledger

`InitializationLogarithmicRankDirectTaylorH10ZeroCutoffCommonShellProbability.lean`
specializes the direct-Taylor `H^10` covariance high-shell probability ledger
at the manuscript logarithmic rank.  It combines the existing common source
five-row and target-reference determinant tails with the canonical
mesh-resolved Cauchy degree at strict cutoff zero.  Consequently the old free
Cauchy-envelope scale inequality and its elementary raw Cauchy-budget
premises are no longer assumptions of this probability interface.

The theorem still displays the independent mesh tolerance, inverse-log tail
exponents, residual small-ball radius, and all first-kick/dynamical scalar
conditions.  It does not address the distinct compactified replicated-section
normal-volume tail above, so it is an analytic-tail simplification rather than
a claim that the unconditional main theorem is complete.  The new 131-line
source-only module has scoped static hygiene only; Lean/Lake verification
remains deferred under the implementation-first instruction.

### Implemented next: common-section normal-volume covariance certificate

`InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionCertificate.lean`
connects the replicated-section covariance factorization to the established
conditional Gaussian five-score certificate.  On any fixed conditioning event,
a scalar coefficient-energy lower floor and a normal-coordinate Gram
determinant floor give the literal covariance determinant lower bound; together
with a trace ceiling they produce the standard covariance eigenfamily
certificate.  Its coordinate-volume specialization uses precisely the Borel
normal charts already constructed above, and a final specialization supplies
the exact replicated compactified-chord family with its existing continuity
and joint measurability facts.

This closes an interface gap in the compactified branch without concealing the
hard estimates: a quantitative normal-volume threshold, compatible scalar
coefficient-energy lower and upper tails, and their common inverse-logarithmic
calibration are still needed.  The new 166-line source-only module has scoped
static hygiene only; Lean/Lake verification remains deferred by instruction.

### Implemented next: projector determinant core for the volume route

`InitializationOuterWeightNormalProjectionPrincipalMinors.lean` now packages
the algebraic identity behind the intended quantitative normal-volume bound.
For any finite-dimensional real projection onto a subspace `p`, it proves

\[
  \det(I+tP)=(1+t)^{\dim p}
\]

by reusing Mathlib's exact decomposition of a projection as a conjugate of
`prodMap id 0`, followed by determinant invariance under conjugation and the
product-map determinant formula.  This is the economic replacement for a new
spectral-theorem development.

The same module now lifts the identity to `det (I + X P)` by equality on the
infinite scalar evaluation set and applies Mathlib's existing principal-minor
coefficient theorem at degree five.  Thus the degree-five principal minors of
a finite projection already sum to `choose (finrank p) 5`; a finite
largest-term argument now extracts one principal minor whose value is at least
that total divided by `choose r 5`.  What remains is the normal-projection
specialization identifying these minors with coordinate Gram determinants,
followed by the explicit `1 / 32` rank-threshold arithmetic and the scalar
coefficient-energy tails.  The new 131-line source-only module has scoped
static hygiene only; Lean/Lake/LSP verification remains deferred under the
implementation-first instruction.

### Implemented next: normal-projection specialization of the minor identity

`InitializationOuterWeightNormalProjectionPrincipalMinors.lean` now carries
the generic projector calculation through the concrete normal coordinate
matrix.  Since that matrix is definitionally the `toMatrix'` of the Euclidean
conjugate of the star projection onto `Vᗮ`, `Matrix.toLin'_toMatrix'` gives its
projection structure onto the coordinate image of `Vᗮ`.  The Euclidean linear
equivalence preserves that image's finrank, so the source now proves the exact
identity

\[
  \sum_{|S|=5}\det(P_{S,S})=\binom{\dim V^\perp}{5}
\]

for the actual normal projection matrix, without introducing a spectral
decomposition or a new rank theory.

The remaining finite step is now isolated: identify each principal submatrix
with the corresponding normal-coordinate Gram matrix, reindex a cardinality-
five finite set by `Fin 5`, and prove the elementary `1 / 32` binomial-ratio
bound from the manuscript rank hypothesis.  The scalar common-section energy
tails and the nonlinear stopped-GD closure remain separate analytic gaps.  The
current 179-line module has undergone source-only static hygiene; Lean/Lake/LSP
checking and axiom auditing remain intentionally deferred under the active
implementation-first instruction.

### Implemented next: fixed `Fin 5` normal-volume selector

The same principal-minor module now identifies every normal principal
submatrix with the Gram matrix of its projected coordinate family.  Mathlib's
`Finset.orderIsoOfFin` reindexes the selected cardinality-five set by `Fin 5`,
and `Matrix.det_reindex_self` preserves its determinant.  Consequently the
source provides an injective tuple `a : Fin 5 → Fin r` satisfying

\[
  \binom{\dim V^\perp}{5}
  \leq \binom r5\,
    \det\operatorname{Gram}(P e_{a(1)},\ldots,P e_{a(5)}).
\]

This is the exact fixed-coordinate quantitative selector required by the
compactified common-section covariance certificate.  It avoids both a new
spectral decomposition and a measurable adaptive coordinate selection.

The remaining geometric arithmetic is now only the explicit natural-number
estimate `choose r 5 ≤ 32 * choose (dim Vᗮ) 5` under the manuscript rank
hypothesis; combining it with the displayed selector gives the intended
`1 / 32` normal-Gram floor.  The independent scalar coefficient-energy tail,
its common inverse-log calibration, and the nonlinear stopped-GD closure are
still open.  The module is currently 276 source lines; static hygiene only has
run, with Lean/Lake/LSP checking and axiom auditing intentionally deferred.

### Implemented next: explicit `1 / 32` normal-volume atlas

The principal-minor route now includes the elementary natural-number estimate
used by the manuscript threshold.  It expands two descending factorials of
order five, bounds each numerator factor by twice its counterpart, and cancels
`5!`; hence `choose (2d - 5) 5 ≤ 32 * choose d 5`.  The phase-rank bound and
`2 * (M + 3) < r` imply `r + 5 ≤ 2 * dim(Vᗮ)`, so the fixed selector now gives
a coordinate tuple whose normal Gram determinant is at least `1 / 32`.

Finally, this lower bound is expressed using the pre-existing Borel
normal-coordinate volume charts, proving that their finite union at threshold
`1 / 32` covers every exposed environment.  This completes the planned
finite-dimensional geometric component of the replicated common-section
route.  It does not supply the missing scalar coefficient-energy tail,
probability calibration, nonlinear compactified comparison, or final
stopped-GD closure.  The principal-minor module is now 390 source lines and
has only source-level static hygiene; Lean/Lake/LSP checking and axiom auditing
remain deferred under the active implementation-first instruction.

### Implemented next: disjoint quantitative normal-volume partition

`InitializationOuterWeightNormalProjectionCoordinateVolumePartition.lean`
now refines the overlapping finite family of fixed normal-volume charts by
`disjointed`.  It reuses the existing finite enumeration of ordered
five-coordinate tuples, proves every resulting stratum and its
environment-and-phase lift measurable, and proves pairwise disjointness.
Each stratum stays inside its assigned volume chart.

At the already established threshold `1 / 32`, the lifted finite strata cover
the entire conditioning space under `2 * (M + 3) < r`.  This is the exact
measure-theoretic form needed by chart-mass-weighted conditional integration:
finite coordinates are selected before the conditional Gaussian draw, so the
eventual small-ball charge is not multiplied by the number of coordinate
tuples.  The new module is 222 source lines and has only scoped static hygiene;
no Lean/Lake/LSP check or axiom audit has run.

### Implemented next: common-section volume-atlas small-ball interface

`InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionVolumeAtlasSmallBall.lean`
connects the replicated-section covariance factorization to that disjoint
volume partition.  On any measurable conditioning event with a scalar common
coefficient-energy floor and a selected-coordinate covariance trace ceiling,
each `1 / 32` volume stratum receives the existing conditional Gaussian
certificate.  The chart-mass-weighted transport then sums the strata into one
five-score small-ball charge, with no `r^5` factor.  A final specialization is
provided for the literal compactified-chord family.

This leaves the actual analytic bottleneck explicit rather than hidden in a
certificate premise.  The closest existing cosine-Chernoff result is only for
a fixed environment, phase, and test section; the realized compactified
residual section depends on the same output amplitudes, so substituting it is
circular.  A residual `L²` lower shell alone is likewise insufficient because
it does not lower bound the amplitude-weighted cosine covariance.  The
economical remaining proof path is therefore to condition on the
non-amplitude variables, establish operator concentration for the weighted
covariance on a finite-rank compressed source class, and then combine that
with the manuscript's uniform five-singular margin and two-dimensional chord
mesh.  A naive net over the raw amplitude-dependent residual class has
prohibitive entropy and is not a valid replacement.  The new module is 220
source lines and has only scoped static hygiene; Lean/Lake/LSP checking and
axiom auditing remain deferred by the implementation-first instruction.

### Implemented next: measurable common coefficient-energy band

`InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionEnergyEvent.lean`
now proves measurability of the literal scalar coefficient energy and defines
the Borel event on which it lies between explicit lower and upper thresholds.
The event exposes its floor and ceiling by direct membership lemmas, matching
the conditioning-event interface consumed by the common-section volume atlas.
This is intentionally not an anti-concentration claim: it makes the exact
random quantity and the required eventual failure probability auditable.  The
new module is 91 source lines and has only scoped static hygiene; Lean/Lake/LSP
checking and axiom auditing remain deferred.

### Implemented next: actual-score common-section volume-atlas handoff

`InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall.lean`
transports the conditional frozen common-section atlas through the existing
factorial Taylor comparison.  The adaptive actual five-score box remains
restricted to the supplied energy event `G`; its measure is bounded by the
factorial-good-event complement plus the same single fifth-power Gaussian box
charge.  Thus no coordinate-atlas cardinality factor is reintroduced during
the nonlinear transfer.

The accompanying detector says that a full hidden-row-energy small ball,
intersected with the preimage of `G`, forces that actual atlas box.  Its
compactified-chord specialization gives the precise endpoint to which the
missing analytic tail must connect.  The only unaccounted probability mass in
this route is now the scalar conditioning complement `P(X notin G)`, together
with the already separate factorial comparison complement.  Proving the first
term requires the conditional finite-rank weighted-covariance concentration
argument described above; the interface does not claim it.  The new module is
215 source lines and has only source-level static hygiene.  Lean/Lake/LSP
checking and axiom auditing remain intentionally deferred.

### Corrected and tightened: scalar common-energy endpoint

The generic common-section volume atlas now carries its necessary replicated-
section hypothesis explicitly.  Equality of the five sections is no longer
silently discharged by reflexivity except in the literal compactified-chord
specialization, where it is definitionally true.  This prevents the generic
statement from claiming a rank-one covariance factorization for unrelated
five-section families.

The scalar energy ceiling also supplies the covariance trace ceiling
automatically: for unit coordinate covectors, projection contraction bounds
the trace by five times the outer-weight variance times the common energy.
Consequently the actual atlas consumes only a two-sided common-energy event,
not a separate trace event.  Finally, the selected-row detector has an
unconditional form which charges the preimage complement of that event
exactly once.  The compactified-chord endpoint is therefore

\[
 \Pr\{\text{full score energy}\le t^2\}
 \le \Pr\{X\notin G\}
   +\Pr\{\text{factorial comparison fails}\}
   +\text{one five-dimensional Gaussian box charge}.
\]

This is a reduction, not the missing tail proof: the remaining first term is
the conditional finite-rank weighted-covariance concentration theorem for
the amplitude-dependent residual section.  The actual-score module is now
293 source lines, the scalar-normal-Gram module 146, and the frozen
volume-atlas module 363.  Scoped static hygiene only has run; Lean/Lake/LSP
checking and axiom auditing remain deferred under the implementation-first
instruction.

### Implemented next: exact compactified energy-band probability ledger

`measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand`
is an unverified source-level specialization of the actual common-section
volume atlas to the literal Borel band

\[
 G=\{E_{\rm common}\in[\texttt{energyFloor},\texttt{energyCeiling}]\}.
\]

For a fixed compactified chord its declared conclusion is the exact
three-charge reduction

\[
 \Pr\{\text{score energy}\le t^2\}
 \le \Pr\{X\notin G\}
   +\Pr\{\text{factorial comparison fails}\}
   +Q_5(t+\varepsilon),
\]

where the second term is discharged by the existing calibrated factorial
bound and `Q_5` is the one five-dimensional Gaussian-box charge.  Thus the
only new probabilistic premise needed at this exact endpoint is a tail for
the *literal preimage* `X ⁻¹' G`; neither a coordinate-atlas cardinality nor
an extra conditioning complement is present.  The argument keeps the needed
assumption `0 ≤ t` explicit: nonnegativity of the Taylor-inflated radius does
not imply it.

The subsequent source audit tightens the analytic boundary.  In the current
frozen definitions the exposed outer-weight environment retains the output
amplitudes, and the common coefficient is an amplitude times an integral
against a residual containing the same full amplitude sum.  Therefore the
literal band energy is a coupled Gaussian-chaos quantity.  The existing
fixed-direction weighted-square Chernoff and finite-net bounds cannot be
applied rowwise to it, and a bare Hilbert--Schmidt Bernstein invocation is
not yet licensed by the current conditioning interface.  A valid economic
route must first factor the cosine-feature/operator data through the complete
non-amplitude environment (or prove an equivalent deterministic-weight
comparison), then establish a uniform operator/chaos bound before choosing
the residual section.  This is the missing non-circular analytic theorem;
the new ledger does not claim it.

The fixed-pair endpoint is also not the main theorem: it still needs the
two-dimensional compactified chord mesh and continuity transfer, a bridge
from lower score energy to a stopped-ball covariance/PL margin, and the
actual initialized stopped-GD certificate.  The new source is unverified:
only static hygiene has been run under the implementation-first instruction.

### Implemented next: non-amplitude factorization of frozen features

`InitializationFrozenHiddenTaylorCosineNonAmplitudeInvariance.lean` is an
unverified source-level factorization module.  It proves only that the frozen
hidden-Taylor phase and its sine and cosine features at a raw sample agree
with their values at the canonical lift of that sample's complete
non-amplitude environment.  The proof uses exact equality of the fixed,
hidden-bias, and hidden-weight decoded blocks, and does not alter the exposed
outer matrix.  It also proves that reinserting an arbitrary amplitude vector
leaves the phase and cosine row equal to the canonical representative, which
is the exact factorization needed before conditioning on that Gaussian block.
The same equality is lifted to the normalized `L²` cosine row, matching the
input type of the existing finite-rank covariance operator.

This is the first structural prerequisite for a non-circular operator tail:
the cosine features can be selected before sampling output amplitudes.  The
module deliberately does **not** state such an invariance for the frozen
residual or common coefficient energy, since both contain the output-amplitude
block.  A future tail theorem must combine this feature factorization with a
separate Gaussian-chaos or deterministic-weight comparison for that residual.

The same module now lifts the row equality through the literal finite-rank
definition of
`outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance`.
It gives both an arbitrary-amplitude-reinsertion identity and a raw-sample
corollary replacing its covariance by the covariance at the canonical
non-amplitude lift, while retaining the standardized vector `ξ` as an
explicit input.  This is the exact conditioning rewrite required by the
existing fixed-direction Chernoff interfaces.  It does not make `ξ` and the
residual independent, so it neither estimates the common-energy band nor
discharges the coupled Gaussian-chaos tail.

### Implemented next: conditional-amplitude coefficient factorization

`InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization.lean`
uses the preceding feature factorization to write the literal frozen residual
after fixing a `NonAmplitudeEnvironment` as

\[
 b_e-t(x)+\sum_k a_k\sin\phi_{e,k}(x).
\]

It then identifies every original frozen coefficient at the corresponding
amplitude lift with the explicit expression

\[
 a_k\int \Bigl(b_e-t(x)+\sum_j a_j\sin\phi_{e,j}(x)\Bigr)
       v(x)\cos\phi_{e,k}(x)\,d\mu(x),
\]

and identifies the sum of their squares with the associated conditional
coefficient energy.  This is an exact deterministic rewrite: the coefficient
map is quadratic and its energy is fourth-order in the independent Gaussian
amplitude block.  It is the economically smallest honest endpoint for the
remaining analytic tail, because it neither introduces an artificial net nor
assumes that a residual-selected test section is independent of the amplitudes.

The module does not assert a lower tail for this fourth-order chaos, a uniform
chord bound, or a stopped-GD consequence.  It is source-level only: static
hygiene has run, while Lean/Lake/LSP checking and axiom auditing remain
deferred under the implementation-first instruction.

The same factorization rewrites the raw coefficient and its energy at every
positive-width initialization sample in the project’s standardized amplitude
coordinate.  Therefore the missing tail is the literal lower-tail problem for
`frozenHiddenTaylorStandardizedConditionalCoefficientEnergy` under an already
formalized conditional Gaussian law, rather than an informal normalization
claim.  This removes reconstruction bookkeeping from the eventual analytic
proof; it does not supply the fourth-order-chaos estimate.

### Implemented next: identify the literal compactified common energy

`InitializationCompactifiedChordConditionalAmplitudeEnergy.lean` links the
new conditional polynomial to the exact scalar energy used by the
compactified-chord normal-volume atlas.  It first shows that the chord section
itself depends only on the complete non-amplitude environment.  It then uses
the existing tangential-invariance theorem to replace the projected outer
matrix in the common coefficient by the raw outer matrix, and finally applies
the standardized conditional factorization term by term.

Consequently the exact common energy at any raw compactified chord is
`frozenHiddenTaylorStandardizedConditionalCoefficientEnergy` applied to that
chord's canonical non-amplitude section and the standardized Gaussian
amplitude.  This is the promised non-circular target for a fiberwise
Carbery--Wright theorem or for the existing rank-five-linearization plus
remainder scheme.  Neither route is implemented here: Mathlib has no
Carbery--Wright theorem, and the alternative still needs a deterministic
linearization margin and a controlled quadratic remainder.  Static hygiene
only has run; Lean/Lake/LSP verification remains intentionally deferred.

### Implemented next: offset--interaction normal form for the conditional tail

`InitializationFrozenHiddenTaylorConditionalCoefficientNormalForm.lean` now
splits the conditional coefficient, for each frozen non-amplitude environment,
as

\[
 c_k(a)=a_k\left(b_k+\sum_{\ell}a_\ell S_{\ell k}\right),
\]

where `b_k` is the target--bias/cosine integral and `S_{\ell k}` is the
sine--cosine interaction integral.  The source theorem uses only the existing
continuity-to-integrability facts and finite integral-sum rules.  Its energy
corollary is the literal identity

\[
 E(a)=\sum_k\left[a_k\left(b_k+\sum_{\ell}a_\ell S_{\ell k}\right)\right]^2.
\]

Together with the compactified-chord bridge, this pins down the missing tail
as a uniform small-ball estimate for this exact degree-four polynomial under
the conditional standard Gaussian amplitude law.  A Carbery--Wright route
would additionally need a formal uniform lower bound for its conditional
expectation.  The existing rank-five route would instead need a certified
five-coordinate offset margin and a bound for the interaction remainder on
an amplitude box.  Neither additional hypothesis nor either probability
estimate is asserted by this module.  Its current check is static only; Lean,
Lake, LSP, and axiom verification remain deferred by the implementation-first
instruction.

`InitializationCompactifiedChordConditionalAmplitudeNormalForm.lean` then
splices the normal form into the raw compactified-chord common-energy event.
Its energy is literally the displayed sum of squares after substituting
\(a=\xi/\sqrt n\), with no remaining projection, reconstruction, or
selected-section rewrite.  This is still a deterministic normal form, not a
lower-tail theorem.

### Implemented next: conditional-amplitude tail transport

InitializationCompactifiedChordConditionalAmplitudeTailTransport.lean defines
the compactified conditional energy as the exact polynomial at a
non-amplitude environment and its standardized amplitude vector.  It proves
its joint Borel measurability by pulling it back to the already measurable raw
common energy through the amplitude-lift map.  It then reuses the existing
independence and conditional-kernel integration theorem: on any measurable
environment set E, a fiberwise bound

    P_xi(E_e(xi) <= u) <= c

implies the literal raw common-energy estimate

    P(E_raw <= u) <= P(env notin E) + c.

This closes all conditioning, measurability, normalization, and event-identity
bookkeeping for the lower tail.  The displayed fiberwise bound remains the
single unresolved analytic statement; no probability rate is claimed here.
As with the preceding modules, verification is currently scoped static
hygiene only under the implementation-first instruction.

The same transport file now also combines that lower-tail interface with an
arbitrary literal upper-tail estimate: the complement of the compactified
common-energy band is bounded by the environment-exception cost, the
fiberwise lower-tail cost, and the upper-tail cost.  This is the exact event
form consumed by the existing normal-volume atlas ledger.  It deliberately
does not manufacture either tail estimate; the lower-tail input remains the
unresolved degree-four Gaussian small-ball problem.

### Implemented next: weighted-covariance form of the conditional energy

`InitializationFrozenHiddenTaylorConditionalCovarianceEnergyBridge.lean`
recasts the same conditional coefficient energy in the manuscript's useful
form (E_\xi=\langle R_\xi f_\xi,f_\xi\rangle).  Here `R_ξ` is the
standardized finite-rank frozen cosine covariance and `f_ξ` is the literal
residual-times-section.  The bridge follows from the existing weighted-cosine
energy identity after the physical/standardized normalization is made
explicit.  Its corollary carries any lower quadratic-form estimate directly
to the conditional coefficient energy.  The covariance is now written using
the canonical non-amplitude lift, reusing the existing cosine-row invariance
lemma; hence its row geometry is visibly fixed before the amplitude sample.

This is the non-circular interface required by the manuscript route: a
uniform operator event for `R_ξ` can be proved before evaluating it at the
amplitude-dependent residual.  It does not assert that operator event, the
five-dimensional residual covariance margin, or a lower-tail probability.

### Implemented next: covariance-good-event lower-tail reduction

The same bridge module now records the deterministic probability reduction
used after a covariance lower bound is supplied.  On an amplitude event `G`,
any pointwise comparison
`q(ξ) ≤ ⟪R_ξ f_ξ, f_ξ⟫` gives
`P(E_ξ ≤ u) ≤ P(Gᶜ) + P(q(ξ) ≤ u)`.  This set inclusion is deliberately
valid when both `q` and the residual `f_ξ` depend on the same amplitude:
there is no frozen-weight Chernoff step or independence claim.  Taking
`q(ξ) = κ ‖f_ξ‖²` will combine a uniform covariance event with the separate
finite-test Gaussian small-ball theorem once the fifth-margin certificate is
formalized.

### Implemented next: frozen finite-net covariance transport

`InitializationFrozenHiddenTaylorConditionalCovarianceFiniteNetTransport.lean`
reindexes the existing fixed-direction finite-net Chernoff ledger in each
non-amplitude fibre.  The new event is literally the old raw event pulled
back through the standardized Euclidean amplitude coordinate, with the rows
evaluated at the canonical non-amplitude lift.  It therefore supplies the
same product and overlap-compressed Chernoff charges without treating the
adaptive residual section as independent of the amplitudes.  What remains is
the substantive analytic selection: a frozen finite net with a uniform row
mass certificate, an approximation of the residual-section family by its
controlled subspace, and the separate fifth-margin/small-ball input.  The
joint covariance-net/coordinate-cap event and the existing deterministic
unit-net lower form are also transported pointwise to the fibre, so this
remaining selection can be stated directly against the conditional energy.
The controlled-subspace approximation version is transported as well; this
is the admissible place to insert the amplitude-dependent residual only after
a frozen approximable class has been certified.  The final fibrewise theorem
now composes this lower form with the covariance-good-event set inclusion,
leaving a sum of the net-event failure probability and the literal residual
section's small-ball probability.

### Implemented next: literal frozen residual-section Gaussian bridge

`InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian.lean`
adds the missing *non-circular affine interface* for the second term in that
last reduction.  For a fixed non-amplitude environment and fixed continuous
section (v), it defines the normalized `L²` rows

\[
  s_{e,k}(x)v(x)
\]

and the explicit deterministic map

\[
  L_{e,v}\xi=\frac1{\sqrt n}\sum_k\xi_k s_{e,k}v.
\]

Its central exact identity is

\[
  f_{e,\xi}=f_{e,0}+L_{e,v}\xi,
\]

for the *literal* frozen residual-times-section field.  The coordinate map
uses `EuclideanSpace.equiv` directly, so its coefficients are the same
physical-amplitude coordinates that occur in the residual; there is no
informal restandardization or independent-copy substitution.  Composing with
an arbitrary finite `L²` test family produces an affine Euclidean Gaussian
field with covariance exactly the Gram of
`sqrt(1/3) • A.comp L_{e,v}`.  Therefore the existing fifth-small-ball theorem
now gives the explicit fifth-power bound for the literal finite-test field,
and contractive (in particular orthonormal) tests transfer it back to the
full `L²` residual section.

This removes the previous false dichotomy between a direct fourth-order
Carbery--Wright result and an unjustified adaptive covariance net.  The next
analytic obligation is precise: select five deterministic finite tests for
each frozen environment/section and prove a positive lower bound on the
fifth singular value of this displayed map, then supply the frozen covariance
good event from the preceding finite-net transport.  It does **not** prove
that margin, a tail for that covariance event on a compact chord mesh, or the
stopped-GD closure.  This new source is implementation-first and has only
static hygiene at this checkpoint; Lean/Lake/LSP and axiom checks remain
intentionally deferred.

The module also composes the two existing deterministic reductions at the
actual initialized standardized amplitude.  If an amplitude event (G)
satisfies the literal covariance lower form

\[
 \kappa\lVert f_{e,\xi}\rVert_2^2
 \le \langle R_\xi f_{e,\xi},f_{e,\xi}\rangle,
\]

then, for (kappa>0) and (u\ge0), it derives the exact two-charge bound

\[
 \Pr\{E_\xi\le\kappa u^2\}
 \le \Pr\{\xi\notin G\}
   +\left[\frac{2u}{\sqrt{2\pi}\,\sigma}\right]^5.
\]

The first charge is the literal preimage of (G^c), not an independence
approximation; the second is the affine finite-test small ball.  This is the
economical fibrewise endpoint needed by the tail transport.  The only
remaining inputs to make it useful are precisely the frozen covariance event
and the fifth-margin certificate, rather than any new Gaussian-chaos theorem.

### Implemented next: five-test Gram certificate for the literal section

`InitializationFrozenHiddenTaylorConditionalResidualSectionFiveGram.lean`
replaces the opaque fifth-singular-value premise of the preceding bridge by
the manuscript's more economical finite certificate.  For the fixed
trigonometric tests it defines the literal `5 × n` analysis matrix

\[
  A_{jk}=T_j\bigl(L_{e,v}\,\mathrm{basis}_k\bigr), \qquad G=A A^{\mathsf T}.
\]

The file proves exactly that the finite-test amplitude map is
`A.toEuclideanLin`, that its covariance is `(1 / 3) • G`, and that the
Hermitian eigenbasis of `G` diagonalizes this covariance.  Consequently the
already-formalized finite-five determinant/trace lemma yields the explicit
conditional interface

\[
  \det G\ge\delta,\quad \operatorname{tr}G\le T
  \quad\Longrightarrow\quad
  \lambda_i\bigl(\operatorname{Cov}\bigr)\ge
     \frac{1}{3}\frac{\delta}{T^4}.
\]

Thus any `sigma` with
`sigma^2 ≤ (1 / 3) * (delta / T^4)` supplies the existing fifth-power small
ball bound.  The module transports that estimate both to the literal full
`L²` residual section and to the standardized-amplitude push-forward law,
then composes it with the prior covariance lower-form reduction to obtain the
same exact two-charge coefficient-energy tail.

This is only a conditional analytic interface: it does **not** establish a
positive determinant floor, its uniformity on the compact chord/section
family, or a probability bound for the covariance-good event.  Those are now
the explicit remaining analytic-tail inputs; no amplitude independence or
post-conditioning test selection has been assumed.  As requested, this
checkpoint is source-only: static whitespace, placeholder, and line-width
audits passed, while Lean/Lake/LSP and axiom verification remain deferred.

### Implemented next: compactified-chord five-Gram tail specialization

`InitializationCompactifiedChordConditionalAmplitudeFiveGramTail.lean`
connects the new certificate to the literal compactified-chord conditional
energy used by the initialization tail transport.  On an environment event
`E`, it accepts only three explicit fibrewise inputs: the five-Gram
determinant/trace bounds for the fixed common section, a covariance-good
event `G e` with a uniform complement charge, and the covariance lower form
on `G e`.  It produces

\[
 \Pr\{\mathcal E_{x,y}\le\kappa u^2\}
 \le \Pr\{e\notin E\} + d
 + \left[\frac{2u}{\sqrt{2\pi}\,\sigma}\right]^5.
\]

The first summand is supplied by the existing conditional-kernel transport;
the latter two arise from the exact same-amplitude covariance/small-ball
split.  Thus the new finite Gram certificate now reaches the actual
compactified chord energy rather than stopping at an auxiliary residual
field.  The determinant floor, trace control, covariance-good-event rate,
and their uniformity over the finite compactified mesh are still unproved
analytic inputs.  This leaf also has static hygiene only; no Lean/Lake/LSP or
axiom check has been run.

### Implemented next: deterministic five-Gram trace ceiling

The same five-Gram module now formalizes the inexpensive upper side of the
spectral certificate.  A section satisfying
`|v(x)| ≤ 1` on `[-1,1]` gives each normalized frozen sine-section column an
`L²` norm at most one.  Orthonormality of the five trigonometric tests then
gives the entry cap `|A_{jk}| ≤ 1 / sqrt(n)`, hence

\[
  G_{jj}\le 1,\qquad \operatorname{tr}G\le5.
\]

Accordingly, the unit-section energy-tail theorem needs only a determinant
floor and accepts the concrete covariance margin
`sigma^2 ≤ (1 / 3) * (delta / 5^4) = delta / 1875`.  The compactified-chord
specialization has the corresponding unit-section form, so a chart event
that controls the inner-kernel chord section by one no longer needs to prove
a separate trace estimate.  Such a section bound is already the natural
compactified-support estimate; the remaining genuine analytic inputs are the
determinant floor, the covariance-good-event probability, and their uniform
finite-chart selection.  This addition remains source-only with the same
static-hygiene-only status.

### Implemented next: almost-sure non-amplitude frequency chart

`InitializationNonAmplitudeFrequencySupport.lean` factors the simultaneous
unit inner-frequency support through the complete non-amplitude environment.
Its event is the pullback of the raw unit-support event through the canonical
non-amplitude lift, so it is Borel and its complement has exactly zero mass
under the pushed-forward non-amplitude law.  The proof uses only the existing
almost-sure coordinate support and the exact agreement of the canonical lift
with a raw sample away from the output-amplitude block.

On this event the compactified chord section satisfies

\[
  |v_{e,x,y}(s)|\le1\qquad(s\in\mathbb R),
\]

by the existing compactified inner-kernel bound.  The five-Gram tail now has
a frequency-unit specialization that consumes this event automatically and
removes its environmental complement term exactly.  It still requires the
same determinant floor, covariance-good-event charge, and covariance lower
form on the support event.  In particular, this does not claim the missing
fifth-margin or adaptive covariance concentration.  This is source-only
progress; Lean/Lake/LSP and axiom verification remain deferred.

### Implemented next: exact frozen residual subspace for covariance nets

`InitializationFrozenHiddenTaylorConditionalResidualSectionFiniteSubspace.lean`
identifies the literal residual section, after freezing the non-amplitude
environment and chord section, with a fixed finite-generator subspace:

\[
  \operatorname{span}\!\left\{f_{e,0},\;s_{e,k}v:1\le k\le n\right\}.
\]

The affine residual identity makes membership exact for every standardized
amplitude, and hence for its normalized copy.  The finite generator is now
certified as a finite-dimensional real Hilbert subspace, so the existing
compactness theorem supplies a finite unit net at every positive radius.  The
frozen covariance-net theorem can therefore be specialized with this
subspace as both its controlled space and approximable class, with
approximation error zero.  Its resulting lower form is valid at the literal
shared-amplitude residual on the complement of the same finite-net/
coordinate-cap event.

This removes the adaptivity and net-existence interfaces but does not give
the cosine-row mass certificate, its Chernoff probability bound, or a
positive post-net lower constant.  Indeed the covariance has rank at most
`n`, while this affine residual span may include the independent offset in
addition to `n` amplitude columns; a positive lower form on the entire span
therefore requires an explicit overlap/injectivity condition.  That is the
remaining covariance half of the analytic tail, independently of the
still-missing five-Gram determinant floor.  This module is source-only and
has not received Lean/Lake/LSP or axiom verification.

### Implemented next: common-energy atlas tail on the almost-sure frequency chart

The compactified chord repeats one source section across the five selected
normal coordinates.  Its coefficient Gram is consequently rank one, so the
economical analytic route is the existing normal-volume atlas, not a positive
five-by-five coefficient-Gram claim.  The new
`InitializationCompactifiedChordCommonEnergyFrequencyUnitTail.lean` composes
that atlas endpoint with the Borel non-amplitude unit-frequency chart.

Concretely, a fibrewise lower tail for the literal common coefficient energy
on the unit-frequency chart and any raw upper tail now give the actual
compactified kick-score tail with exactly four terms: the fibre lower-tail
charge, the upper-tail charge, the already-calibrated factorial/full-entry
charge, and the five-dimensional normal-atlas Gaussian small-ball charge.
The chart complement has zero pushed-forward environment mass and therefore
does not appear.  This is a wiring reduction only: proving the displayed
conditional fourth-order common-energy lower tail remains the genuine missing
analytic estimate.  As requested, this is source-only progress; no Lean,
Lake, LSP, or axiom check has been run.

### Implemented next: manuscript-aligned weighted-covariance comparison

The common-energy endpoint is now accompanied by the exact conditional
polynomial and covariance comparison needed by the manuscript's actual
analytic tail.  On a fixed non-amplitude fibre,
`compactifiedChordConditionalCoefficientEnergy_eq_sum_sq_normalForm` writes
the literal scalar energy as

\[
  \sum_k\left[a_k\left(O_k+\sum_l a_l I_{lk}\right)\right]^2,
  \qquad a_k=n^{-1/2}\xi_k.
\]

This confirms that a direct off-the-shelf Gaussian small-ball theorem does
not apply: the energy is a degree-four chaos, not an affine Gaussian image.
The economical manuscript route instead compares its exact representation
\(\langle R_\xi f_\xi,f_\xi\rangle\) to a fixed reference covariance.
The new generic deterministic lemma proves

\[
  \langle R_\xi f_\xi,f_\xi\rangle
  \ge \langle R_0 f_\xi,f_\xi\rangle
       -\varepsilon\lVert f_\xi\rVert^2
  \quad\hbox{when}\quad \lVert R_0-R_\xi\rVert_{\rm op}\le\varepsilon.
\]

`InitializationFrozenHiddenTaylorConditionalCovarianceEnergyBridge.lean`
then turns an amplitude covariance-good event into the exact two-charge
fibre-tail reduction: its complement plus the sublevel event of the displayed
reference-minus-error comparison.  This is strictly weaker, and correctly
aligned with the source proof, than the earlier global
\(\kappa\lVert f_\xi\rVert^2\) lower-form interface.

The remaining analytic theorem is now sharply identified.  On a measurable
base environment event, prove the uniform fifth-direction Gaussian small ball
for the fixed reference field and the rowwise-truncated Hilbert--Schmidt
Bernstein bound \(\lVert R_\xi-R_0\rVert_{\rm op}\le\varepsilon_n\).
That base event has a nonzero failure charge; frequency support alone cannot
supply it.  Thus the existing frequency-unit common-energy specialization is
valid as a strong conditional corollary but cannot by itself discharge the
manuscript tail.  No unsupported Carbery--Wright or leave-one-out assertion
has been added.  This checkpoint remains source-only and unverified by Lean,
Lake, LSP, or axiom audit.

### Implemented next: exact fourth standardized-amplitude moment

`InitializationStandardizedOutputAmplitudeFourthMoment.lean` establishes the
previously missing diagonal input for a covariance second-moment argument:
for every standardized output coordinate ξₖ,

\[
  \mathbb E\,\xi_k^2=\frac13,
  \qquad
  \mathbb E\,\xi_k^4=3\left(\frac13\right)^2=\frac13.
\]

The fourth identity is derived from the existing real Gaussian MGF theorem
and its fourth derivative at zero, rather than assumed as a new probability
interface.  Consequently the centered square has the exact diagonal second
moment

\[
  \mathbb E\!\left(\xi_k^2-\frac13\right)^2=\frac29,
\]

after one routine integral expansion.  Distinct centered squares are also
proved to have zero product moment from the existing coordinate independence.
Together these are the cancellation mechanism for the proposed
Hilbert--Schmidt/Markov estimate of
\(n^{-1}\sum_k(\xi_k^2-1/3)c_k\otimes c_k\).  It does not yet establish
that operator estimate: the remaining work is the finite-rank trace/Gram
calculation turning the scalar diagonal identity into an operator-norm tail.
The module also packages the exact scalar identity
\[
  \mathbb E\!\left[\sum_k w_k\left(\xi_k^2-\frac13\right)\right]^2
   =\frac29\sum_k w_k^2,
\]
which is the form consumed entrywise by that Gram calculation.
This new source module, like the current checkpoint as a whole, has received
static hygiene only; Lean, Lake, LSP, and axiom verification remain deferred.

### Implemented next: finite centered-covariance entry calculation

`InitializationCenteredCovarianceMatrixSecondMoment.lean` begins the
finite-rank part of the weighted covariance proof.  Given any frozen row
family written in a finite orthonormal coordinate system as
`row k i`, it defines the literal centered covariance matrix
\[
  \Delta_{ij}=\frac1n\sum_k
  \left(\xi_k^2-\frac13\right)c_{ki}c_{kj}
\]
and proves the exact entrywise identity
\[
  \mathbb E\,\Delta_{ij}^2
  =\frac29\sum_k\left(\frac{c_{ki}c_{kj}}{n}\right)^2.
\]

It also sums these identities exactly into the finite-coordinate
Hilbert--Schmidt trace
\[
  \sum_{i,j}\mathbb E\,\Delta_{ij}^2
   =\frac29\sum_k\frac1{n^2}
       \left(\sum_i c_{ki}^2\right)^2.
\]

The module packages that sum as literal finite Frobenius energy and applies
Markov's inequality: under the unit row-mass assumption,
\[
  \Pr\{\text{finite Frobenius energy}\ge \rho^2\}
  \le \frac{2}{9n\rho^2}.
\]
This is not a new concentration assumption: it directly instantiates the
weighted centered-square identity above.  It is only a finite-coordinate
Frobenius-energy tail, not an operator-norm tail and not the manuscript's
high-probability Bernstein bound.  In particular, it may be useful as a
diagnostic or weak fallback but cannot be charged as the required
inverse-polynomial failure event at the manuscript scale.  The remaining
finite-rank work is to dominate the operator norm by this trace on the frozen
row span and transport the result back to the literal `L²` covariance; the
stronger rowwise-truncated Hilbert--Schmidt Bernstein theorem remains the
route required for the stated theorem.  No operator tail has been claimed
prematurely.

### Implemented next: literal reference covariance and centered fluctuation

`InitializationFrozenWeightedCosineCenteredCovariance.lean` now introduces
the actual frozen operators from the manuscript, rather than another abstract
tail record:
\[
  R_\xi=\frac1n\sum_k\xi_k^2c_k\otimes c_k,
  \qquad
  R_0=\frac1{3n}\sum_kc_k\otimes c_k,
  \qquad
  \Delta_\xi=R_\xi-R_0.
\]
For every fixed normalized-`L²` test direction \(f\), it proves the exact
identity
\[
  \langle\Delta_\xi f,f\rangle
   =\frac1n\sum_k\left(\xi_k^2-\frac13\right)
       \langle c_k,f\rangle^2,
\]
and hence the literal scalar second moment
\[
  \mathbb E\,\langle\Delta_\xi f,f\rangle^2
   =\frac29\sum_k
      \left(\frac{\langle c_k,f\rangle^2}{n}\right)^2.
\]
It also specializes the existing deterministic perturbation lemma to these
actual operators: any bound on \(\lVert\Delta_\xi\rVert_{\rm op}\) gives
the exact reference-minus-error lower form for every residual direction.

This closes the semantic gap between the new scalar cancellation calculation
and the covariance comparison used by the conditional common-energy bridge.
It does not turn a fixed-direction variance identity into a simultaneous
operator-norm theorem: doing that still requires the finite-rank
Hilbert--Schmidt identification and, at the manuscript failure probability,
the stronger rowwise-truncated Bernstein argument.  The source has only
static hygiene so far; Lean, Lake, LSP, and axiom checks remain deferred.

### Implemented next: actual finite-span coordinate transport

The previously generic finite-coordinate calculation is now attached to the
literal frozen cosine features.  `InitializationFrozenCosineFeatureSpan.lean`
defines their finite normalized-`L²` span and proves that (R_\xi), (R_0),
and (Delta_\xi) all take values in it.  The new coordinate module chooses
its standard orthonormal basis and proves Parseval row by row:
\[
  \sum_i c_{ki}^2=\lVert c_k\rVert_2^2\le1.
\]
Thus the exact finite matrix second-moment/Markov theorem now applies to the
coordinates of the actual frozen cosine rows, with the width-decaying bound
\[
  \Pr\{\text{coordinate energy}\ge\rho^2\}
  \le \frac{2}{9n\rho^2}.
\]
It also proves entrywise that this matrix is the representation of
(Delta_\xi) between the selected frozen-span basis vectors, and rewrites
its energy as the sum of their squared ambient covariance entries.

The remaining deterministic step is no longer a coordinate-choice issue:
prove that the ambient operator norm of (Delta_\xi) is bounded by this
finite Hilbert--Schmidt energy, including the fact that the operator vanishes
on the orthogonal complement of its frozen row span.  Even after that
finite-rank transfer, the Markov tail is only a weak fallback; the manuscript
needs the rowwise-truncated Bernstein upgrade for its stated probability.

### Implemented next: finite-rank covariance operator transfer

\`InitializationFrozenCosineFeatureHilbertSchmidt.lean\` completes the
deterministic finite-rank step that the preceding coordinate transport left
open.  The centered covariance factors through the orthogonal projection onto
the frozen row span and vanishes on its orthogonal complement.  Parseval and
finite Cauchy--Schwarz then give, for its literal coordinate energy \(H_\xi\),

\[
  \lVert\Delta_\xi f\rVert_2^2
  \le H_\xi\lVert f\rVert_2^2,
  \qquad
  \lVert\Delta_\xi\rVert_{\rm op}\le\sqrt{H_\xi}.
\]

Combining this exact deterministic inequality with the already formalized
fourth-moment matrix estimate yields the concrete fallback

\[
  \Pr\{\lVert R_\xi-R_0\rVert_{\rm op}\ge\rho\}
  \le\frac{2}{9n\rho^2}.
\]

This is deliberately recorded as a weak Markov fallback.  It removes the
finite-rank and ambient-operator gaps, but it is too weak to provide the
manuscript's inverse-polynomial failure charge at its required covariance
scale.  The remaining analytic tail is now exactly the rowwise-truncated
Hilbert--Schmidt Bernstein theorem on the non-amplitude fibre, together with
the independent fifth-direction small-ball base event.  This batch remains
source-only: no Lean, Lake, LSP, or axiom verification has run.

### Implemented next: conditional finite-rank Markov common-energy reduction

The preceding paragraph needs one qualification.  The finite-rank Markov
bound cannot reproduce the manuscript's *auxiliary* Bernstein charge
`n^{-D-8}` at the Bernstein radius.  It is nevertheless sufficient for the
stated final inverse-logarithmic theorem.  If

\[
  K=D/3+\delta_{\rm exp}/2,
  \qquad \rho_n=(\log n)^{-(2K+\delta_{\rm exp})},
\]

then its charge is

\[
  \frac{2}{9n\rho_n^2}
  =\frac{2}{9n}(\log n)^{4K+2\delta_{\rm exp}}
  =o((\log n)^{-D}),
\]

while the deterministic error is
`rho_n * ||f_xi||^2 = o((log n)^(-2K))` on the manuscript's
`O(log log n)` residual envelope.  Thus no new Hilbert-space Bernstein
development is economically necessary to reach the theorem's final
inverse-log probability ledger; it would only recover a stronger intermediate
charge.

`InitializationFrozenHiddenTaylorConditionalCovarianceMarkov.lean` now makes
this usable in the actual frozen fibre.  It defines the measurable Euclidean
coordinate-energy good event, identifies its pullback with the literal raw
finite-coordinate energy, transports the Markov bound through the
standardized-amplitude law, and proves its memberwise ambient operator bound.
It then composes the event with the actual same-amplitude covariance bridge.
After an arbitrary residual envelope `||f_xi|| <= L`, the resulting three-term
bound is exactly

\[
  \Pr\{E_\xi\le u\}
  \le \frac{2}{9n\rho^2}
     +\Pr\{L<\lVert f_\xi\rVert\}
     +\Pr\{\langle R_0f_\xi,f_\xi\rangle
              \le u+\rho L^2\}.
\]

No residual/covariance independence or false global `L²` coercivity is used.
The remaining real analytic input is therefore narrower: on a measurable base
environment event, establish the five-direction lower margin and Gaussian
small ball for the *fixed reference energy* `⟨R₀ f_xi, f_xi⟩`, together with a
residual envelope, and charge the base-event complement in the existing
common-energy atlas.  Connecting that initialized score-tail result to the
stopped-GD/first-hitting certificate is still separate.  This addition is
source-only; it has not been checked by Lean, Lake, LSP, or an axiom audit.

### Implemented next: reference-cosine finite-test small-ball reduction

`InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall.lean`
now carries the correct fixed-fibre route from the exact reference covariance
to a finite-dimensional Gaussian small ball.  For a finite test family `T`,
the only geometric premise is the explicit domination

\[
  \lVert T f\rVert^2\leq 3\langle R_0f,f\rangle .
\]

It is deliberately **not** a global lower form for `R₀`: the reference
covariance is finite rank and has a large kernel.  Under this domination and
the existing fifth singular-value margin for the amplitude-linear residual
section, the module proves

\[
 \Pr\!\left\{\langle R_0f_\xi,f_\xi\rangle\leq u^2/3\right\}
 \leq
 \left(\frac{2u}{\sqrt{2\pi}\,\sigma}\right)^5.
\]

It then combines this actual reference-energy tail with the previous
finite-rank covariance Markov bound and an arbitrary residual envelope:

\[
 \Pr\{E_\xi\leq q\}
 \leq \frac{2}{9n\rho^2}
      +\Pr\{L<\lVert f_\xi\rVert\}
      +\left(\frac{2u}{\sqrt{2\pi}\,\sigma}\right)^5,
 \qquad q+\rho L^2\leq u^2/3.
\]

Finally this fibre theorem is transported through the exact compactified
conditional-energy kernel over an arbitrary measurable environment event.
This is the correct endgame interface for the common-energy atlas: no
normal-weight eigenfamily theorem is reused, since those results condition on
the wrong randomness and would be circular here.

The remaining analytic work is now localized to constructing a cosine-adapted
five-test family (equivalently a contractive five-row combination of frozen
cosine rows), proving the displayed domination and fifth-margin on a common
environment event, giving the residual-envelope and environment-complement
charges, and then calibrating the existing score/dynamics ledger.  This is
source-only progress; no Lean, Lake, LSP, or axiom verification has run.

### Implemented next: literal cosine-row finite-test construction

The same reference-cosine module now replaces the abstract domination premise
by a concrete finite-row construction.  Given a matrix
`P : Matrix (Fin m) (Fin n) ℝ`, it defines the tests

\[
 \tau_i=n^{-1/2}\sum_k P_{ik}c_k .
\]

It proves their exact analysis identity

\[
 \langle\tau_i,f\rangle
 =n^{-1/2}\sum_kP_{ik}\langle c_k,f\rangle,
\]

and derives the required reference-cosine domination from the explicit
row-contraction certificate

\[
 \sum_i\!\left(\sum_kP_{ik}a_k\right)^2\leq\sum_ka_k^2.
\]

Thus the intended `m = 5` tests are no longer an opaque operator premise:
they are literal normalized combinations of the frozen cosine rows, and only
the choice of a contractive five-row matrix plus the fifth singular-margin
event remains analytic.  The exact construction, its deterministic
sum-of-squares reduction, the Markov covariance charge, and the conditional
kernel transport are all now present at source level.  Lean/Lake/LSP and axiom
verification remain intentionally deferred.

### Implemented next: finite-rank residual-envelope tail

`InitializationFrozenHiddenTaylorConditionalResidualEnvelope.lean` proves
the upper-tail ingredient that the covariance comparison needs.  The exact
affine amplitude-linear part of a frozen residual section has Hilbert--Schmidt
mass at most `sectionCap²` whenever the section is bounded by `sectionCap`.
Its standardized-amplitude second moment is consequently at most
`sectionCap² / 3`, and Markov yields

\[
 \Pr\!\left\{C+s\leq\lVert f_\xi\rVert\right\}
 \leq \frac{\mathrm{sectionCap}^2}{3s^2},
\]

provided the deterministic zero-amplitude offset is at most `C`.  This is a
literal frozen-fibre result, not a coordinatewise-amplitude truncation.  The
reference-cosine small-ball module now composes it with covariance Markov and
the finite-test fifth-small-ball estimate, producing the three explicit
charges needed for coefficient energy.

What remains is the deterministic offset bound and the cosine five-row
margin on a common measurable environment event, plus calibration of their
charges.  The new results are source-only; Lean/Lake/LSP and axiom
verification remain deferred.

### Implemented next: zero-amplitude offset from base envelopes

The residual-envelope module now proves the previously named offset bound
directly.  At zero output amplitude, the frozen residual section is bounded
by

\[
 \bigl(\mathrm{biasCap}+\mathrm{targetCap}\bigr)\,\mathrm{sectionCap},
\]

from a non-amplitude output-bias bound, a deterministic target cap on
`[-1, 1]`, and the section's pointwise cap.  The result specializes the
explicit coefficient tail accordingly, so a caller no longer needs to
provide a separate
zero-amplitude residual hypothesis.

Consequently the remaining initialization input for this economical route is
precise: one measurable base event must select a contractive five-row cosine
combination and prove its fifth singular-value margin, while carrying the
displayed bias/section bounds and a charge for its complement.  No Lean/Lake/
LSP or axiom verification has run.

### Implemented next: common-event reference-cosine wrapper

`InitializationFrozenHiddenTaylorConditionalReferenceCosineCommonEvent.lean`
now packages the preceding fibre calculation over one measurable
non-amplitude environment event.  Its literal hypotheses are an
environment-indexed contractive finite row combination of the frozen cosine
rows, its fifth singular-value margin, and an output-bias cap.  The target
cap and compactified-chord section cap are then discharged automatically on
the almost-sure unit-inner-frequency support, yielding the exact four-charge
bound

\[
 \Pr\{E\le q\}\leq \Pr\{E_0^c\}
 +\frac{2}{9n\rho^2}+\frac{1}{3s^2}
 +\left(\frac{2u}{\sqrt{2\pi}\,\sigma}\right)^5.
\]

Thus no residual tail, global target bound, or section bound remains hidden
in the common-event interface.  What is still analytic is exactly the
construction of the row combinations and their uniform fifth margin while
charging the complement of that same event.  This addition is source-only;
Lean/Lake/LSP and axiom verification remain deferred.

The row construction can in fact be eliminated completely: the same module
now uses the full normalized frozen cosine family, corresponding to the
identity row matrix.  Its finite row energy is preserved exactly, so its
reference-cosine domination is automatic.  The only spectral input left in
this more economical interface is a uniform lower bound on the fifth singular
value of the resulting full cosine-analysis residual map; no arbitrary
five-row selector need be constructed or shown measurable.

### Implemented next: literal all-cosine analysis matrix

The full cosine residual analysis map is now identified with its finite
`n × n` matrix of normalized inner products between frozen cosine rows and
frozen sine rows times the compactified section.  The common-event tail can
therefore take its fifth singular-value hypothesis directly on that literal
matrix map.  This makes the remaining analytic statement finite-dimensional:
prove a fifth-margin event for this displayed matrix and bound the complement.
No claim of matrix-event measurability, continuity, or a margin tail is made
without that analytic proof.  This addition remains source-only.

### Implemented next: fixed five-row minor reduction

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor.lean`
also records a complementary finite-dimensional route.  A fixed injection

\[
  s:\{1,\ldots,5\}\hookrightarrow\{1,\ldots,n\}
\]

selects five literal rows of the all-cosine matrix.  Its selection matrix is
proved contractive for the reference-cosine energy, so it feeds the same
common-event coefficient-energy tail with no random or environment-dependent
choice of rows.  The module identifies the resulting `5 × n` analysis map,
its `5 × 5` row Gram, and proves the deterministic chain

\[
 \det(AA^{\mathsf T})>0
 \Longrightarrow \operatorname{rank}(A)=5
 \Longrightarrow \sigma_5(A)>0.
\]

On a compact environment set, a supplied continuity statement upgrades this
pointwise positivity to one uniform fifth-singular-value margin.  Thus the
remaining selected-minor analytic statement is exact: find one fixed minor
whose row-Gram determinant is positive on a compact good event, prove the
required continuity, and charge that event's complement.  This is an
alternative to the full-matrix margin route, not a claim that either analytic
determinant event or its probability estimate is proved.  It is source-only;
Lean/Lake/LSP and axiom verification remain intentionally deferred.

### Implemented next: measurable selected-minor event

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability.lean`
expands each compactified all-cosine matrix entry into its literal normalized
source integral: frozen cosine times frozen sine times the chord section.  It
then proves measurability of that coefficient, the selected `5 × n` minor,
its row-Gram entries, and the selected `5 × 5` determinant.  Consequently,
for every fixed five-row injection and real threshold, the determinant event

\[
 \left\{e:\det(A_eA_e^{\mathsf T})\geq \delta\right\}
\]

is now a genuine measurable non-amplitude environment event.  This closes
the event-packaging part of the fixed-minor route.  It does not supply a
positive determinant threshold, compactness/continuity data, or a bound on
the complement of that event; those remain the actual analytic tail.
As throughout this implementation-first checkpoint, the new source has only
received static hygiene checks, not Lean/Lake/LSP or axiom verification.

### Analytic-tail audit: a fixed minor is not the high-probability margin

The fixed-five-row construction above is retained as a local rank certificate,
but it is not by itself an economical route to the manuscript probability
scale.  A fixed finite set of rows does not average over the width, whereas
the manuscript's actual fifth-margin argument first proves concentration of
the empirical sine and cosine covariance operators and then transfers the
limiting operator margin uniformly over the compactified chord chart.

Accordingly, the next genuine analytic deliverable is not another selected
minor: it is the finite-rank implementation of that covariance convergence,
its operator-norm perturbation through square roots and multiplication by the
chord section, and the resulting common-event complement estimate.  The
measurable determinant event remains useful for local certificates, but it
must not be advertised as proving the required high-probability tail.

### Implemented correction: finite-rank Markov control reaches the kick score

The preceding conclusion was too pessimistic.  A Hilbert-space Bernstein
theorem is not needed for the manuscript's final inverse-logarithmic ledger.
For each frozen non-amplitude fibre, the already formalized finite cosine
feature span has a coordinate Hilbert--Schmidt covariance energy whose exact
Markov charge is

\[
 \frac{2}{9n\,\varepsilon^2}.
\]

At every polylogarithmically small covariance radius `ε`, this is eventually
smaller than any prescribed inverse logarithm.  The existing covariance
bridge keeps the required error term `ε ‖f_ξ‖²`; its residual envelope is
already part of the same fibrewise tail rather than an independence claim.
Thus an external matrix-Bernstein library is neither required nor compatible
with the repository's fixed Lean 4.34rc2 toolchain.  The exponential finite
net route remains unnecessary and is not used.

This removes only the *amplitude-weighted* covariance step.  It does not
prove the distinct non-amplitude empirical sine/cosine covariance convergence
used to construct the uniform fifth singular-value margin.  The manuscript
uses Hilbert-row concentration for that geometric margin; an equivalent
finite-rank proof and its environment tail remain genuine analytic work.

`InitializationReferenceCosineCommonEnergyScoreTail.lean` now composes this
finite-rank Markov estimate, any contractive reference-cosine row combination
(including the full all-cosine family and the selected five-row minor), and
the normal-volume atlas.  It gives the literal compactified kick-score tail
with these explicit charges:

\[
 \Pr(E^c)+\frac{2}{9n\varepsilon^2}
 +\frac{1}{3R^2}+\operatorname{SmallBall}_5(\sigma,u)
 +\operatorname{UpperCommonEnergy}+operatorname{Atlas}.
\]

The composition has no new analytic premise.  Its remaining inputs are the
measurable environment event `E`, the unit-frequency and bias bounds on it,
the uniform fifth singular-value margin of the chosen literal finite analysis
map, and the separate upper common-energy tail.  The first two are ordinary
event packaging; the fifth-margin geometry and its environment-complement
tail are the genuine common-energy gap.  Independently, the manuscript still
requires an adaptive stopped-GD cavity/stability argument: this initialization
tail alone cannot control moving hidden features along the trajectory.

The same module now has a direct selected-five-row theorem.  It consumes an
injective `Fin 5` row selection and the literal selected-minor fifth singular
margin, then discharges the row-contraction premise automatically.  This is
the narrow public endpoint for the already measurable five-by-five determinant
route; it does not convert pointwise determinant positivity into a quantitative
uniform margin or charge its environment-failure event.

The new bridge and its root import have received only scoped static hygiene
checks under the active implementation-first instruction.  Lean/Lake/LSP and
axiom verification remain deferred; no unconditional main-theorem claim is
made.

### Direct-Taylor high-shell audit: the canonical Markov radii cannot close

The attempted direct-Taylor composition was deliberately not retained.  Its
only missing covariance-margin premise is structurally incompatible with the
manuscript schedule.  The branch chooses
`sourceOutputMarkovRadius n D = (log n)^(D+1)` with `D ≥ 0` and a similarly
growing strict-complement radius.  Meanwhile the manuscript fixes a growing
kick expansion `Λ = (log n)^λ` and logarithmic hidden rank.  In the literal
definition of `initializationDirectTaylorH10ActualCovarianceMargin`, already
the first transport loss contains the product

\[
 \sqrt r\,\Lambda\,\mathrm{highRadius}
 (B+\|g\|_{\ell^1}+\mathrm{highRadius}),
\]

which diverges at those choices.  The retained target determinant floor is a
fixed target-dependent positive constant.  Therefore no eventual scalar
proof can establish the required nonnegative margin for this high-shell
route; adding further Cauchy, determinant, or hitting wrappers would not move
the main theorem forward.

This is a useful negative result, not an unconditional formal theorem.  The
direct-Taylor modules remain as conditional local certificates, but the active
global route is the reference-cosine common-energy score tail above.  Its
remaining work is genuinely different: prove a non-amplitude fifth singular
margin with an environment-complement bound, an upper common-energy tail, and
then the adaptive stopped-GD closure.  The audit and cleanup received only
scoped static hygiene; Lean/Lake/LSP and axiom verification remain deferred.

### Lean 4.34rc2 stabilization of finite Gaussian and compression interfaces

Five previously failing finite interfaces have now been repaired without a
new axiom or an analytic premise.  `InitializationSourceOutputFiniteRankTrace`
opens the probability namespace needed for `HasGaussianLaw` and uses the
finite-dimensional trace formula with explicit linear-map coercions.
`InitializationStandardizedOutputAmplitudeFourthMoment` now proves the exact
fourth Gaussian moment and centered weighted-square identity using the
existing MGF and finite-sum APIs; its quadratic-Laplace consumer likewise
uses the existing Gaussian transform instead of a new concentration theorem.

`InitializationShiftedLegendreHilbertOrthonormalBasis` imports the existing
measurable shifted-Legendre analysis coefficients and Mathlib's finite
orthogonal-projection identities.  It therefore supplies the actual finite
Hilbert-compression coordinate matrix without re-proving a spectral theorem.
`InitializationOuterWeightNormalProjectionCoordinateTrace` now obtains its
normal-coordinate mass from Mathlib's idempotent-projection trace result.
Each edited module passed an individual Lean `4.34.0-rc2` check before a
subsequent interrupted dependency rebuild removed unrelated cached objects.

These are supporting finite-dimensional results, not a resolution of the
main theorem.  In particular they do not provide the missing quantitative
non-amplitude fifth singular margin, common-energy upper tail, or adaptive
stopped-GD transport.  The reference-cosine common-energy route remains the
economical active path.

### Follow-up Lean 4.34rc2 conditional-kernel repairs

The conditional-event integration helper now uses the current binary
monotonicity combinator, avoiding the obsolete one-sided addition inference.
The environment-dependent score comparison imports the existing integrability
interface rather than re-establishing it.  Finally, the frozen weighted cosine
covariance identities use current finite-sum application and rank-one
operator APIs.  These three edited files also passed individual local Lean
checks.  They only stabilize already-planned conditional interfaces: the
dynamic kernel identification and the analytic fifth-margin/upper-tail work
remain open.

### Verified conditional common-energy upper-tail plumbing

The scalar replicated-section energy is now defined in the lightweight module
`InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionEnergy.lean`.
This deliberately separates it from the rank-one normal-Gram and eigenfamily
stack: the conditional compactified-chord energy can be used without importing
the unrelated candidate/eigenfamily small-ball branch.

`InitializationCompactifiedChordConditionalAmplitudeTailTransport.lean` now
proves one generic conditional-law transport theorem for an arbitrary Borel
set (B\subseteq\mathbb R).  The earlier lower-tail result is its `Iic`
specialization, and a symmetric `Ioi` specialization transports a fibrewise
upper-tail estimate.  Both have literal raw-energy versions.  Thus a valid
fibrewise high-energy estimate has an exact route to the common-energy band
ledger; it no longer needs a duplicated conditional-kernel proof.

The same module uses the existing finite covariance contraction to prove the
deterministic interface

\[
 E_{\rm chord}(\xi)\le B^2\lVert f_\xi\rVert_2^2
\]

whenever every standardized Euclidean amplitude coordinate is bounded by
(B).  This is only a reduction to the already explicit coordinate and
residual-section tails.  It does **not** assert their simultaneous probability
bound, nor does it establish the distinct fifth singular-value reference
margin.

Scoped exact Lean `4.34.0-rc2` target builds passed for the new scalar core,
its Borel energy event, the deterministic energy-upper interface, the
compactified conditional-energy transport, and the repaired finite
compactified quadratic-remainder target.  The formerly reported exact targets
for conditional-kernel integration, the finite source-output trace, Gaussian
quadratic/fourth-moment interfaces, shifted-Legendre compression,
environmental score comparison, residual-section bound, and normal projection
trace also passed when checked individually.  No whole-project build was run.

There is a separate repository migration blocker outside this active path:
checking `InitializationCompactifiedScoreMeasurability` reaches the existing
`InitializationHiddenQuadraticSmallBallBridge` and
`InitializationActualCompressionSpectralCutoff` sources, which still contain
multiple Lean 4.34 API/proof errors.  The immediate finite remainder file was
repaired, but the two deeper branches were not used by, and do not block, the
reference-cosine common-energy route.  This is a verification-scope fact, not
an analytic result.

The next fixed-fibre upper-tail composition is also presently blocked at an
honest import boundary: the existing residual Markov-envelope source rebuilds
`InitializationSourceOutputSecondMoment` and
`InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian`, both
of which contain unresolved Lean 4.34 migrations.  The cap theorem therefore
stays as a verified deterministic interface; no unavailable residual-tail
theorem is silently imported or claimed.  Repairing those two prerequisite
modules is the shortest implementation path to the explicit fixed-fibre
upper-tail bound.

The genuine remaining analytic work is unchanged: a non-amplitude
environment fifth-singular margin with an explicit complement charge, a
simultaneous common-energy upper tail, and the adaptive stopped-GD
cavity/stability closure.  Consequently these verified interfaces do not
raise the conditional initialization reduction to the unconditional main
theorem.

### Verified fixed-fibre residual upper tail and its transport

The preceding import-boundary blocker has now been removed without repairing
the unrelated finite-test Gaussian branch.  The new lightweight module
`InitializationFrozenHiddenTaylorConditionalResidualSectionAffine.lean`
contains the affine residual identity and the finite normalized sine
synthesis.  `InitializationFrozenHiddenTaylorConditionalResidualEnvelope.lean`
therefore imports that core directly, rather than
`InitializationSourceOutputSecondMoment` or
`InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian`.
Its exact second-moment calculation is a finite coordinate expansion, so the
generic Markov interface does not add an artificial completeness assumption
on its Hilbert target.

`InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail.lean`
then proves the genuine fixed-fibre estimate

\[
 \Pr\!\left(B^2(C+R)^2<E_{\rm chord}(\xi)\right)
 \leq \sum_{k=1}^n2e^{-B^2/(2/3)}+
 \frac{(1/3)S^2}{R^2}.
\]

Here `B` is the coordinate cap, `C` bounds the zero-amplitude residual
section, and `S` bounds the compactified chord section on the normalized
source interval.  The first term is the existing finite standardized-Gaussian
coordinate union tail; the second is the new affine-residual Hilbert--Schmidt
Markov tail.  The theorem is also transported through the existing conditional
kernel, charging only the complement of a measurable non-amplitude event on
which the `C` and `S` bounds hold.

Scoped exact Lean `4.34.0-rc2` builds passed for the affine core, the residual
envelope, and the new compactified residual upper-tail transport.  No
whole-project build was run.  This closes the earlier *fixed-fibre* upper-tail
plumbing gap, but not the analytic construction and probability estimate for
the uniform environment event, the fifth singular-value reference margin, or
the adaptive stopped-GD cavity/stability closure.  Hence it remains a
conditional initialization result, not the unconditional main theorem.

### Explicit unconditional compactified common-energy upper tail

The conditional environment input in the preceding upper-tail transport is
now discharged for the literal compactified chord.  On the existing
non-amplitude unit-frequency support event, the compactified chord section is
bounded by one, and that event has exactly zero complement mass.  The only
remaining zero-amplitude residual offset is the output bias plus the fixed
trigonometric target envelope.  A strict non-amplitude output-bias event was
introduced so that its complement pulls back *exactly* to the project's
closed output-bias Gaussian tail; no boundary-probability convention is
needed.

Consequently
`measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias`
gives the raw initialization upper tail with the three explicit charges

\[
 2e^{-C^2/(2\,\operatorname{Var}_{\rm bias})}
 + \sum_{k=1}^n2e^{-A^2/(2/3)}
 + \frac{1}{3R^2},
\]

above the deterministic ceiling
\(A^2(C+\lVert\mathrm{target}\rVert_{\ell^1}+R)^2\).  Here `C` is the
output-bias cap, `A` the standardized amplitude coordinate cap, and `R` the
affine residual radius.  This is a genuine unconditional high-energy bound
for the compactified common energy, not merely a conditional interface.

While exposing the unit-frequency support route, the scoped source
`InitializationNonAmplitudeFrequencySupport.lean` also received the same
Lean 4.34 set-preimage-complement migration repair.  Exact local target
builds passed for that support module and for the full residual upper-tail
module; no whole-project build was run.

This resolves the common-energy **upper** tail in the active initialization
route.  The main theorem remains open because its lower-tail side still needs
the quantitative non-amplitude fifth singular-value margin (and its failure
probability), followed by the adaptive stopped-GD cavity/stability closure.

### Verified finite-test lower-tail Gaussian interface

\`InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian.lean\`
now imports the shared affine residual core instead of redeclaring it.  The
finite-test affine identity, Gaussian law, covariance-Gram identity,
fifth-singular small-ball estimate, and its push-forward energy consequence
all typecheck again under Lean \`4.34.0-rc2\`.  The migration makes the
previously implicit test-map parameter \`M\` explicit where Lean cannot infer
it, uses the current cancellation lemma for positive scalar factors, and
keeps the existing finite-test map's exact \`L²\` topology instance.

The lower-tail proof is still conditional on the supplied fifth singular
value.  This verification only restores the finite-dimensional Gaussian
reduction; it neither supplies the non-amplitude environmental margin nor
its complement probability bound.

### Verified conditional reference-cosine lower-tail chain

The reference-cosine finite-test route now builds end to end under Lean
`4.34.0-rc2`.  The repaired chain includes the finite covariance second
moment, cosine-feature span and coordinate representations, Hilbert--Schmidt
Markov tail, finite-net transport, conditional covariance Markov comparison,
and the final reference-cosine small-ball composition.  Its exact target is
`InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall`.

Thus the existing theorem that combines the fifth-singular finite-test
small-ball bound with the covariance/envelope charges is live again.  Its
remaining hypotheses are intentionally unchanged: a positive fifth
singular-value margin for the selected tests and the stated covariance
good-event input.  Establishing these uniformly for the non-amplitude
environment, with the required complement tail, is still the analytic
lower-tail gap before the separate adaptive stopped-GD closure.

The deterministic selected-five-row certificate is independently verified by
`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor`:
a positive selected Gram determinant yields a positive fifth singular value
and hence supplies the existing conditional small-ball interface.  The
companion measurability wrapper is now also verified at Lean's default
heartbeat budget: factoring its large composites through private measurable
helpers makes the exact module target build without an override.  This proves
only measurability of the literal selected-minor data; it does not manufacture
a determinant lower tail or its probability bound.

The new verified deterministic quantitative bridge
`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorQuantitativeMargin`
removes the former compactness-only loss: for the literal selected five-row
Gram, a determinant floor `delta` and a positive trace ceiling `T` give the
explicit fifth-singular margin `sigma` whenever
`0 < sigma` and `sigma^2 <= delta / T^4`.  It is finite-dimensional algebra,
not a stochastic estimate.  The remaining lower-tail work is therefore
sharply separated into an actual non-amplitude environmental determinant tail
for this moving chord coefficient matrix and its integration with the
existing conditional small-ball theorem.  The trace side is no longer an
open premise in the compactified-chord specialization:
`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorTraceBound`
proves both the coarse trace bound `5` and its scale-correct refinement
`5 / n` on the existing unit-frequency event, whose complement has zero mass.
The companion
`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorSmallBall`
target verifies the direct determinant/trace-to-fifth-power small-ball
adapter.  Neither result supplies the determinant tail itself.  The separate
adaptive stopped-GD cavity/stability closure remains after that initialization
step.

The compactified-chord specialization is now also a verified local target:
`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorCompactifiedChordSmallBall`
uses unit-frequency membership to fill the trace premise with `5 / n` in its
scale-preserving theorem (and retains the earlier coarse `5` version).  Its
only spectral assumption is therefore a positive determinant floor for a fixed
injective selection of five reference-cosine rows.  The determinant threshold
event is Borel by the repaired measurability module.  The next analytic theorem
must bound that event's non-amplitude push-forward complement; the existing
source-trigonometric determinant tails concern a different matrix and are not
used as a substitute.

### Analytic determinant-tail boundary

The remaining determinant theorem cannot be an unconditional concentration
statement around one deterministic matrix.  A fixed selected minor retains its
five selected random rows even after the other rows are averaged.  The honest
two-level route is to condition first on the outer-weight-free environment and
those selected rows, prove an entrywise concentration estimate for the
remaining product-Gaussian rows around that conditional population Gram, and
then prove a conditional population nondegeneracy (or finite-dimensional
anti-concentration) bound for the selected rows.  Only their combination can
give the required decreasing determinant-failure probability.

At the natural normalization the selected analysis entries are `O(1 / n)`,
the Gram determinant has scale `n^-5`, and a conditional population gap
`kappa` supplies a determinant floor of order `kappa^5 / n^5`.  This is the
next analytic gap; finite-row concentration alone cannot remove the
selected-row anti-concentration charge.  The verified `5 / n` trace refinement
now preserves the corresponding singular-value scale:
`sigma^2 <= (kappa^5 / n^5) / (5 / n)^4`, hence order `kappa^5 / n`.

### Source-only fibrewise adaptive-minor bridge

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveOn`
now states the economical selector step that is genuinely available without a
measurable-selection theorem. If every environment in a set `E` has *some*
injective five-row minor with determinant at least `delta`, its source proof
fixes that environment, eliminates the existential witness inside its fibre
proof, and applies the `5 / n` trace margin. It concludes the literal
conditional fifth-power reference-cosine energy small ball with
`sigma^2 <= delta / (5 / n)^4`.

The theorem is intentionally fibrewise: it asserts neither measurability of
the selected index tuple nor a probability bound for the determinant event.
This is the correct import boundary because the existing global common-energy
tail module currently depends on unrelated normal-coordinate/eigenfamily
sources that do not compile. The current source has not been Lean-checked: a
targeted attempt stopped before parsing because the required imported `.olean`
artifact was absent. Its remaining mathematical input is still the analytic
determinant-tail certificate described above, not a missing selection argument.

### Verified measurable adaptive-minor energy reduction

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveEvent`
now defines the literal event that *some* injective selected five-row
reference-cosine minor has determinant at least `delta`.  Because the selector
type is finite, the event is a finite union of the previously verified fixed
minor events and is measurable.  A total classical selector is used only in
fibre proofs; its injectivity and determinant certificate are proved on that
event.

The new global coefficient-energy theorem combines this selector with the
existing finite-rank Markov and `5 / n` trace bounds.  It has no selection,
frequency, or fixed-minor premise: its only environmental charge is the
push-forward measure of the complement of this named adaptive determinant
event.  The unit-frequency complement cancels exactly at zero measure.  This
does not establish the analytic determinant-tail rate, but it reduces that
remaining theorem to one explicit measurable event and makes it immediately
consumable by the existing energy chain.

### Stopped dynamics: only the scalar logarithmic ledger remains

The finite stopped-region route is already the economical dynamics endpoint.
`InitializedMMNNStoppedRegionCertificate` proves paper-horizon capture and
the post-entry geometric estimate on its same good event. The subsequent
`InitializationStoppedDynamicsCalibrationLedger` needs only its explicit
per-good-sample `horizon_budget` inequality to transfer that capture to the
manuscript logarithmic horizon. Thus the remaining dynamic deliverable is a
uniform initialization-energy/logarithmic scalar estimate that proves this
budget; it is not a global `ScheduledTrajectoryConditions` theorem.

This does not merge with the reference-cosine gap. The old source five-row
logarithmic determinant tail concerns a different source-trigonometric Gram,
and no equality or transport theorem identifies it with the literal frozen
Hidden-Taylor reference-cosine minor. It therefore cannot be used to discharge
the latter determinant tail. Once a genuine good event and the scalar budget
are supplied, the existing stopped-region ledger already gives the desired
fixed-horizon hitting and geometric conclusions.

### Verified eventual logarithmic horizon budget

`InitializationHorizonBudgetAsymptotics` now discharges the scalar asymptotic
part of the preceding ledger.  For the selected exponent choices it proves,
eventually in `n`, that the reciprocal effective rate times the logarithm of a
fixed energy cap over the manuscript tolerance `log(n)^(-zeta)`, plus the
fixed additive slack, is bounded by the selected logarithmic time exponent.
The proof uses Mathlib's real-power asymptotics to absorb the `log log n`
factor into the explicitly positive `deltaExp` exponent slack.

The companion stopped-region corollary lowers the displayed additive slack
from two to one, exactly matching
`InitializationStoppedDynamicsCalibrationLedger`'s `horizon_budget` field.
Thus any good event with the deterministic energy-cap input can consume this
eventual scalar result without a further ceiling or logarithm comparison.
The ledger now has that energy-cap bridge explicitly: on a non-captured
sample it compares the actual paper horizon with the fixed-cap horizon, while
the captured branch closes at time zero.  This consumes no moving-feature or
probability hypothesis beyond the existing stopped-region certificate.
The shared fixed-cap paper-horizon monotonicity utility also now builds under
Lean `4.34.0-rc2`, so canonical stopped-radius consumers no longer rely on a
stale pre-upgrade object file.

This is exactly the economical Step 5 numerical comparison: it keeps the
probabilistic good event, analytic determinant tail, residual calibration, and
stopped-region hypotheses separate.  It supplies no new initialization event
or all-time trajectory assertion, but removes the standard asymptotic scalar
lemma from the remaining dynamics handoff.

### Verified adaptive-minor reduction with an explicit bias charge

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveBias`
adds the missing realizable localization to the adaptive determinant route.
Its eventwise theorem accepts any measurable, frequency-supported environment
event carrying the literal adaptive determinant certificate and applies the
five-row choice only inside each fibre.  The global specialization intersects
that event with the existing strict output-bias cap.  Consequently the former
unusable premise that the Gaussian output bias be bounded on every
determinant-good environment is gone.

The verified coefficient-energy lower tail now has exactly two environmental
terms: the complement of the measurable adaptive determinant event and the
existing one-dimensional Gaussian output-bias tail.  The frequency complement
still cancels at zero mass; the covariance, residual-envelope, and fifth-power
Gaussian amplitude terms remain explicit.  Thus the only new analytic input
needed for this initialization route is a quantitative tail for the named
adaptive reference-cosine determinant event.  No determinant rate, score-tail
transport through the presently broken normal-volume modules, or stopped-GD
closure is claimed by this reduction.

The same verified module now combines that lower tail with the independently
verified residual upper tail to bound the complement of the literal
`initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent`.
The lower endpoint is the adaptive-minor energy floor and the upper endpoint
is the explicit coordinate-cap/residual envelope.  This gives the exact raw
common-energy band preimage used by the downstream score-transfer interface;
the displayed bound retains the determinant complement, bias tail, finite-rank
and envelope charges, fifth-power term, coordinate Gaussian tail, and residual
Markov tail separately.  It is an initialization energy-band reduction, not a
claim that the unrelated broken normal-volume score modules now compile.

### Lean 4.34 repair of the covariance-eigenfamily tail interface

`InitializationEnvironmentDependentFrozenHiddenTaylorEigenfamilySmallBall`
has been ported to Lean `4.34.0-rc2` and its exact Lake target now builds.
The repair uses the current finite Euclidean coordinate projection API,
current measurable-inner lemmas, explicit finite-index inference, and the
current determinant permutation orientation.  Its direct downstream target,
`InitializationReferenceCosineCommonEnergyScoreTail`, also builds locally.

This restores the older normal-volume infrastructure as a usable verified
interface.  It does not identify its source-trigonometric determinant event
with the literal adaptive reference-cosine minor, so it supplies no missing
quantitative determinant tail and does not change the remaining analytic or
stopped-dynamics proof obligations.

### Direct-Taylor high-shell route audit

The logarithmic-rank direct-Taylor `H^10` files provide a distinct probability
ledger: fixed source-trigonometric five-row and target-reference determinant
tails feed an actual-covariance high-shell event, and the finite stopped-prefix
argument converts that event to hitting once its displayed scalar hypotheses
are supplied.  This route is useful reusable infrastructure, but is not an
unconditional proof of the manuscript theorem.  In particular, its final
canonical hitting theorem still requires the explicit transport, covariance
margin, and ballwise PL-scale inequalities.  No eventual calibration of those
three inequalities is present.

This route also does not repair the adaptive reference-cosine path by name:
the source-trigonometric row Gram and the adaptive reference-cosine minor are
different matrices, and the repository has no transport or equality theorem
between them.  Consequently the two honest remaining completion fronts are
still either a quantitative tail for the literal adaptive minor plus its
moving-feature closure, or a full scalar calibration of the separate
direct-Taylor high-shell route.  Neither may be replaced by a conditional
certificate or by reusing the other route's determinant tail without a proved
bridge.

The direct-Taylor audit also identifies why its scalar calibration is not a
routine logarithmic comparison.  Its high covariance radius contains
`sourceOutputMarkovRadius n sourceD = log(n)^(sourceD + 1)`, and the actual
covariance margin subtracts positive terms proportional to both that radius
and `sqrt(r) * |expansion|`.  At the manuscript rank and expansion scales,
these are growing factors, whereas the target determinant floor feeding the
positive term is fixed by the target-reference construction.  A successful
direct-Taylor completion would therefore need a sharper source-output control
or a different covariance comparison, not merely smaller post-entry learning
rates.  This is an obstruction diagnosis from the literal definitions, not a
claimed impossibility theorem.

`InitializationDirectTaylorH10MarginBarrier` now records the exact algebraic
barrier in Lean: nonnegative actual-covariance margin forces the sum of its
two literal transport penalties below the target-determinant contribution;
strict violation makes the margin negative.  Hence changing only the
post-entry schedule cannot repair this route.  This rules out an accidental
``scheduler-only'' completion claim while leaving open a sharper covariance
comparison or source-output estimate.

### Fixed-minor access to the adaptive event

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveEvent`
now proves the exact inclusion of every injective fixed selected-minor
determinant event into the adaptive determinant event, and hence the reverse
complement-measure inequality.  This is the smallest valid bridge by which a
future quantitative tail for a specific literal reference-cosine minor can be
used by the adaptive energy-band reduction.  It does not create such a tail:
the currently available source-trigonometric tail concerns a different
matrix, so its reuse still requires a separately proved identification or
transport estimate.

### Required conditional split for the adaptive determinant tail

The available complete-row Hoeffding proofs apply to a matrix with fixed test
functions after conditioning on the common non-outer-feature environment.  A
literal reference-cosine minor has a different dependency pattern: its five
selected cosine rows are random tests, while its Gram still sums over all
amplitude columns.  The economical remaining construction is therefore a
row split, not a direct invocation of the old source-test tail.  It must
condition on a small anchor block that fixes five cosine tests and the inner
chord, remove those anchor columns, and apply bounded-row concentration only
to the independent remaining columns.  A separate anchor-good event must
give a quantitative lower bound for the resulting conditional population
five-by-five Gram; many independent candidate anchor blocks can then amplify
that event to the required inverse-logarithmic failure rate.

The exact anchor/remainder conditional-law reindexing is now available, but
the conditional population-margin certificate is not.  That margin and its
quantitative lower tail are substantive analytic/probabilistic obligations.
The existing source-trigonometric Hoeffding theorem cannot supply them because
its five tests are fixed before all outer rows are sampled.

### Verified finite anchor/remainder row split

`InitializationOuterFeatureMatrixAnchorRemainderIndependence` now exposes a
selected finite block of complete outer phase/weight rows and its complement
as measurable random vectors, and proves that those two vectors are
independent.  The proof reuses the existing joint independence of the raw
outer rows, with no new probabilistic assumption.

The same module proves, using Mathlib's fibrewise-independence conditional-law
theorem, that the complementary rows retain their exact conditional law after
both the common non-outer-feature environment and a disjoint anchor block have
been fixed; every such fibre is proved equal to the literal finite product of
the complementary row laws.  This is the exact finite row split needed by the
planned anchor construction.  It does not provide a population spectral margin
or determinant tail; those remain the next separate analytic obligations.  The
new theorem prevents the proof from silently treating overlapping row blocks as
independent.

`InitializationOuterFeatureMatrixAnchorRemainderReassembly` supplies the
matching measurable inverse construction: it assembles a full phase/weight row
array from an anchor block and its complement, proves both projections recover
their inputs, and proves exact recovery of the actual initialized row array.
Together with the older raw-coordinate reassembly, this permits future
conditional fibre statements to evaluate the literal reference-cosine matrix
on independently resampled complement rows without changing the experiment.

### Verified literal reference-cosine anchor decomposition

The new `InitializationReferenceCosineAnchorPhase`, `...AnchorL2`,
`...AnchorMatrix`, `...AnchorFiber`, and `...AnchorGram` modules make that
conditional split apply to the actual compactified reference-cosine minor.
They prove that its compactified chord section is fixed by the common
environment, and that a minor entry with cosine row `s i` and sine column `k`
depends on the complete outer rows only at `s i` and `k`.  The argument is at
the literal frozen phase and `L²` representative level; it does not replace
the moving cosine tests by the old fixed source tests.

For every fixed selector, the literal `5 × 5` Gram entry is additionally
decomposed exactly into the five selected anchor columns and the complementary
columns.  The latter are now governed by the already-verified conditional
product law after the anchors are fixed.  This closes the formal dependency
and reindexing gap before a conditional concentration argument.  It supplies
neither a conditional population lower bound nor a determinant lower-tail
estimate: those remain the analytic tail that must be proved.

`InitializationReferenceCosineAnchorRemainder` makes the last statement
literal: after all selected cosine rows are included in the anchor set, each
complementary compactified minor entry equals a function of the common
environment, the fixed anchor rows, and exactly one complementary row.  Thus
a later concentration proof can apply the product-fibre law to the genuine
reference-cosine summands; it still needs a separate population-margin input.

### Verified anchored conditional concentration and determinant splice

The anchor/remainder route now reaches the literal conditional concentration
statement.  On the common inner-frequency support event, every complementary
minor entry is bounded by `n⁻¹`, so each Gram summand lies in
`[-n⁻²,n⁻²]`.  The exact complementary product law and `iIndepFun` result
therefore give both Hoeffding tails and their `25`-entry union for the actual
centered complementary Gram matrix.

The new population matrix is not an invented reference: it is the finite
anchor-column contribution plus the exact product-fibre expectation of every
complementary summand.  The formal bridge proves that the literal reassembled
minor Gram minus this matrix is precisely the centered matrix.  Consequently,
if this conditional population matrix has a stated entrywise determinant
stability margin, the literal minor satisfies the corresponding finite
Hoeffding determinant tail.  What remains is exactly to prove that margin,
with a quantitative lower-tail bound over the common environment and random
anchor rows, and then to amplify independent anchors to the manuscript's
inverse-log failure rate.  No unconditional determinant tail is claimed.

### Verified conditional-law transport to the literal raw minor

`InitializationReferenceCosineAnchorPopulationMeasurability` proves that the
reassembled anchored determinant-failure set is jointly measurable in the
common environment, anchor rows, and complementary rows.  The new transport
theorem applies the exact conditional law of complementary rows to any
measurable population-margin event.  Its conclusion is the actual
initialization-space determinant tail: the probability of a literal anchored
minor failure is at most the exposed margin-event complement plus the explicit
`50`-term Hoeffding charge.

`InitializationReferenceCosineAnchorPopulationTailBridge` proves that this
reassembled event is exactly the raw compactified reference-cosine selected
minor event, including its dependent chord-continuity witness.  Thus the tail
is now usable by the fixed-minor-to-adaptive event inclusion already present in
the repository.  The remaining missing input is unchanged: a measurable,
quantitative conditional-population determinant margin over random anchors and
the common environment, followed by independent-anchor amplification.  This
does not assert an unconditional adaptive determinant tail or any stopped-GD
conclusion.

The new adaptive-margin composition performs the remaining finite event
bookkeeping: an injective fixed minor tail becomes a tail for the measurable
adaptive determinant event under the non-amplitude law.  Therefore one
measurable anchor population-margin event now implies the exact adaptive tail
format consumed by the initialization energy-band reduction, with no
unproved matrix identification.  Its only undischarged term is the probability
of that anchor population-margin event's complement.

`InitializationReferenceCosineAnchorPopulationEnergyTail` now carries this
statement one literal step farther: it substitutes the population-margin tail
into the compactified common-energy reduction.  The actual common-energy lower
tail is therefore bounded by that exposed population-margin complement, the
explicit complementary-row Hoeffding charge, and the already displayed bias,
covariance-Markov, residual, and Gaussian small-ball charges.  This is a
conditional composition only: it does not prove the population margin's
probability estimate, independent-anchor amplification, or stopped-GD closure.

### Verified deterministic anchor-margin reduction

`InitializationReferenceCosineAnchorColumnTraceBound` proves directly on the
literal common-frequency event that every exposed anchor entry is at most
`n⁻¹`.  Hence its `5 × 5` anchor-column Gram has trace at most
`5 · |S| · n⁻²`; this is deterministic and requires no extra concentration
argument.

`InitializationReferenceCosineAnchorPopulationQuadraticMargin` and
`...AnchorPopulationDeterminant` combine that fact with the exact PSD
anchor/remainder decomposition.  If the anchor set contains the five selected
rows and its literal column Gram has determinant at least `d ≥ 0`, then the
conditional population determinant is at least
`(d / (5 · |S| · n⁻²)^4)^5`.  Thus the only unresolved initialization margin
is a quantitative lower-tail estimate for that concrete finite anchor Gram.
This is still a deterministic implication, not such a tail estimate, an
inverse-log amplification, or a stopped-GD conclusion.

### Explicit remaining anchor-determinant tail

The new `...AnchorPopulationQuadraticTail` uses the already implemented
entrywise quadratic perturbation lemma and the PSD of every realized Gram.
It replaces the earlier arbitrary determinant-continuity radius with an
explicit loss of `5 · epsilon` in the quadratic margin.  Consequently,
`...AnchorDeterminantTail` and its transport modules prove the literal
Hoeffding determinant and energy tails from a lower bound on the exposed
anchor-column Gram alone.

`...AnchorColumnMeasurability`, `...AnchorColumnGramMeasurability`, and
`...AnchorColumnEvent` make the remaining event concrete and measurable:
the common inner-frequency support holds and the literal finite anchor-column
Gram determinant is at least `a`.  The final energy statement now charges
only the complement of this precise event, plus the displayed Hoeffding,
bias, covariance, residual, and Gaussian small-ball terms.  No probability
bound for that complement has been proved here.  Establishing its uniform
quantitative lower tail, then independent-anchor amplification and the
stopped-GD closure, remains necessary for the unconditional main theorem.

### Verified direct anchor-to-minor splice

`FiniteGramColumnRestriction` proves the finite deterministic fact that a row
Gram can only increase when further columns are retained.  The literal
five-row anchor matrix is now identified exactly with the restriction of the
reassembled initialized minor to its anchor columns.  Consequently, a positive
anchor determinant and its trace ceiling give a lower determinant floor for
the full literal minor without sampling or concentrating the complementary
rows.

`InitializationReferenceCosineAnchorDirectTail`, `...DirectAdaptiveTail`, and
`...DirectEnergyTail` carry that deterministic floor through the existing
fixed-minor, adaptive-minor, and compactified-energy reductions.  The final
energy statement charges only the complement of the measurable literal
anchor-column margin event, together with the pre-existing bias, covariance,
residual, and Gaussian small-ball terms; the complementary-row Hoeffding
charge has been removed from this route.

This is a sharper deterministic transport, not an analytic tail bound.  The
remaining task is still a quantitative lower-tail estimate for the literal
anchor-column Gram event, followed by independent-anchor amplification and
the stopped-GD/horizon calibration closure required by the main theorem.

### Lean 4.34 source-output moment repair

`InitializationSourceOutputSecondMoment` now typechecks under Lean 4.34rc2.
The migration uses the current finite-sum inner-product and integrability
lemmas, converts the diagonal coordinate product explicitly to a square, and
obtains output `L²` integrability by composing the already available Euclidean
Gaussian `MemLp` fact with the deterministic continuous linear source map.
The exact one-third second-moment identity and its width-free Markov tail are
therefore locally verified again.  This repairs reusable probability
infrastructure only: it provides no lower tail for the literal anchor Gram and
does not change the two remaining analytic/dynamical completion fronts above.

`InitializationSourceOutputConditionalTail` is likewise locally verified
again.  It transports that fixed-environment Markov bound through the exact
non-amplitude conditional kernel; the Lean 4.34 repair replaces a removed
mapped-empty simplification with `measure_empty` and unfolds the scalar norm
wrapper only at the fiberwise tail step.  Thus the ordinary source-output tail
is available conditionally without a new analytic assumption, but it remains
an upper-tail control and cannot substitute for the required anchor-Gram lower
tail.

The targeted Lean 4.34 repair also rechecks
`InitializationStandardizedOutputAmplitudeRotationInvariance`: the actual
standardized Euclidean amplitude law is invariant under every deterministic
real linear isometry.  Its proof now invokes the existing covariance-map,
continuous-linear-map integral, and Gaussian-extensionality results with the
current APIs.  This makes spectral-coordinate reductions reusable again, but
does not turn a nonlinear determinant lower-tail problem into a standard
Gaussian rotation argument.

### Verified adaptive five-row minor reduction

The new compactified reference-cosine five-row modules are locally verified.
On unit inner-frequency support they establish the literal selected-minor
entry and trace ceilings, convert a positive five-by-five Gram determinant
into the fifth singular-value margin required by the existing Gaussian
small-ball theorem, and specialize it to the compactified chord section.  The
finite family of injective selectors makes the existential adaptive-minor
event measurable; its fibrewise selector is then sufficient for the
conditional-energy and bias-cutoff reductions.

This removes selection and finite-matrix bookkeeping from the active route.
The adaptive event's quantitative probability remains an explicit term: no
lower-tail estimate for that literal determinant event, no independent-anchor
amplification, and no stopped-GD closure is claimed by these files.

### Lean 4.34 direct-Taylor H¹⁰ operator repair

`BoundedIntervalSobolev10Algebra` and
`InitializationDirectTaylorH10Operator` are locally verified again.  The
zero-jet proof now uses the current `WithLp`/`Lp` representatives, while the
operator proof explicitly transports finite sums through the two `WithLp`
layers and uses the existing zeroth-derivative and scalar-action identities.
The direct-Taylor finite-column operator and its remainder Hilbert--Schmidt
identity are therefore available to downstream H¹⁰ spectral work.

This is a Lean 4.34 interface repair, not the missing high-shell calibration:
the direct H¹⁰ route still needs its actual covariance probability event and
the sharp scalar comparison identified above.

### Lean 4.34 continuous spectral-cutoff repair

`InitializationActualCompressionSpectralCutoff` now locally typechecks under
Lean 4.34rc2.  The repair uses the current CFC positive-part and matrix-order
interfaces, keeps the continuous cutoff range measurable, and transports the
orthogonal-complement contraction through the current star-projection API.
It restores the deterministic strict-high/complement compression split used by
the direct-Taylor H¹⁰ route; the file has no `sorry` statements and was checked
directly with `lake env lean`.

This is still a deterministic interface repair.  The high-shell covariance
margin remains obstructed by its growing source-output transport penalties, so
the repair supplies neither the missing lower-tail probability estimate nor an
unconditional stopped-GD conclusion.

### Finite independent-anchor amplification core

`FiniteIndependentAmplification.lean` now packages the exact Mathlib product
identity for a finite `iIndepFun` family as the only amplification estimate
needed by the anchor plan.  If each measurable failure event has probability
at most `q`, the probability that all finite trials fail is at most
`q^m`.  The proof reuses `iIndepFun.measure_inter_preimage_eq_mul`; it adds no
probabilistic assumption and has no `sorry` or nonstandard axiom.

This is deliberately an abstract, conditional component.  The initialized
anchor events share the non-amplitude environment, so a future application
must first prove conditional independence of disjoint five-row blocks and a
uniform one-anchor failure bound.  In particular, this does **not** establish
the missing literal anchor-Gram lower-tail estimate, its inverse-logarithmic
amplification rate, or the stopped-GD closure.

`InitializationOuterFeatureMatrixAnchorSupport.lean` also now proves that an
interior common environment together with arbitrary finite anchor-weight rows
and interior anchor phases lies in the support of the exact initialized
environment--anchor law.  This reuses the finite-product support already
proved for the initialization distribution and the continuous raw coordinate
projection.  It makes a future positive-probability argument concrete: a
continuous, strictly positive literal anchor determinant at such a witness
would give a positive-probability margin event.  It still gives neither a
quantitative neighbourhood mass nor a uniform-in-environment lower bound, so
it cannot by itself supply the required amplified tail.

`InitializationReferenceCosineAnchorColumnWitness.lean` turns that support
fact into the exact topological reduction for the literal measurable
anchor-column event.  A continuous strictly positive determinant at one
supported point supplies a positive-probability supported margin event; the
almost-sure frequency support is inserted without any extra charge.  This is
only a base-success statement.  The still-missing mathematical work is an
explicit continuous positive witness together with a quantitative, uniform
neighbourhood-mass lower bound strong enough for the finite amplification
core.  No such estimate is claimed by the new theorem.

### Verified finite-coordinate continuity layers

The new continuity modules locally verify the finite algebra below the
reference-cosine anchor determinant.  The row-linear hidden-Taylor
coefficient is jointly continuous in its uniform fixed block and Gaussian
row; this yields continuity of the exposed hidden-Taylor matrix, its finite
polynomial, frozen phase, and frozen sine/cosine source features.  The
compactified chord section is also jointly continuous in the exposed
environment and its source variable.  Separately, the non-amplitude lift,
outer-weight data projections, full outer-feature reassembly, and the
zero-complement anchor reassembly are continuous finite-coordinate maps.

These are verified ingredients for proving continuity of the literal
anchor-column determinant.  The remaining bridge is the compact parametric
integral that forms each reference-cosine coefficient after all of those
maps are composed.  A direct one-file composition through that `L²`/integral
normal form exceeded 800,000 Lean heartbeats, so it has deliberately not
been retained as an unverified wrapper.  Thus the witness theorem still
requires determinant continuity and positivity; neither has been promoted to
a proved result, and the quantitative anchor-margin tail remains the main
analytic gap.

### Verified compact-source reference-cosine continuity splice

The compact-source `L²` lift has been repaired for Lean 4.34rc2 by making its
target Borel structure explicit at the sole measurability consumer.  The new
cosine and compactified-chord sine lifts then express the literal frozen rows
as jointly continuous `L²` fields, rather than attempting an unbounded
Bochner dominated-convergence argument.

The resulting selected five-row Gram determinant is now source-level
continuous in the non-amplitude environment.  A compactness splice minimizes
that determinant directly and combines the minimum with the existing
unit-frequency trace ceiling and determinant--trace singular-value inequality.
This avoids the unavailable Mathlib continuity API for `singularValues` and
therefore removes a conditional continuity hypothesis from the finite-margin
reduction.

Each changed source passed its individual Lean `4.34.0-rc2` check, a scoped
zero-`sorry` audit, and an axiom audit allowing only Mathlib's standard axioms.
No project build was run.  This remains deterministic compactness plumbing:
the open work is construction and quantitative probability of a compact
positive-determinant event, independent-anchor amplification, and the
stopped-GD/horizon closure.  No unconditional main-theorem claim follows.

### Verified selected stopped-horizon scalar splice

`InitializationSelectedStoppedHorizon` now applies the eventual logarithmic
budget ledger directly to an `InitializedMMNNStoppedRegionCertificate`.  Thus,
for the selected manuscript step, tolerance, and horizon parameters, every
stopped-region certificate with the stated entry-energy cap yields the fixed
horizon hitting-probability inequality eventually in width.  This source
passed an individual Lean `4.34.0-rc2` check, a zero-`sorry` audit, and an
axiom audit allowing only Mathlib's standard axioms.

This discharges scalar parameter bookkeeping only.  The stopped-region
certificate itself, including its high-probability initialization event and
moving-feature control, remains an input; the literal anchor-determinant
lower tail and its independent-anchor amplification remain the leading
unconditional analytic gap.

### Verified anchor-column determinant continuity

`InitializationReferenceCosineAnchorColumnContinuity` composes the verified
compact-source selected-minor continuity with zero-complement finite anchor
reassembly.  It proves joint continuity of every literal anchor column and
of its `5 × 5` Gram determinant in the common environment and exposed anchor
rows.  The supported interior-witness reduction consequently no longer
assumes determinant continuity: it needs only an interior point where the
literal determinant is strictly positive.  The new finite Gram bridge also
obtains that positivity from linear independence of the five literal exposed
rows, reusing Mathlib's rectangular-Gram positive-definiteness theorem.

All three changed source files passed their individual Lean `4.34.0-rc2`
checks, zero-`sorry` audits, standard-axiom audits, and source-width checks.
This is a qualitative entrance to the anchor route, not its probability
closure: constructing the row-independence witness and deriving a
width-uniform quantitative mass bound (then independent-anchor amplification)
remain open.

### Lean 4.34 targeted regression clearance

The nine targets in the earlier Lean 4.34 failure report now each pass direct
source checking: the conditional-kernel integration, score-family comparison,
residual-section bound, standardized-amplitude Laplace and fourth-moment,
shifted-Legendre Hilbert basis, compactified quadratic remainder, normal
projection trace, and source-output finite-rank trace modules.  This was a
targeted regression check only; no project-wide build was run.  It clears the
reported `HasGaussianLaw`/parser symptom and its dependent-target list, but
does not alter the remaining analytic determinant or stopped-GD obligations.

A later source-only follow-up aligns
`InitializationSourceOutputFiniteRankTrace` with the same
`HasGaussianLaw.Independence` import used by the working Gaussian-map modules.
Its static diff check is clean; because the current implementation-first batch
defers Lean/Lake checks, this precise import amendment has not itself been
recompiled and is not a new verified regression claim.

### Verified adaptive compact-rank reduction

`AdaptiveCompactMargin` takes the finite maximum of the literal determinants
over all injective five-row selectors.  Its compactness theorem upgrades a
pointwise positive selected minor on a compact environment set to one common,
measurable adaptive determinant floor, and its measure corollary bounds the
resulting adaptive-event failure by the compact certificate's complement.  The new
`AdaptiveCompactTail` splice substitutes precisely that complement into the
already verified conditional-energy small ball, including the explicit bias,
covariance, envelope, and five-dimensional Gaussian terms.  The related
`AdaptiveCompactEnergyBand` splice carries the same replacement through the
literal common-energy band consumed by score transfer.  The related adaptive-on
and adaptive-event files also now pass direct source checks.

This isolates the exact unresolved analytic input: construct a compact set
with a width-uniform probability bound whose every environment has one
positive literal selected minor.  Compactness neither provides that mass nor
proves pointwise row independence, so this is not an anchor determinant tail
or an unconditional main-theorem result.  The four checked files have no
`sorry` statements; the declaration-bearing compact-margin, compact-tail,
compact-energy-band, and adaptive-event files use only Lean's standard axioms.
No project-wide build was run.

`AdaptiveMinorWitness` now supplies the complementary qualitative base case:
if a positive literal selected minor occurs at a point in the support of any
non-amplitude law, continuity gives a positive-probability adaptive-minor
event.  Its interior specialization applies the exact initialization support
theorem, so an explicit interior raw witness would already yield a genuine
base-success probability.  This isolates the minimal witness needed by a
block-amplification argument, while honestly leaving its uniform neighbourhood
mass and the conditional independence of disjoint blocks unproved.  Its
direct Lean 4.34 check, zero-`sorry` audit, and standard-axiom audit passed.

### Planned literal witness (unverified analytic route)

The previous near-identity source-Fourier witness cannot be reused unchanged:
its constant row has outer phase `pi / 2`, so its *cosine* row is zero.  A
specific replacement has now been isolated for the literal reference-cosine
minor.  Use five equal inner frequencies `epsilon` and phases `pi / 4 + epsilon`, take
the off-diagonal chord endpoints `x = 1`, `y = -1`, and choose outer phases
```
pi / 4, 0, pi / 2, 0, pi / 2
```
at frequencies `0, pi, pi, 2*pi, 2*pi`.  With equal inner features, the
literal chord section is exactly
```
cos (pi / 4 + epsilon) * sin epsilon * sin (epsilon * t + pi / 4 + epsilon).
```
After dividing by `epsilon / 2`, it tends to the constant one.  The same
phase shift and the hidden bias `-1 - epsilon⁻¹` make the centered hidden
curve equal to `-1` with derivative `1` at the left source endpoint, so its
degree-one source Taylor candidate is exactly the identity.  At the same
limit the cosine rows are the constant, cosine, negative sine, cosine, and
negative sine modes, while the sine columns are the constant, sine, cosine,
sine, and cosine modes.  Their normalized cross-Gram is block diagonal up to
permutation, with nonzero determinant `1 / 32`.

This is a witness *design*, not a formal or manuscript theorem.  To use it,
the next analytic module must transfer the displayed scaled chord-section
integral matrix to the exact compactified coefficient matrix, and retain a
positive determinant for one small interior `epsilon`.  It would then supply
precisely the missing interior positive-minor premise to `AdaptiveMinorWitness`;
quantitative neighbourhood mass and block amplification would still remain.

### Current unverified mixed-witness implementation

`InitializationReferenceCosineMixedWitness` now states the raw width-five,
rank-one sample, its equal-inner-feature kernel identity, the exact off-
diagonal compactified chord formula at `1, -1`, and the matching mixed
sine/cosine phase modes.  It also states the intended degree-one source-Taylor
identity for the centered hidden curve, eliminating the previous phase-centering
subproblem from this route.  No Lean verification has been run for this module
in the present work period, at the explicit request to defer checks.  Every
new statement below is therefore a proposed source proof, not checked evidence.

The remaining matrix limit has a direct small-scale estimate: on the source
interval the common inner feature differs from `sqrt 2 / 2` by at most
`2 * epsilon`, while the displayed chord scalar is positive for
`0 < epsilon < pi / 4`.  Thus the next module should use the existing finite
five-matrix determinant stability lemma and trigonometric orthogonality; it
does not need a new infinite-dimensional or moving-Taylor estimate.

The current mixed-witness source states the exact factorization of every
literal `M = 1` reference-cosine coefficient: the common chord scalar times
the bounded cosine--sine--inner-feature integral, with the latter's deviation
from its constant-inner-feature limit bounded by `2 * epsilon`.

### Unverified mixed-witness finite-reference reduction

The mixed-witness source now packages that last finite reference calculation
without expanding any `5 x 5` determinant.  It identifies the limiting
cosine--sine cross-Gram as diagonal scale times a finite permutation times
diagonal scale, proves (in source) that all diagonal factors and the
permutation determinant are nonzero, and derives a nonzero limiting
coefficient determinant and a strictly positive limiting row-Gram determinant.
It also defines the positive-`epsilon` coefficient matrix and restates the
existing `2 * epsilon` entrywise estimate directly against the limiting matrix.

The source now adds a reusable finite entrywise-nonsingularity openness lemma,
uses it with the `2 * epsilon` estimate to select an existential
`0 < epsilon < pi / 4` with `epsilon + pi / 4 < 1`, and transfers
nonsingularity through the raw compactified coefficient scalar.  It consequently
states a positive literal five-row Gram determinant and, by the existing
interior-support theorem, a positive-probability width-five adaptive-minor base
event.  It also composes the existing compact-inner-regularity theorem to
state a compact positive-mass width-five base set with one adaptive determinant
floor.  The strengthened phase inequality is exactly what places the witness
inside the initialized non-amplitude support interior.

`InitializationReferenceCosineMixedWidthWitness` now extends that proposed
calculation to every literal width `5 + m` and rank `1 + s`.  It proves in
source that the selected five rows have the same mixed coefficient matrix,
scaled by the literal width normalization, and that all padded columns vanish.
The reusable `fiveByWidth_rowGram_eq_of_castAdd_and_natAdd` identity then
reduces the full padded row Gram to this five-by-five coefficient Gram.  The
file consequently states an existential positive literal minor and a compact
positive-mass adaptive-minor base set for every such width and rank.  This
removes the earlier *algebraic padding* task, but not a probabilistic one:
this witness makes all inner coordinates coincide, so its naive neighborhood
has exponentially small mass as width and rank grow.

Thus the first qualitative literal-minor/base-success gap is now represented
in source at every width and rank.  The remaining substantive gap is a
width-uniform anchor construction: retain a literal positive minor while only
constraining finitely many independent row/block variables, quantify its
conditional population margin, establish disjoint-block amplification, and
then feed that high-probability event into the stopped-dynamics certificate.
All additions remain deliberately unverified until the requested targeted
checking pass.

### Current unverified anchor-column splice

The width-padded witness now also enters the existing anchor-column API
literally.  Its active row set is the image of `Fin.castAdd m`, with a
canonical equivalence from `Fin 5`.  Reassembly identifies each exposed anchor
entry with the corresponding active column of the actual padded minor.  A
generic finite-equivalence Gram identity then yields the exact scaled mixed
coefficient Gram for the exposed anchor block, and its determinant is positive
at the same small-scale witness.

The existing interior-support and continuous-anchor-determinant theorem is
therefore specialized in source to give a positive-probability anchor-column
margin event at every *fixed* width and rank.  This is useful because the
direct-anchor transport removes the complementary-row Hoeffding charge.  It
is still qualitative: the displayed witness fixes all common inner
coordinates, so this positive mass may decay with width or rank.  In
particular, it does not establish the conditional population lower bound,
block amplification, or inverse-logarithmic tail required by the manuscript.

The finite trace source file also now imports the standard Gaussian-law API
that its finite-range theorem names.  This is a source-level repair of the
previous missing-identifier report, not confirmation that the reported target
now checks.  No Lean/Lake verification, axiom audit, commit, or push has run
after these edits, under the active skip-verification instruction.

### Current unverified fixed-width common-energy splice

`InitializationReferenceCosineMixedWidthWitness` now applies the existing
compact adaptive-rank energy-band reduction to its proposed padded witness.
For each fixed width `5 + m` and rank `1 + s`, it retains the compact
positive-mass base set and supplies the literal common-energy band complement
bound with that compact set's complement as the only non-explicit term.  This
is an economical composition of existing event and upper-tail interfaces; it
does not introduce another concentration argument.

The result is deliberately qualitative.  The compact-set complement has no
width-uniform estimate, so the splice neither yields a useful score tail at
the manuscript scale nor advances the stopped-GD event to high probability.
It makes the remaining analytic target exact: a common-environment anchor
margin construction whose success probability remains uniformly bounded away
from zero before disjoint-block amplification.  This new source is also
unverified under the active skip-verification instruction.

### Current unverified direct-anchor score endpoint

`InitializationReferenceCosineAnchorDirectCommonEnergyBand` now composes the
literal anchor-column lower-energy tail with the existing amplitude/residual
upper tail.  Its first theorem has exactly the two-sided common-energy band
needed by the normal-volume atlas.  Its second theorem then reuses that atlas
to give a literal five-coordinate compactified-score small-ball bound.

The only non-explicit environmental term in this endpoint is still the
complement of `frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent`.
Thus this source closes the bookkeeping path from an anchor determinant
margin to the actual score, but it does **not** prove a uniform anchor margin,
a block-amplified inverse-logarithmic failure probability, or the manuscript's
`K_c^(1/2) M_v K_s^(1/2)` margin.  It is source-only and unverified under the
active skip-verification instruction.

### Current unverified compactified endpoint-margin uniformization

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorEndpointMargin`
now supplies the deterministic compact-chart part of the fifth-margin route.
For a fixed non-amplitude environment it proves, in source, continuity of the
literal frozen sine section in the two compactified endpoints as an `L²`
vector, then continuity of the selected cosine--sine minor and its row-Gram
determinant.  Compactness of `[-1,1]²` turns a supplied pointwise positive
determinant into one fifth-singular-value floor for every chord endpoint.

This faithfully isolates the compactness operation in the LaTeX proof.  It
does not prove pointwise positivity for the reference-cosine minor, make that
property likely over the common environment, or establish the required
uniform environment tail.  The new source is unverified under the active
skip-verification instruction.

### Current unverified joint compact-chart margin uniformization

`InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorJointMargin`
now treats the non-amplitude environment and both compactified chord endpoints
as one parameter.  It reuses the interval-average form of the compactified
kernel and `parametricL2Icc` to state joint `L²` continuity of the frozen sine
section, then derives joint continuity of the literal selected minor and its
row-Gram determinant.  Compactness of
`K × [-1,1] × [-1,1]` consequently turns a pointwise positive selected
determinant on a compact unit-frequency environment set into one common
fifth-singular-value margin over that whole chart.

This removes the artificial fixed-environment/fixed-endpoint split from the
deterministic compactness layer and matches the manuscript's finite-chart
operation.  Its premise is intentionally still pointwise determinant
positivity: the outstanding analytic work is to establish that premise on a
high-probability compact environment event, with a margin compatible with the
inverse-logarithmic schedule.  This source has not been Lean-verified under
the active skip-verification instruction.

The same joint module now also takes the finite supremum over *injective*
five-row selections.  Hence the selected minor is allowed to vary from chart
point to chart point: pointwise existence of some positive selected minor on
`K × [-1,1]²` yields a single determinant floor, and the established trace
bound turns it into a common fifth singular-value floor.  This is the precise
adaptive-chart form needed by a later measurable finite-union argument; it
does not weaken the remaining high-probability pointwise-positivity problem.

### Analytic-tail route correction: source Gaussian-chord strictness is not the frozen-Taylor margin

The repository already formalizes a substantial Stone--Weierstrass and tensor-
moment strictness argument for
`diagonalGaussianChordReferenceFiveTestMatrixLimit`, culminating in
`posDef_diagonalGaussianChordReferenceFiveTestMatrixLimit`.  That matrix is
the unconditional five-test covariance of the source Gaussian-chord kernel.
It is useful for the separate source-trigonometric tail, but it is not the
literal
`frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram`: the latter
has random frozen Taylor cosine rows and a random compactified chord section.
There is currently no equality, perturbation estimate, or conditional-law
transport identifying the two matrices.

Accordingly, the source strictness theorem must not be used as a shortcut for
the manuscript's `K_c^(1/2) M_v K_s^(1/2)` fifth-margin step.  The correct
next theorem is a high-probability compact environment certificate: it must
give pointwise positivity of an adaptive literal frozen-Taylor minor on a
compact set `K`, together with an inverse-logarithmic bound for the complement
of `K`.  The joint compact-chart module then supplies the uniform endpoint
margin mechanically.

The installed Lean 4.34rc2 Mathlib has no directly applicable result turning
one nonzero multivariate real-analytic trigonometric determinant into this
quantitative small-value tail for the mixed bounded/Gaussian initialization
law.  The existing witness therefore remains only a positive-mass base case;
neither it nor the source Gaussian-chord strictness proves a width-uniform
success probability.  This is an audit result, not a completed analytic
tail, and it is recorded to prevent an invalid conditional-to-unconditional
splice.  No Lean/Lake verification has been run under the active
implementation-first instruction.

### Current unverified conditional product-amplification composition

The common-environment probability algebra now has its complete reusable
source-level composition.  The a.e. variant
`HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_ae_on` integrates
a fiberwise estimate that is valid only almost everywhere in the exposed
environment.  This is essential because Mathlib's kernel `iIndepFun` product
identity is itself an a.e. identity; replacing it by a pointwise statement
would be invalid.

`FiniteIndependentAmplification` combines that transport with the kernel
product identity in
`HasCondDistrib.measure_iInter_preimage_comp_le_measure_map_compl_add_pow_of_kernel_iIndepFun`.
On a measurable environment set `A`, if each of finitely many conditionally
independent block failures has fiber probability at most `q`, the raw failure
probability is at most `P.map U Aᶜ + q^m`.  The implementation also lifts an
ordinary independent family to a constant conditional kernel.  The literal
outer-feature specialization
`initialization_outerFeatureMatrix_kernel_iIndepFun_rowPair` therefore gives
conditional independence of the individual outer phase/weight rows under the
existing full product-row conditional law.

`InitializationOuterFeatureAnchorBlockFamilyIndependence` now closes the
first of those two model-specific structural steps.  Its generic
`iIndepFun_piCurry_of_iIndepFun` groups a finite dependent family of mutually
independent coordinates through Mathlib's `piCurry` product-measure identity.
The specialization
`initialization_outerFeatureMatrix_kernel_iIndepFun_anchorBlockFamily_of_pairwiseDisjoint`
then proves joint conditional independence for an arbitrary finite family of
pairwise disjoint literal anchor-row blocks.  This replaces the former
two-block-only independence boundary and is the exact independence input for
an eventual `q^m` anchor amplification theorem.

`FiniteIndependentPairEventAmplification` closes the associated generic
integration step.  Its
`HasCondDistrib.measure_iInter_preimage_pair_le_measure_map_compl_add_pow_of_ae_factor`
accepts measurable environment-dependent fibers, an a.e. finite product
identity, and uniform one-block charge `q`; it returns the literal raw-event
bound `P.map U Aᶜ + q^m`.  The anchor-block module supplies that product
identity pointwise for the named constant conditional kernel.  Thus the
measure-theoretic finite-amplification path is now present for any proposed
family of pairwise disjoint anchor margins.

`InitializationReferenceCosineAnchorBlockFamilyAdaptiveTail` now instantiates
the entire finite-family mechanism for the literal adaptive five-row minor.
Each disjoint block can have its own injected selected minor and determinant
floor.  If a block's literal anchor-column margin fails with conditional
charge at most `q` on the shared environment event, failure of the adaptive
minor is bounded by `P(Aᶜ) + q^m`.  The proof is the exact finite extension of
the earlier two-block splice: any single successful block exhibits a selected
adaptive minor, hence adaptive failure forces failure in every block.

`InitializationReferenceCosineCompactAnchorBlockFamilyTail` further composes
this with compact anchor-fiber uniformization.  On one compact,
frequency-supported common-environment set, it obtains a positive determinant
floor and fiber mass for every block and produces the qualitative tail
`P(Kᶜ) + q^m`, with `q` dominating all block failure charges.  This replaces
the previous compact two-block endpoint as the full finite-family reduction;
it still makes no width-uniform assertion about `q` or `P(Kᶜ)`.

More importantly, the analytic route still has to produce a high-probability
compact environment event and a width-uniform one-block failure charge.  The
new material is source-only: only static whitespace, line-width, and
placeholder scans were run, not Lean, Lake, LSP, an axiom audit, a commit, or
a push.

### Current unverified environment-dependent event transport

The conditional-law API now also has the genuinely needed measurable-pair
form.  `HasCondDistrib.measure_preimage_pair_eq_lintegral` writes the raw
probability of an event `E(e, y)` as the integral of its literal conditional
fiber `κ e {y | (e, y) ∈ E}`.  The derived
`measure_preimage_pair_le_measure_map_compl_add_of_ae_on` charges only the
complement of a measurable good-environment set and accepts an a.e. bound on
those varying fibers.

This removes a real measure-theoretic obstruction: a frozen-Taylor covariance
or determinant event depends on the common environment, and cannot soundly be
passed through the earlier fixed-target-event lemma.  It does not supply the
missing conditional finite-rank covariance concentration, the literal
fifth-margin lower tail, or a blockwise uniform success probability.  The two
transport modules add 111 source lines against the committed baseline, and the
127-line anchor-witness module now instantiates the result for the literal
anchor event.  All have only scoped static hygiene; Lean/Lake/LSP checking,
axiom audit, commit, and push remain intentionally deferred.

The existing point-kernel public transport theorem now delegates to this
central a.e. lemma when its fiber estimate is pointwise.  Its statement and
all callers are unchanged, while removing 47 duplicated proof lines.  This
keeps the two conditional routes consistent and leaves the a.e. form available
for the genuinely kernel-level product arguments.

The anchor-specific compatibility theorem has been reduced in the same way.
Thus the existing anchor population-tail modules keep their public import and
theorem name, but no longer maintain a second independent proof of the same
conditional integration argument.

### Current unverified compact anchor-fiber uniformization

`InitializationReferenceCosineAnchorCompactUniformFiberMass` now isolates a
small but necessary compactness bridge. Given a compact common-environment set
`K` and, for every `e ∈ K`, an interior anchor block with a strictly positive
literal anchor-column Gram determinant, it obtains one positive determinant
floor and one positive lower bound for the literal anchor-law fiber mass
simultaneously for every `e ∈ K`. The proof uses joint continuity of the
determinant, product neighborhoods, support of the exact anchor-row law, and
a finite subcover of `K`; it introduces no new probabilistic assumption. On a
frequency-supported `K`, its second theorem rewrites that lower fiber mass as
a one-block margin-failure bound `≤ 1 - c`, exactly the shape required by the
conditional block-amplification interface.

The same module additionally identifies the projected constant complete-row
conditional kernel with the literal anchor-row law and transports the
pointwise failure inequality to an a.e. kernel-fiber bound. This removes the
last measure-theoretic mismatch between the compact one-block conclusion and
the existing two-block amplification theorem; it adds no determinant-tail
rate or new common-environment event.

`InitializationReferenceCosineTwoCompactAnchorBlocksTail` now composes those
facts with the existing literal adaptive-minor tail. For two disjoint anchor
blocks with pointwise interior witnesses on the same measurable compact set,
it produces their determinant floors and fiber masses and charges adaptive
minor failure by `P(Kᶜ) + q²`, where `q` is the larger one-block failure
charge. This is the exact pre-amplification conclusion needed by the LaTeX
route, but it remains qualitative because the new source proves neither a
width-uniform lower bound on the fiber masses nor a useful bound on `P(Kᶜ)`.

The result is deliberately qualitative. Its compact-event premise still has
no width-uniform complement estimate, and its common positive fiber mass need
not be bounded away from zero as width or rank grows. Thus it is a legitimate
pre-amplification reduction, not the missing analytic tail: the remaining
work is still to construct such a compact `K` with the manuscript-scale
complement bound and a width-uniform one-block anchor-margin success rate.
Only static whitespace, line-width, and placeholder scans were run for this
new source; Lean, Lake, LSP, axiom audit, commit, and push remain deferred at
the user's instruction.

`InitializationReferenceCosineAnchorBlockFamilyEnergyTail` now consumes the
literal finite-family adaptive-minor bound in the compactified coefficient
energy tail. Thus the future analytic one-block estimate reaches the actual
conditional coefficient energy with exactly `P(Aᶜ) + q^m`, plus the existing
explicit covariance, residual-envelope, and Gaussian small-ball charges.
The same source now carries that bound through the common-energy band and the
literal compactified kick-score small-ball tail. This is source-level
composition only: it does not supply the missing width-uniform compact event
or anchor-margin rate.

`InitializationReferenceCosineCompactAnchorBlockFamilyTail` now also exposes
the essential strictness hidden in its finite compact-fibre proof: for every
nonempty finite block family its common charge can be chosen with `q < 1`, by
taking `q = 1 - min_i c_i` from the positive fibre masses.  This is a genuine
amplification interface, rather than merely a bound by an unspecified
extended-real `q`.

`CompactEventRegularization` and
`InitializationReferenceCosineAnchorCompactification` remove the separate
compact-set construction from the future analytic argument.  Given a
measurable common-environment event `A` whose pointwise literal anchor
witnesses hold, finite-dimensional inner regularity supplies a compact
`K ⊆ A` with charge at most `P(Aᶜ) + epsilon`; the resulting literal adaptive
minor tail is then `P(Aᶜ) + epsilon + q^m` with `q < 1`.  Consequently the
remaining analytic theorem need not manufacture a compact set directly.  It
must still prove a manuscript-scale probability bound for such an event `A`
and, decisively, a width-uniform lower bound away from one for the one-block
failure charge.  These additions have only static source hygiene under the
active skip-verification instruction.

### Route correction: the remaining quantitative proof must follow the manuscript covariance path

The stopped-region audit removes a possible source of duplicated work.  Once
an `InitializedMMNNStoppedRegionCertificate` is available, the existing
`InitializationStoppedDynamicsCalibrationLedger` already proves the selected
logarithmic hitting and geometric conclusions.  Its only extra premise is the
scalar horizon inequality, and `InitializationHorizonBudgetAsymptotics`
already proves that inequality eventually for the selected parameters.  Thus
the unresolved work is not an all-time trajectory theorem or another
logarithmic comparison: it is construction of the certificate's
high-probability initialization event.

The qualitative compact-anchor construction above remains a sound fallback,
but it cannot presently establish that event at the manuscript scale.  Its
positive anchor neighbourhood is allowed to depend on all width-dependent
row coordinates, so compactness yields `q < 1` at each fixed width without a
width-uniform gap.  Enlarging the finite block family therefore cannot repair
the missing rate.

The economical remaining route is instead the one in
`MMNN_GD.tex`, lines 2919--3024: establish a uniform fifth singular-value
margin for the literal finite covariance field on the compact point/chord
chart, then apply the existing Gaussian five-direction and finite-net
small-ball machinery.  The repository already contains the reusable latter
layers (`GaussianFiniteFamilyHilbertSmallBall`, the compactified finite-net
transports, and the conditional normal-coordinate Gaussian interfaces).  The
missing mathematical statement is a high-probability finite-covariance
convergence/margin certificate for the *literal frozen hidden-Taylor field*,
including its uniform chart perturbation.  A tail for the old
`sourceTrigonometricFiveOutputAnalysisRowGram` cannot discharge it: that Gram
is not identified with
`frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram`.

Consequently the next proof module should target the explicit covariance
certificate at the finite chart nodes plus the chart-Lipschitz transfer, not
another selected-row determinant or stopped-dynamics wrapper.  This is a
source-level route audit only; no Lean/Lake/LSP verification was run.

### Fixed-width amplification endpoint

`FiniteIndependentAmplificationDecay` now reuses Mathlib's
`ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one` to turn the established
strict finite-block charge `q < 1` into `q^m < epsilon` for a selected finite
block count.  It is intentionally only a fixed-width endpoint: neither the
chosen count nor the decay rate is uniform when the compact-fibre bound for
`q` can approach one.  Thus it makes the qualitative anchor fallback
operational without weakening or replacing the manuscript's uniform
finite-covariance-margin obligation.  This addition has only static source
hygiene under the active skip-verification instruction.

### Literal frozen sine covariance vocabulary

`InitializationFrozenHiddenTaylorConditionalSineCovariance` now makes the
unweighted frozen sine rows into normalized-source `L²` features and defines
their empirical covariance
\[
  n^{-1}\sum_k s_k\otimes s_k.
\]
It also defines the matching unweighted cosine covariance
`n⁻¹ ∑ c_k ⊗ c_k`, with the existing conditional cosine reference shown
definitionally to be one third of it.  Their exact Gram quadratic forms,
the sine unit row envelope, and positive-semidefinite quadratic forms reuse
the existing finite-rank `L²` energy operator.  This is the missing vocabulary
needed to state both literal sides of the manuscript's finite-covariance route.

The declaration is deliberately only for the current literal frozen-Taylor
features.  Those are the finite Taylor-compressed features used by the
manuscript route, but the declaration does not identify their population
limit `K_⋆`, prove the `K_c^{1/2} M_v K_s^{1/2}` square-root factorization, or
supply a finite-sample convergence or fifth-singular-value margin.  Those are
the remaining analytic obligations.  This addition has only static source
hygiene under the active skip-verification instruction.

`InitializationFrozenHiddenTaylorConditionalSineCosineFactorization` also
identifies the existing all-cosine residual analysis matrix entry with the
literal normalized finite interaction
\[
  \sqrt{1/3}\,n^{-1}\int s_k(x)v(x)c_i(x)\,dx.
\]
Thus the direct five-row matrix already used by the small-ball route is the
finite sine--cosine coefficient form of the manuscript covariance product;
it is not a second proxy.  This exact identity does not establish the
finite-covariance convergence or fifth-margin event, which remain the next
quantitative tasks.  It too is source-level and unverified.

`InitializationFrozenHiddenTaylorFeatureCovarianceTangential` now lifts the
already exact hidden-Taylor phase projection identity from pointwise sine and
cosine features to their literal `L²` rows and unweighted empirical
covariances.  In particular, both conditional covariances factor exactly
through the projected outer matrix for which the repository already exposes a
conditional Gaussian law; the scaled reference-cosine covariance used by the
existing small-ball theorem has the same factorization.  It also factors the
literal all-cosine residual analysis matrix through that projected matrix.
Thus the exact finite matrix whose fifth singular value feeds the small-ball
theorem is now aligned with the manuscript's tangential/normal decomposition,
rather than a second frozen surrogate.  It does not yet transport the
Gaussian law through a finite covariance convergence estimate, nor prove the
uniform fifth-margin or small-ball bound; those remain the analytic tail.
This addition has only static source hygiene under the active skip-verification
instruction.

`InitializationFrozenHiddenTaylorConditionalAllCosineProductLaw` now gives
the literal compactified all-cosine analysis matrix its exact conditional law
given the common non-outer-feature environment.  The conditional kernel is
the product law of the complete independent outer bias/weight rows, mapped by
the reassembled finite matrix.  Hence the intended finite-covariance or
matrix concentration argument has a precise probability base and does not
need to condition on a row-dependent summary.  It still supplies neither a
concentration inequality nor the required uniform fifth-margin; these remain
the analytic tail.  This addition has only static source hygiene under the
active skip-verification instruction.

The same module maps that product kernel to every fixed five-row minor.  Thus
the eventual determinant lower-tail estimate for a chosen witness is now a
statement on the literal product fibre, rather than an informal transfer from
the all-cosine matrix.  It does not resolve the required uniform selection or
population-margin argument.

### Literal fixed-direction covariance concentration

`InitializationFrozenHiddenTaylorFiberCovarianceHoeffding` turns the literal
frozen cosine covariance into an actual independent-row concentration problem,
not merely a product-law interface.  On a fixed common non-outer-feature fibre,
it represents each cosine `L²` row as a measurable function of one complete
outer bias/weight pair, proves that reassembly recovers the literal conditional
covariance quadratic form exactly, and applies the existing two-sided
Hoeffding theorem to its centered product-fibre sum.  A test direction of norm
at most `B` gives summands in
\[
  [0,n^{-1}B^2],
\]
so the displayed tail has the correct width scaling without an added
truncation or proxy feature.

This is intentionally a fixed-direction, fibrewise statement.  The next
analytic steps remain to identify a useful population covariance, upgrade the
finite family of directional estimates to the compact point/chord chart, and
prove its positive fifth singular margin.  The new 418-line module has only
scoped static hygiene under the active skip-verification instruction; no
Lean/Lake/LSP verification is claimed.

`InitializationFrozenHiddenTaylorFiberCovarianceConditionalLaw` then packages
that same centered scalar statistic as a Markov conditional kernel given the
common environment.  Its kernel is definitionally the product-row measure
mapped by the literal statistic, it has an exact initialization conditional
law, and both fixed-direction Hoeffding tails are transported to every fibre.
This provides the probability transport needed by a later finite chart net;
it does not add a population lower bound or a uniform chart argument.  The
module has 267 source lines and only scoped static hygiene.

`InitializationFrozenHiddenTaylorFiberCovarianceFiniteTest` adds the final
purely finite step before the chart geometry: a norm-bounded finite family of
literal covariance test directions has a simultaneous two-sided Hoeffding
bound by the standard finite union inequality.  Its complement supplies the
strict band for every selected quadratic test.  This 132-line source module
is the finite-net component only; choosing a chart net, proving its Lipschitz
transfer, and establishing a positive population fifth margin are still the
substantive analytic tasks.  It too has only scoped static hygiene.

The reusable finite-rank `L²` energy library now also exposes its bilinear
identity: applying a self rank-one sum to `f` and pairing with `g` is the sum
of the products of the two row correlations.  It proves the finite sum
symmetric once and invokes Mathlib's standard symmetric-map real
polarization theorem, so subsequent off-diagonal work reuses rather than
reproves this Hilbert-space algebra.  This source addition is likewise
unverified.

The literal conditional cosine covariance now instantiates that bilinear
identity, and reassembly writes every covariance entry as the average of the
two corresponding row-local correlations.  Thus the future finite matrix
tail can work with actual off-diagonal entries, not only diagonal quadratic
tests.  This is an exact deterministic identity, not an entrywise tail or a
population spectral estimate.

The fibre covariance module now goes one step further for these off-diagonal
entries: the literal covariance entry centered by its polarized fibre mean is
exactly one fourth of the difference of the already-defined centered
quadratic deviations at `f + g` and `f - g`.  Consequently, the existing
fixed-direction quadratic Hoeffding inequalities are sufficient input for an
off-diagonal tail reduction; no second independence, measurability, or
concentration development is necessary.  The upcoming work remains to choose
a finite chart family, quantify the joint event, and prove the population
fifth-margin.  This is source-level only under the active skip-verification
instruction.

`InitializationFrozenHiddenTaylorFiberCovarianceBilinearFiniteTest` makes
that reduction usable for a finite matrix or chart family.  Its 135 source
lines define the literal bilinear two-sided bad event and prove that it is a
subset of the pre-existing quadratic finite-test event for all sum/difference
directions at twice the threshold.  Monotonicity then reuses the exact
quadratic union bound.  Thus the finite entrywise covariance tail requires no
new Hoeffding theorem; only a finite selection of test directions and the
still-missing population fifth-margin remain.  This module has static source
hygiene only and no Lean/Lake/LSP verification under the active instruction.

`InitializationFrozenHiddenTaylorFiberSineCosineCovarianceMatrixGoodEvent`
now decodes the simultaneous finite-test initialization event into the two
literal conclusions actually required by a population comparison: every sine
and cosine covariance entry is within `epsilon` of its exact complete-row
product-fibre mean.  It uses only the existing matrix-space bad event and the
already-proved centred-entry identities, so it adds no second concentration
argument.  The future analytic work is now sharply separated into comparison
of these fibre means with the compact population covariance, a finite chart
net/Lipschitz transfer, and the positive fifth margin.  This new source has
only static hygiene; Lean/Lake/LSP verification remains deferred by request.

For a five-element chart test family, the same module also packages the
standard `5 * epsilon` entrywise-to-quadratic perturbation transfer for both
literal covariance matrices.  Thus a future positive quadratic margin for
either exact fibre-mean matrix immediately yields the corresponding empirical
five-test margin on the one simultaneous initialization event.  The generic
finite-cover theorem used when a compact chart is ready is already in Mathlib
as `Metric.exists_finite_isCover_of_isCompact`; no duplicate net construction
is introduced here.

The simultaneous covariance event is now itself Borel: the two literal
centered covariance matrices are measurable as compositions of the existing
joint fibre maps with the exposed environment and outer-row array.  This
permits its direct intersection with a future measurable compact population
margin event, without reintroducing a conditional-kernel measurability gap.
Its companion union-bound theorem charges that population event's complement
plus the existing two covariance Hoeffding terms, so this splice adds no new
probabilistic estimate.

The generic finite-rank energy library now records the economical exact
operator perturbation identity
`sum rankOne(phi, phi) - sum rankOne(psi, psi) =
sum (rankOne(phi, phi - psi) + rankOne(phi - psi, psi))`, followed by its
operator-norm bound.  It uses Mathlib's `InnerProductSpace.norm_rankOne`, so
the later literal-to-compressed feature comparison will need only rowwise
`L2` control, not a new covariance algebra development.

Both literal frozen covariance definitions now consume that perturbation
lemma directly.  For any two outer row arrays their sine and cosine operator
differences are bounded by the exact normalized sum of rowwise `L2` errors,
weighted by the two row norms.  This is a deterministic handoff only: it does
not provide the manuscript's compressed rows, a probabilistic rowwise error,
or Hilbert--Schmidt concentration.

The source audit also rules out a tempting but invalid shortcut: the
reference-cosine row-combination tests depend on the random outer rows, not
only on the common environment exposed by the current Hoeffding fibre.  They
cannot be inserted into the deterministic finite-test theorem as an
environment-dependent family.  The manuscript-aligned missing step is
instead Hilbert--Schmidt concentration of the row rank-one sine/cosine
operators conditional on the inner variables, followed by its compact
population comparison.  The installed Mathlib snapshot has no reusable
Hilbert-valued Hoeffding/Bernstein theorem for that step.  This preserves the
actual analytic gap rather than disguising it as a measurability issue.

The finite-rank energy library now proves the complementary deterministic
contraction bound: a rank-one energy sum has norm at most the sum of the
squared row norms, and its width-normalization is a contraction when each row
has `L2` norm at most one.  The literal frozen sine and cosine covariances
instantiate this result directly.  Thus both covariance factors used in the
manuscript square-root comparison are now explicitly positive contractions;
their generic normalized form, and both literal instances, are also proved
self-adjoint.  The remaining obstruction is the quantitative
concentration/margin theorem, not a missing normalization or operator-norm
bound.  These source additions have only static hygiene under the active
skip-verification instruction.

The non-adaptive full-period phase library now has the cosine analogue of its
existing sine product formula, both on a scalar phase fibre and after an
arbitrary finite base integration.  It also states their equality directly.
This is the exact phase-averaging input needed to identify the frozen
sine/cosine product-fibre means with a common Gaussian chord kernel; it does
not yet perform the subsequent outer-weight Gaussian integral, source Fubini
step, or compact population-margin proof.  These additions likewise have
only static source hygiene.

`InitializationOuterFeatureRowAffineGaussianCovariance` now performs that
outer-weight integral once at the correct generality: any two deterministic
hidden vectors, paired with one initialized uniform phase and Gaussian outer
row, have the exact exponential squared-chord covariance.  The cosine and
sine versions are proved from the same formula.  A frozen-Taylor population
kernel need only identify its phase with this affine template before reusing
the result.  The remaining work is that phase identification, source-variable
Fubini, concentration of the resulting rank-one operators, and the compact
fifth-margin analysis.  This module has static source hygiene only under the
active skip-verification instruction.

The frozen-Taylor phase has now been identified with that affine template on
each common outer-feature fibre.  Consequently
`InitializationFrozenHiddenTaylorFiberGaussianChordKernel` defines its
literal exponential squared-chord kernel and proves the exact one-row sine
and cosine covariance formulas.  This is genuine population-kernel progress:
the next bridge must carry the pointwise identities through the `L2`
representatives and source Fubini to identify the existing fibre covariance
means.  It still supplies no finite-sample concentration, compact uniform
margin, or probability estimate for that margin.  Static source hygiene only.

`InitializationFrozenHiddenTaylorFiberGaussianChordL2Bridge` now identifies
the row-local frozen sine and cosine `L2` representatives, almost everywhere,
with those affine phases.  Thus the remaining mean-identification obligation
is explicitly limited to an integrable source/product-Fubini calculation
using the already stated pointwise Gaussian chord identities.  No unproved
feature equality is being assumed at that handoff; the quantitative
concentration and fifth-margin obligations remain unchanged.  Static source
hygiene only.

The same bridge now writes the literal row-local frozen sine and cosine
features themselves under the complete outer-row law and proves that each
pointwise product averages to the new frozen Gaussian chord kernel.  This
eliminates the remaining ambiguity between an auxiliary affine phase and the
actual feature formula.  Lifting this pointwise statement through integrable
source Fubini to the existing fibre covariance means is the next exact gap;
the high-probability covariance convergence and compact fifth margin remain
strictly later steps.  Static source hygiene only.

`InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean` now closes the
entire Fubini/mean-identification gap for the actual five-dimensional
small-ball test family.  It factors the bounded row/source Fubini calculation
once, identifies literal sine and cosine `L²` test correlations with their
explicit source coefficients, averages the normalized independent product-row
Gram terms, and proves that the pre-existing polarized fibre *bilinear means*
are exactly the same frozen Gaussian-chord double-source matrix.  Thus the
existing finite-test Hoeffding event now has an explicit literal population
center on these five tests.  It still gives neither a width-uniform operator
concentration estimate nor a positive compact fifth margin.  Static source
hygiene only under the active skip-verification instruction.

The simultaneous sine--cosine covariance good-event module now consumes those
identities: for the five trigonometric small-ball tests, every literal
empirical covariance entry is within the existing Hoeffding tolerance of the
explicit frozen Gaussian-chord integral.  This completes the fixed five-test
finite-sample-to-literal-population bridge.  Uniformity over the manuscript's
point/chord charts and positivity of the resulting compact fifth margin are
still separate analytic tasks.  Static source hygiene only.

`InitializationFrozenHiddenTaylorFiberGaussianChordReferenceBridge` isolates
the next analytic tail in a sharp deterministic statement: if the frozen
Taylor Gaussian-chord kernel is uniformly close on the source square to the
established reference kernel, then each of its sine and cosine fibre-mean
entries is within `4 * epsilon` of the normalized reference matrix.  The
common bounded double-integral transfer is proved once.  Establishing that
uniform kernel comparison with the manuscript's high probability remains open;
this bridge does not re-label it as proved.  Static source hygiene only.

`InitializationFrozenHiddenTaylorFiberGaussianChordActualComparison` now
discharges the first half of that explicit comparison on the existing
factorial-Cauchy full-entry event.  It identifies the canonical fibre Taylor
polynomial with the literal source Taylor candidate, transfers the uniform
coordinate remainder to hidden chords and squared chord energies, and uses a
local exponential estimate to bound the frozen Gaussian chord kernel against
the literal initialized kernel uniformly over the source square.  The output
is deliberately compositional: any uniform literal-to-reference comparison
can now be added by a triangle inequality and then passed to the five-test
reference bridge.  The still-open analytic task is therefore precisely the
high-probability, compact uniform literal-kernel-to-reference estimate (and
the subsequent chart fifth-margin argument), not an unlinked Taylor
surrogate.  This new source has only static hygiene under the active
skip-verification instruction; no Lean, Lake, LSP, axiom audit, commit, or
push is claimed.

`InitializationFrozenHiddenTaylorFiberGaussianChordReferenceTail` then joins
that deterministic factorial comparison to the already implemented
compactified literal Gaussian-chord reference tail.  Outside the existing
literal tail and on the factorial event, both frozen sine and frozen cosine
five-test fibre means are now quantitatively close to the normalized reference
matrix, with the explicit sum of the Taylor, grid-deviation, and mesh terms.
This removes the former conditional `happrox` premise from the applicable
good-event route.  What remains is to choose all asymptotic parameters so that
the joint-event complement is small and the displayed combined error is below
the compact fifth-margin stability radius, then join this population event to
the already available finite Hoeffding covariance event.  Static hygiene only
under the active skip-verification instruction.

The same module now defines that joint event explicitly and proves its real
failure charge is bounded by the sum of the pre-existing calibrated factorial
failure ledger and the pre-existing compactified literal reference-tail
charge.  Thus the remaining parameter-selection obligation has one concrete
probability expression to make small; no undocumented intersection or
independence assertion is needed.  Static hygiene only.

The frozen reference-tail module now also combines that joint event with the
existing simultaneous finite sine--cosine Hoeffding event entry by entry.  For
each of the five trigonometric directions, both literal frozen covariances are
within the exact sum of the Hoeffding error and the Taylor/grid/mesh reference
error of the normalized population reference.  After the exact width scaling,
the result is stated directly as `finiteFiveMatrixEntrywiseClose` around the
already established unnormalized five-by-five reference.  Consequently the
standard finite determinant-stability theorem can be used without a new
matrix-continuity proof once the displayed error has been calibrated below its
coordinate radii.  This is an explicit finite-matrix handoff, not a claimed
parameter choice, determinant lower bound, or compact chart/dynamics result.
As requested, this new source has only static hygiene; Lean/Lake/LSP
verification remains deferred.

The same frozen-kernel route now has an actual deterministic parameter
selector.  For any positive finite five-by-five reference radii it reuses the
existing compactified mesh selector, proves the new frozen Taylor kernel error
tends to zero with degree, and selects `N`, `M`, the covariance tolerance,
deviation, and energy cutoff so their total scaled error lies strictly within
all 25 radii (while retaining the local exponential smallness condition).
This is intentionally fixed-parameter existence, not the manuscript's
logarithmic-rate selection or a claim that the failure charge is small.

Finally, the factorial/reference good-event failure estimate is now exported
in ENNReal as well as real measure.  The conversion of the existing finite
compactified-tail estimate is performed once, after which the factorial and
tail charges combine by the ordinary union bound.  It matches the codomain of
the pre-existing sine--cosine Hoeffding intersection theorem, so a later
certificate can join both good events without an unproved probability-type
conversion.  The still-missing work is the actual reference determinant/margin
used by the manuscript's operator chart, the target/parametrix and stopped
trajectory conditions, and their final asymptotic failure budget.

### Per-block anchor amplification

`FiniteIndependentPairEventAmplification.lean` now has a varying-charge
conditional amplification theorem.  Given a genuine conditional product
factorization, block `i` may have failure charge `q_i`, and the resulting
charge is exactly `∏ i, q_i`; no worst-block replacement is made.
`InitializationReferenceCosineAnchorBlockFamilyAdaptiveTail.lean` consumes
that theorem for pairwise-disjoint literal anchor blocks.  Its selected rows,
determinant floors, and compact fibre failure charges may therefore vary by
block.

This sharpens the only valid route from local outer-row witnesses to an
adaptive five-row-minor tail.  It does not establish the missing high-
probability common-environment nondegeneracy set: shared non-amplitude data
are still charged once through the explicit environment-complement term.  The
two edited Lean files received static hygiene only under the active
skip-verification instruction; no Lean, Lake, LSP, axiom audit, commit, or
push is claimed.

`AdaptiveCompactEventTail.lean` removes an otherwise separate compactness
obligation from that gap.  From any *measurable* common-environment event on
which some literal selected minor is pointwise positive, inner regularity
selects a nonempty compact subset and supplies a uniform adaptive determinant
floor.  Its complement costs at most the original event complement plus an
arbitrary positive ENNReal slack.  Thus the outstanding statement is now
cleanly a quantitative measurable nondegeneracy estimate; compactification
and uniform-margin transport are no longer additional analytic work.  Static
hygiene only under the active skip-verification instruction.

### Direct high-shell route correction

The direct-Taylor source five-Gram and two-target reference determinant tails
are quantitative at logarithmic hidden rank, and the lower residual shell is
already the composition of that source tail, a fifth-power Gaussian small
ball, and the standard amplitude shell.  They are not the current direct-route
blocker.

The current high-shell parameter interface is asymptotically incompatible
with the needed failure ledger.  It sets `projectionHighRadius` and
`amplitudeRadius` at `sqrt(n) * amplitudeCap`.  Its initial-transport premise
then forces a growing residual floor, whereas its fifth-power small-ball
charge requires that floor to shrink; making the coordinatewise amplitude
union tail small simultaneously forces `amplitudeCap` to grow.  The existing
dimension-free source-output cap only improves a residual upper bound after
this event is formed and cannot change either offending radius.

The next economic theorem is therefore a replacement first-kick/projection
transport on a dimension-free source-output or finite-rank conditional event.
It must bound hidden movement without the coordinatewise `sqrt(n) *
amplitudeCap` loss.  Do not spend work on further exponent choices for the
current direct high-shell interface.

### Frozen five-test determinant and ridge-stopped handoff

`InitializationFrozenHiddenTaylorFiberGaussianChordReferenceDeterminant.lean`
now combines the existing literal reference-tail event with the reusable
finite five-by-five determinant-stability theorem.  On one common entrywise
budget, both scaled frozen sine and cosine covariance test matrices retain at
least half the positive Gaussian-chord reference determinant.  This is only a
fixed-test finite-dimensional handoff: it does not identify the all-cosine
analysis operator with the manuscript's covariance product, provide its
uniform fifth-singular-value margin on the compact chart, or establish a
stopped-trajectory PL field.  Static whitespace, line-width, and placeholder
scans were run; Lean/Lake/LSP verification remains deferred under the active
implementation-first instruction.

The formalized rational-ridge entry theorem already bypasses the obsolete
high-shell projected-residual premise at time zero.  The remaining entry event
is a measurable `HasRidgeReconstructionBudget` certificate on the strict
reference shell with failure budget below `mu * shell`.  The indispensable
later gap is separate: a ridge/filter residual estimate, tangent-kernel
perturbation, and regularity control must produce the stopped certificate's
ballwise `pl_succ` field.  No selected-score or direct-Taylor scalar lemma
currently supplies that transport.  Therefore new work should target the
manuscript covariance fifth-margin and this filter-to-stopped-PL bridge, not
another high-shell or selected-row wrapper.

### Cross-factor correction and canonical ridge budget

The separate frozen sine and cosine five-test covariance determinants do not
imply a fifth singular-value margin for their mixed analysis map: two positive
test-space factors can have an arbitrarily degenerate cross interaction.  The
new finite covariance determinant handoff is therefore retained only as a
correct fixed-test stability fact, not as a claimed route to the manuscript
margin.  The economical small-ball route remains the literal selected
cosine--sine five-row cross-minor, whose determinant/trace-to-singular-value
reduction is already implemented.  Its still-missing analytic input is a
high-probability determinant lower-tail for that literal cross-minor.

`InitializationPostKickStrictReferenceCanonicalRidgeBudget.lean` also makes
the entry-side analytic target explicit.  It chooses the half-ridge resolvent
coefficient of the literal post-kick residual, defines its exact reference
covariance remainder, and packages the displayed cost as a fixed budget
event.  Event membership implies the existing existential
`HasRidgeReconstructionBudget`, so a later probability proof no longer needs
an unmeasurable selection from an existential statement.  No large-probability
or stopped-dynamics claim is made; static hygiene only.

The canonical remainder is now proved equal to the standard half-ridge
rational low-filter of the literal residual.  Consequently a sufficient
budget tail needs only one canonical resolvent-coefficient bound, a residual
upper bound, and a residual floor: the remainder bound is deterministically
`(mu / 2) * coefficientBound`.  This eliminates an otherwise duplicated
remainder-tail construction, but establishes none of those three probability
estimates.

More economically, the existing finite-rank low-filter energy inequality now
converts a half-ridge quadratic estimate
`mu * <R_(mu/2) residual, residual> <= zeta^2 / 2` into the scaled
coefficient bound `mu * ||R_(mu/2) residual|| <= zeta`.  Thus the intended
total post-kick quadratic bound is the correct analytic input; no separate
norm-concentration theorem should be developed.  The manuscript obtains that
bound only after combining its target-ridge estimate for the fixed target
term, the independent initialized-field energy, and the two small update
terms.  With a residual upper bound and floor, the new scalar lemma consumes
exactly
`2 * zeta * residualUpper + 2 * zeta^2 <= delta^2 * residualFloor^2` and
proves `HasRidgeReconstructionBudget` outright.

`InitializationPostKickActualResidualStrictSourceSplit.lean` now records the
literal reassembly needed before that total quadratic estimate can be sought.
It splits the initialized output field at the updated features exactly into
the actual strict-high and strict-complement amplitude fields, and inserts
them into the existing target/bias plus two-update-correction residual
identity.  Crucially, the complementary field here uses the **actual**
post-kick feature map.  The Gaussian-tail candidate uses a frozen-high map,
so their comparison is still an explicit analytic obligation; covariance
comparison alone does not identify the two fields.  This is exact algebraic
bookkeeping, not a tail or a reconstruction-budget proof.  The same source
records the standard operator-norm bridge from a future feature-map comparison
to the complementary-field error, without adding a second ad hoc estimate.
For the literal frozen-high candidate it now also expands that error itself as
the vector-specific discrepancy
`(X_actual - X_reference) strictComplement`.  This is the exact `d_X` term
from the manuscript and is weaker than an operator-norm premise; a future
conditional tail may therefore estimate precisely the field used by the
ledger rather than first proving a stronger map bound.
`InitializationPostKickStrictReferenceFeatureMapHilbertSchmidtComparison.lean`
now proves the natural direct map estimate from the already formalized score
comparison: its coordinate Hilbert--Schmidt norm is at most the outer-row
envelope times
`sqrt r * |expansion| * 2 * complementRadius *
(residualOffsetRadius + 2 * highRadius + complementRadius)`.  Squaring and
summing the normalized feature coordinates cancels the width factor exactly.
This supplies the missing deterministic feature-map comparison; it does not
yet yield a conditional tail for its application to the same complementary
Gaussian vector, since that dependence remains nonlinear after the kick.
For any positive self-adjoint resolvent it also gives the exact six-term
quadratic ledger: coefficient `8` for target/bias, strict-high, frozen
complement, and comparison error, and coefficient `4` for each update
correction.  Thus a future tail needs component-energy bounds, not a new
bespoke total-residual expansion.

`InitializationPostKickStrictReferenceComplementEnergyTail.lean` connects
one ledger component to an existing result rather than reproving it: whenever
the condition's reference map is the literal frozen-high candidate, its
frozen-complement ridge-energy event is definitionally the existing global
conditional-Gaussian candidate event.  The existing Chernoff estimate thereby
controls that component at any positive ridge, including the canonical
half-ridge.  It does not control the actual/reference field discrepancy, and
so is not by itself a tail for the literal residual.

The target/bias ledger term is likewise reduced without a new analytic
argument.  The reusable half-ridge difference inequality bounds it by twice
the target ridge energy plus four times the squared initial-bias field norm.
Thus the remaining target input is the manuscript target-ridge estimate; the
bias contribution is a separate one-dimensional Gaussian tail, not a second
functional-calculus problem.

Combining these reductions, the canonical total quadratic now has one explicit
deterministic ledger: `16` times the target ridge energy, `8` times the frozen
complement energy, `32` times the initial-bias-field norm square, `16` times
the strict-high and actual/reference-error norm squares, and `8` times each
update-correction norm square.  A scalar upper bound for this ledger is the
remaining entry-side analytic tail needed by the canonical budget theorem.
The named ledger event now feeds that budget theorem directly once the already
separate residual upper bound, residual floor, and scalar budget inequality
are supplied.

The same module supplies the exact refined-shell entry adapter: a probability
bound for `strictShell ∩ canonicalRidgeBudgetEvent`, together with the
existing later stopped-tail condition on that intersection, builds the
initialized first-hitting certificate.  Thus the future parametrix tail does
not need to prove its budget on every point of the broader strict shell.

### Shared stopped-ball tail handoff

`InitializationStoppedBallScheduledTail.lean` factors the deterministic
post-entry part shared by the two existing high-shell routes.  On full entry,
candidate-segment containment gives the standard line-Taylor descent, and a
literal `ProductTangentKernelEnergyLowerOnTrainableBall` on that same ball
gives every strictly-positive-time `pl_succ` inequality.  The new theorem
therefore constructs `ScheduledTrajectoryTailConditions` without repeating
this descent/iterate conversion.  Both old high-shell scheduled-tail modules
now invoke it.

This is deliberately not a stopped-dynamics proof: it makes the precise
remaining dynamic interface smaller and visible—candidate containment plus a
uniform product-tangent-energy lower field.  The strict-reference ridge
entry route still lacks a proof of that field, and the direct high-shell path
remains scale-inadequate for the manuscript parameters.  These source edits
have received static hygiene checks only; Lean compilation was intentionally
deferred at the user's request.

### Implemented next: full-entry ordinary ridge-ledger bounds

`InitializationPostKickStrictReferenceLedgerFullEntryBounds.lean` removes
three elementary terms from the remaining half-ridge ledger analysis.  On the
already available full-entry event, it bounds the initial output-bias field by
`B`, the output-bias correction by
`|eta| (B + n A + coefficientSum)`, and the output-amplitude correction by
`|eta| n (B + n A + coefficientSum)`.  A final theorem collects their exact
`32, 8, 8` squared ledger weights into one scalar bound.

Thus no further probabilistic or operator argument is needed for those three
terms: full entry already supplies their common event and charged Gaussian
tail.  The irreducible entry-side contributions are now the target resolvent
energy, frozen-complement energy, strict-high field, and adaptive
actual/reference error.  This new source and facade import have only received
static hygiene under the active implementation-first instruction; no Lean,
Lake, LSP, axiom audit, commit, or push is claimed.

The same source also supplies the final deterministic adapter: upper bounds
for exactly those four remaining terms, together with full entry, bound the
literal named canonical half-ridge ledger.  Hence a future common event can
invoke the pre-existing canonical reconstruction-budget theorem directly;
there is no residual algebra or scalar-assembly gap after its four analytic
inputs are proved.

For the probability phase it names this intersection as
`initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent` and proves
that membership enters the literal ledger event whenever the displayed scalar
sum is at most `zeta^2 / 2`.  This packages a future union-bound argument but
does not assert measurability or a probability estimate for the four hard
components.

The frozen-complement component is now no longer an independent placeholder:
avoiding its existing half-ridge Chernoff failure event gives exactly the
component-event bound with frozen energy `mu * threshold`.  Under the literal
candidate-reference equality, its already formalized global tail therefore
feeds the new ledger intersection directly.  The target, strict-high, and
adaptive-error component tails remain the unresolved entry work.

### Strict-complement error reduction

`InitializationPostKickStrictReferenceComplementErrorBound.lean` now connects
the literal vector-specific adaptive error `d_X` directly to the existing
width-correct Hilbert--Schmidt score comparison.  When the reference map is
the frozen strict-high candidate, the error field is at most the Euclidean
norm of the literal strict-complement amplitude times
`L * sqrt(r) * |expansion| * 2 * E * (D + 2 * H + E)`.  The source norm,
high/complement source-field bounds, and row envelope are all explicit inputs;
no unneeded operator-norm or width factor is introduced.

Its scalar-budget corollary has exactly the error-bound shape consumed by the
canonical half-ridge component event.  Thus the adaptive entry task is now
only to obtain one common probabilistic bound for that displayed product
(together with the still-separate strict-high and target energy tails), rather
than to reassemble the actual/reference field or prove another map inequality.
This is source-only progress with static hygiene under the active
skip-verification instruction.

### Complementary adaptive-error three-way ledger

`InitializationAdaptiveComplementErrorThreeWaySplit.lean` now applies the
adaptive split to the **literal strict-complement error** used by the
half-ridge ledger.  Given an exact decomposition of that complement as a
small vector plus a negligible vector, it yields three terms: the
high-plus-small/reference map on the small vector, the same map on the
negligible vector, and the actual/high-plus-small map on the complement.
This is sharper than applying the earlier split to the full amplitude, because
it does not multiply the first term by the high-sector norm.

The two deterministic terms now consume the existing coordinate
Hilbert--Schmidt estimate with exactly their own source norms: `||small||`
for the high-plus-small/reference term and `||strictComplement||` for the
actual/high-plus-small term.  The middle negligible term remains the intended
conditionally Gaussian field.  Thus no new operator-norm estimate is needed
when the missing cutoff-compatible decomposition becomes available.

The source now provides the exact continuous-cutoff factory that discharges
that algebraic hypothesis.  At a lower cutoff `a`, it takes
`small = P_a xi - P_tau xi` and `negligible = (I - P_a) xi`; these sum
definitionally to the literal strict complement, and `P_tau xi + small =
P_a xi`.  This retains equality-threshold directions on the complementary
side without a spectral-gap event or an unsupported equality with the former
hard high/small/null convention.

At `a = sigma^2`, the lower-cutoff complement is definitionally the existing
strict complement at threshold `sigma`; its established conditional Gaussian
kernel is therefore reused directly after exposing the environment and the
lower-cutoff amplitude.  No second conditional-law construction is needed.

This is not yet the analytic tail.  Before applying that kernel to the
middle field, a continuous-functional-calculus nesting theorem must show that
the strict-high component is determined by the lower-cutoff amplitude when
`sigma <= tau`; otherwise conditioning on the latter need not expose the
former.  The remaining work is then a quantitative source bound for the
cutoff band, a tail for the resulting lower-complement field under the
existing kernel, and the later common event/ridge ledger closure.  The new
exact adapter has static source hygiene only; Lean/Lake verification remains
intentionally deferred under the active implementation-first instruction.

### Verified continuous-cutoff nesting

`InitializationActualCompressionCutoffNesting.lean` now proves the missing
deterministic compatibility of the continuous cutoffs.  It expresses each
positive cutoff as the hinge of the *same* coordinate Gram in Mathlib's
continuous functional calculus.  A bounded continuous ramp factors through a
lower hinge and is identically one on the higher hinge, giving range nesting
for every `a <= tau^2` without an eigenbasis choice or a spectral-gap event.

Consequently the strict-high orthogonal projector composed with the lower
cutoff projector is itself.  In the manuscript parameter form,
`0 <= sigma <= tau` makes the strict-high amplitude a deterministic function
of the amplitude exposed at cutoff `sigma^2`.  This discharges the
conditioning compatibility required by the three-way ledger.

The same nesting identifies the cutoff band as the strict-high complement of
the lower-cutoff amplitude, and therefore bounds its norm by the lower-cutoff
amplitude norm.  The newly added module passed a direct Lean 4.34rc2 check;
no project-wide build was run.  This is still not the analytic tail: a
quantitative event for the lower-cutoff amplitude/band, a conditional tail for
the middle feature field, and the common ridge/stopped-dynamics closure remain
open.

### Verified cutoff-band source reduction

`InitializationActualCompressionCutoffBandSourceBound.lean` supplies the
economical deterministic source half of the three-way split.  The band is the
strict-high complement of the lower-cutoff amplitude, so the existing finite
compression bound contributes `tau * ||Q_a xi||`; the already available
Hilbert--Schmidt approximation contributes `rho * ||Q_a xi||`.  Thus the
actual source field on the band is bounded by `(rho + tau) * ||Q_a xi||`.

This module and its two immediate cutoff/finite-rank dependencies have direct
Lean 4.34rc2 checks.  It does not manufacture the missing adaptive analytic
tail: that still requires a measurable fibrewise HS event for the middle field
and a charged integration argument.

### Verified aggregate status (2026-09-21)

The implementation-first entries above have since been checked in scoped
groups.  The repaired adaptive-complement, source-output, normal-coordinate,
standardized-amplitude, compactified-chord, frozen-hidden, reference-cosine,
and full-entry budget modules all pass direct Lean 4.34.0-rc2 checks.  The
aggregate import now passes `lake build MMNNTrain` (4685 jobs) and a direct
`lake env lean MMNNTrain.lean` check.  These checks establish compilation and
interface alignment only; the quantitative adaptive tail, global common-event
probability, and unconditional stopped-trajectory certificate remain the
completion boundary described above.

### Verified joint covariance/reference determinant handoff (2026-09-22)

`InitializationFrozenHiddenTaylorFiberGaussianChordReferenceJointDeterminantTail.lean`
now intersects the simultaneous literal sine/cosine finite-test covariance
event with the factorial/Taylor Gaussian-chord reference event.  The exported
existential theorem returns one positive entrywise neighbourhood, lower-bounds
both scaled five-test determinants by half of the positive population
reference determinant on that joint event, and carries the exact sum of the
existing Hoeffding and reference-tail failure charges.  It uses only the
standard union bound; no independence is assumed.

The new module and the edited aggregate root pass Lean 4.34.0-rc2 scoped
verification (`lake env lean` on the module and `lake build MMNNTrain.lean:olean`).
This closes the finite-dimensional determinant handoff only.  The positive
population determinant/margin, width-uniform quantitative charge, adaptive
ridge tail, and stopped-trajectory certificate remain explicit completion
obligations.

### Near-identity wrapper (2026-09-21)

The near-identity specialization now feeds the checked population-reference
determinant positivity theorem into the joint splice for widths `5 + m` and
ranks `1 + s`.  It requires `0 < N` explicitly and leaves the entrywise
Taylor/chord budget visible.  Direct Lean and OLean-only verification pass;
this is an interface-level specialization, not the missing analytic tail.

### Verified anchor amplification interfaces (2026-09-21)

The direct adaptive-tail, anchor-block-family, compact-anchor-block, and
adaptive compact-tail modules pass targeted Lean 4.34rc2 checks and are now
reachable from the aggregate import.  They provide the complete finite
probability bookkeeping once a uniform one-block anchor-margin charge is
available; they do not prove that charge or the stopped-dynamics closure.

### Verified direct-anchor and score-margin layers (2026-09-21)

The direct-anchor determinant/energy/tail facades and the quantitative-margin
and compactified-small-ball modules pass targeted Lean 4.34rc2 checks and are
now aggregate imports.  This completes the checked deterministic score-to-
anchor composition, while the width-uniform anchor probability and stopped-GD
transport remain analytic obligations.

### Verified mixed reference-cosine witness layer (2026-09-21)

`InitializationReferenceCosineMixedWitness.lean` and
`InitializationReferenceCosineMixedWidthWitness.lean` now pass direct Lean
4.34rc2 checks.  The aggregate import exposes both modules.  This verifies the
qualitative fixed-width witness and its width/rank padding reduction, but not a
width-uniform neighbourhood mass, inverse-logarithmic anchor tail, or the
stopped-GD closure.

### Verified finite common-event probability splice (2026-09-21)

`MeasureRealIntersectionLowerBound.lean` now exports
`measureReal_five_inter_lower_of_lower`.  It iterates the existing binary
intersection estimate for one entry event and four measurable component events,
and returns the exact lower bound `1 - (f₁ + f₂ + f₃ + f₄ + f₅)` for the
left-associated fivefold intersection used by the strict-reference half-ridge
ledger.  The edited module passes a direct Lean 4.34.0-rc2 check.  This is
only the finite probability splice: the component measurability and four
analytic lower bounds, followed by stopped-trajectory transport, remain open.

### Verified real frozen-complement ridge tail (2026-09-21)

`InitializationPostKickStrictReferenceComplementEnergyTail.lean` now exports
the real-measure facade
`measureReal_initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_le_exp`.
It converts the existing candidate Chernoff estimate from `ENNReal` to the
real probability form consumed by the strict-reference common-event ledger,
under the literal frozen-high reference-map equality.  Direct Lean and the
scoped OLean build pass under Lean 4.34.0-rc2 (4334 jobs).  This discharges
one of the four non-elementary ledger inputs; target-resolvent, strict-high,
actual/reference-error tails, and stopped-trajectory transport remain open.
