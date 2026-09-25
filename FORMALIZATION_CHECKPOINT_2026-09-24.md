# Formalization checkpoint — 2026-09-24

Lean toolchain: `leanprover/lean4:v4.34.0-rc2`. This checkpoint concerns the
compactified chord-jet Gaussian-field route in `MMNN_GD.tex`. It does **not**
claim that the manuscript's main theorem is formalized.

## Verified components

- All ten compactified chord source tests are jointly continuous. The
  corresponding frozen coefficient fields have continuous chart representatives
  and explicit endpoint derivatives through total order three. The extra
  commuting mixed-partial edge needed by the rectangle estimate is also
  proved. The actual selected coefficient energy integrates over the full
  product chart with a width-free bound.
- The normalized-source `L²` lift of a jointly continuous scalar field has
  derivative equal to the lift of its jointly continuous pointwise partial
  derivative. This supplies the one-dimensional section-differentiation tool.
- A dimension-free vector-valued `H¹ → C⁰` interval inequality, an iterated
  rectangle estimate under explicit section hypotheses, and a product-chart
  Fubini identity are proved.
- The actual phase-exposed normal tensor jet is conditionally Gaussian. Its
  covariance operator is exactly the environment-selected projected tensor
  Gram, with operator norm bounded by coefficient energy divided by `3r`.
  The normal conditional kernel is also identified as the projection of the
  independent flat outer-weight Gaussian product law.
- A finite Hilbert Gaussian Chernoff result converts column mass at most
  `3K` and covariance operator norm at most `K/r` into a `6K` squared-norm
  tail of at most `exp(-r)`. The standardized Gaussian source is now linked
  exactly to the actual phase-exposed normal tensor conditional kernel, so
  this finite-tensor tail is proved for that kernel, not merely for an abstract
  source law.
- The concrete finite chart-`L²` synthesis has an exact column-energy identity
  of `r` times the coefficient chart energy; multiplying by the raw variance
  `1/(3r)` gives the unprojected covariance trace `E_chart/3`. The actual
  normal-projected synthesis now has a proved trace bound of `E_chart/3`, and
  the unprojected synthesis has squared operator norm at most `E_chart`.
  Its coordinate action is compatible with the environment's normal projection.
  A separate smooth-core rectangle theorem bounds the field and both first
  derivatives by `9` times the ten-jet chart Hilbert norm.
- The projected chart-`L²` covariance operator has norm at most
  `E_chart/(3r)`. A finite Hilbert Gaussian Chernoff argument gives the
  `exp(-r)` norm tail, and an exact pushforward identity transfers this tail
  to the actual phase-exposed normal chart-`L²` conditional law. This law is
  also proved Gaussian. The pathwise sampled field has a complete smooth jet
  and agrees almost everywhere with every coordinate of the concrete `L²`
  synthesis.
- Summing exact squared output-slice energies yields a vector-valued
  `C¹` bound by `9` times the full chart-Hilbert norm, **without a `sqrt r`
  loss**. The measurable flat-Gaussian good event has complement probability
  at most `exp(-r)` and controls the field and first derivatives pathwise.
  The sampled field is identified with the literal environment-dependent
  normal-response family at each chart point. Existing shared-energy caps
  imply the chart energy budget, and a verified logarithmic calibration
  converts `O(log log n)` Hilbert energy into the manuscript's `log n` bound.
- The environment-selected endpoint chord jet is jointly measurable in its
  exposed environment and source coordinates; its actual conditional kernel
  has a verified conditional-distribution statement.
- The frozen Taylor rank separation `2 * (M + 3) < r` leaves at least `r/2`
  normal dimensions. A rank-dimensional negative-Laplace theorem and its
  calibrated half-rank corollary give the manuscript's `exp (-r/32)` Gaussian
  lower-tail charge from an isotropic covariance certificate. This replaces
  the five-coordinate small-ball estimate, whose polynomial charge is too
  weak for the proposed polylogarithmic endpoint grid.
- The squared norm of the zeroth sampled chord coefficient vector is exactly
  the existing common-section coefficient energy; the shared initialization
  event therefore supplies its floor at every chord. The sampled normal
  score vector is exactly the orthogonal normal projection of the full
  frozen score vector. On the scaled-factorial good event, the literal score
  norm is at least the frozen score norm minus `sqrt r` times the verified
  scalar Taylor-comparison envelope.
- The physical output-amplitude squared energy exceeds one with probability
  at most `exp(-n/4)`. Intersecting this cap with the shared initialization
  band bounds the selected ten-jet chart energy by `10 * residualCap²`, with
  no output-width factor. A conditional `exp(-r)` uniform chart-field event
  and its logarithmic vector bound are proved under the resulting energy
  calibration. The extra cap is charged only once in the global ledger.
- The actual phase-exposed conditional normal-response kernel is centered,
  has isotropic covariance in an orthonormal basis of the Taylor normal
  complement, and satisfies the fixed-chord `exp(-r/32)` lower-tail estimate
  at the common-section energy floor. The mean-zero statement is derived
  from the centered raw outer-weight law. Parseval identifies the normal
  complement coordinates with its projected-vector norm.
- The normal-basis response is identified pointwise with the sampled normal
  chord vector, and its conditional law is proved equal to the pushforward of
  the independent flat outer-weight Gaussian. Thus the actual sampled-vector
  fixed-node small-ball event has the same `exp(-r/32)` bound. On the shared
  initialization band, a concrete finite-grid union has total charge at most
  `(N+1)² exp(-r/32)`; no independence across nodes is assumed.
- On the chart good event and a finite-grid normal margin, the grid
  interpolation and scaled-factorial Taylor comparison now give a uniform
  lower margin for the **literal actual chord score**, with the explicit
  `sqrt r` Taylor-envelope subtraction.
- A checked flat-source good event intersects chart `C¹` control with
  avoidance of all concrete node-small-ball events. It implies a uniform
  literal-score lower bound under explicit mesh and Taylor-envelope
  inequalities. The scheduled width-cutoff mesh satisfies the required
  interpolation slack at the inverse-logarithmic energy floor. The physical
  amplitude-energy charge `exp(-n/4)` is eventually smaller than every fixed
  inverse-logarithmic tolerance.
- At the scheduled logarithmic rank, the scaled-factorial Taylor error is
  strictly below the interpolation margin. Consequently, every initialized
  sample in the augmented shared event whose realized outer-weight source is
  flat-source-good has a **strictly positive** uniform literal chord-score
  margin. The sum of chart and quadratic-grid Gaussian charges is eventually
  below twice any chosen inverse-logarithmic tolerance.
- The concrete sampled-normal grid-bad event is jointly measurable in the
  exposed phase and selected normal matrix. Integrating its conditional
  rank-tail bound gives an unconditional initialization estimate: one shared
  energy-event complement charge plus `(N+1)² exp(-r/32)`. The literal
  original outer matrix is identified with the selected normal sample for
  this grid event. The realized chart synthesis is likewise identified
  pointwise with the selected normal-phase synthesis.
- The exposed phase condition carrying the unit frequency cap and the exact
  chart coefficient budget `≤ 3K` is measurable. Every augmented-shared
  initialization sample satisfies it under the scheduled energy calibration.
  At each such exposed phase, the selected normal conditional kernel charges
  the chart-`L²` bad event by at most `exp(-r)`.
- The scalar sampled-jet field is jointly measurable in exposed phase, normal
  matrix, and chart endpoint. Its integrated chart energy is measurable and
  equals the squared chart-synthesis norm after normal projection of the
  supplied matrix. Avoidance of selected chart and original-matrix grid bad
  events gives the existing flat-source good event and hence the literal
  score bound, pathwise.
- The selected normal conditional kernel is almost surely supported on
  matrices fixed by the normal projection. Consequently, the measurable
  scalar chart-bad event and the direct chart-synthesis bad event have equal
  conditional measure. Integrating its `exp(-r)` tail gives an unconditional
  chart estimate with one exposed-budget-complement charge.
- The jointly measurable chart and finite-grid failures are integrated as one
  union on the intersection of their exposed phase conditions. The resulting
  unconditional bound charges the augmented shared-event complement exactly
  once, plus `exp(-r) + (N+1)² exp(-r/32)`.
- The scheduled selected chart/grid good conditions imply a strictly positive
  uniform literal-score margin at logarithmic rank. The complete augmented
  shared-event complement is eventually at most seven copies of the requested
  inverse-logarithmic tolerance; the chart/grid Gaussian charge costs fewer
  than two more copies.
- Under explicit chart, mesh, Taylor, and rank premises, the exact
  compactified score-small event has an unconditional probability bound by
  the augmented shared-event complement plus the two Gaussian charges.
  This uses a restricted conditional integration so the shared complement is
  still paid only once.
- At the scheduled logarithmic rank and width-cutoff mesh, the exact-score
  small event with radius `sqrt(energyFloor/100)/16` has eventual probability
  at most `9 * logarithmicTailTolerance n D`. This is an unconditional
  initialization tail, with only standard Lean axioms, and it has a matching
  real-valued probability interface.
- On the shared full-entry event, the **exact output-bias correction** after a
  fixed polylogarithmic first kick is eventually at most `1/16`. This uses
  its one-step-size factor directly, avoiding the obsolete combined bound's
  extra width factor. The exact output-amplitude correction remains separate.
- For the manuscript's unit-`L²` target, the target/bias residual is bounded
  by the Gaussian output-bias cap plus the actual target Hilbert norm, not
  the potentially larger coefficient `ℓ¹` sum. The shared trainable quantile
  is eventually at most `1/8`, so this component meets the sharp `9/8`
  post-kick allocation. Together with the verified exact bias correction,
  the normalized-target sharp-entry theorem leaves the mixed-kernel cap and
  its probability as the explicit amplitude-correction obligations.
- The exact initial residual has a measurable `L²` cap event. Its complement
  is bounded by the full-entry Gaussian charge plus the source-output Markov
  charge `(1/3)/sourceOutputCap²`. A conditional mixed-net adapter then bounds
  the exact amplitude correction on the physical interval, charging the
  established mixed-net failure plus one explicitly unproved point-score
  failure; no new custom axiom is introduced.
- The literal point kernel and point score are unchanged when the unexposed
  outer rows in the fixed-parameter block are set to zero. This permits the
  point test function to be selected from the exposed environment before
  outer-row resampling, but does not yet prove a determinant margin.
- The literal random-fixed point score is measurable in the full initialized
  sample. Consequently, its finite-grid lower-score event is measurable even
  when the kernel's fixed block comes from that same sample. This removes a
  measurability prerequisite, not the missing random-fixed small-ball rate.
- The literal interval-uniform point-score lower event is measurable: a
  countable dense subset of `[-1,1]` detects the lower bound because each
  sample's score energy is continuous. Its intersection with the mixed-net
  event is measurable too. The probability of this score event is still open.
- The five-point linearization row Gram for the **sample-selected** inner
  kernel is measurable and has the exact common-environment conditional law
  of complete independent outer rows. Reassembly identifies it with the
  existing row factorization at the exposed kernel. The existing Hoeffding
  estimate therefore gives an explicit determinant lower-tail bound for the
  literal random-fixed Gram under a stable truncated-fiber determinant floor
  on a measurable environment event. That floor and its complement rate are
  not yet proved.
- The stable-margin premise of this selected row-Gram tail now follows from
  two numerical facts about its actual truncated fiber mean: entries bounded
  by `C`, and determinant at least `d + 600 rho (C + rho)^4`. The explicit
  five-by-five perturbation lemma supplies the `600` loss. Proving those
  numerical facts on a high-probability measurable environment event remains
  the substantive determinant-floor gap.
- The entry fact is now automatic under the already required common-fiber
  residual cap: every exact truncated point-score mean entry is bounded by
  `n` times the retained row-product envelope, even when the point kernel is
  selected from that environment. Thus the tail theorem now needs only the
  quantitative mean-determinant floor on the good environment event; no
  separate mean-entry hypothesis remains.
- The exact truncated mean with its kernel selected from the common
  environment is now jointly measurable through complete-row reassembly.
  Consequently its five-by-five determinant-threshold event is measurable
  on the common-environment space. This removes the measurable-event
  prerequisite for a determinant-floor tail, but not the positive floor or
  its probability estimate.
- The literal selected row-Gram determinant tail now uses the selected mean's
  measurable determinant event directly. Intersecting it with the strict
  output-bias cap supplies the residual envelope, and the cap's complement
  is charged by the existing Gaussian output-bias tail. The resulting bound
  has no abstract stable-margin premise: its sole unestimated probability is
  the complement of the actual selected-mean determinant event.
- The retained point-score row sum is now identified exactly as the Gram of
  the linearization with bad complete outer rows masked. Its exact truncated
  fiber mean is positive semidefinite and has nonnegative determinant, with
  integrability supplied by the previously proved entry envelope. A positive
  quantitative determinant floor still requires strict nondegeneracy; the
  untruncated comparison would additionally require a suitable row-moment
  estimate and has not been asserted.
- Strict positivity of the exact truncated fiber mean now has a verified
  positive-measure row-witness criterion: if retained complete-row Grams have
  positive determinant on a set of positive conditional row measure, their
  entrywise integral is positive definite and has positive determinant. The
  finite quadratic-form/integral identity is factored out for reuse. A
  concrete witness and a uniform quantitative margin across likely common
  environments remain to be proved.
- Fixed-fiber point-score coefficients, their finite linearization, and the
  untruncated row-Gram determinant are continuous in the complete outer rows.
  Truncation agrees with that Gram whenever every row survives the weight cap.
  The exact product row law supports every array with phases in the interior
  of their uniform laws, so one such strictly retained nonsingular array
  implies a positive determinant of the exact truncated fiber mean. Producing
  that array for the selected point kernel, and making the determinant floor
  uniform on a high-probability environment event, remain open.
- A repeated point-score test pair (the same point and output coordinate in
  two of the five slots) forces both the raw row-Gram and the exact truncated
  fiber-mean determinants to vanish. At every positive threshold the selected
  determinant event is then empty. Thus no positive floor can hold for the
  current interface with arbitrary test arrays; the next witness argument
  must explicitly select nonduplicated point-coordinate pairs.
- A diagonal five-column minor with nonzero diagonal entries now certifies a
  positive full row-Gram determinant. For the literal point-score matrix,
  zero cross-coordinate outer weights make the selected minor diagonal, so
  five nonzero scalar source-integral coefficients suffice. Combined with
  interior phases and a strict weight cap, this proves positivity of the
  exact truncated fiber-mean determinant. Constructing such an array and
  proving its five scalar coefficients nonzero for the selected environment
  remain analytic tasks; no uniform numerical floor follows yet.
- The literal row coefficient factors as its selected outer weight times a
  continuous scalar cosine integral. At zero outer weight that integral is
  exactly the residual--point-kernel pairing. A nonzero pairing therefore
  supplies an arbitrarily small nonzero coefficient. Five one-coordinate
  rows are now assembled explicitly: with five distinct output coordinates
  and outer rows, five nonzero pairings imply a positive exact truncated
  fiber-mean determinant. At one point all five pairing hypotheses collapse
  to a single scalar nonvanishing condition. This criterion is pointwise;
  proving a high-probability **uniform-in-point quantitative** determinant
  floor still requires further analytic work, and the pairing may vanish at
  some points even when the full score remains nondegenerate.
- Repository audit found that the stronger width-free **vector** endpoint
  modulus, grid interpolation, shared chart tail, node lower tail, and
  unconditional scheduled compactified exact-score small-event bound are
  already formalized in the chord-jet chain. The newly added scalar modulus
  duplicated that vector result and has been removed to keep the proof
  economical. The scheduled exact-score theorem gives a nine-tolerance
  inverse-log bound, but does not by itself close post-kick entry energy or
  the stopped-dynamics hypotheses.
- The exact frozen score now has a verified Gaussian-linear plus centered
  Hermitian-quadratic decomposition. A five-projection small-ball theorem
  controls the literal score under an explicit linear-covariance singular
  margin and signed spectral budgets; its covariance matrix is identified
  exactly as one third of the Gram of five amplitude covectors. The two
  signed spectral budgets are now supplied by one measurable, scheduled
  projected-row event on the non-amplitude environment. The required
  Gaussian linear-covariance margin is not yet proved at the needed rate.
- A scalar obstruction theorem shows that the current equal Gaussian
  trainable caps cannot satisfy both the post-kick chord margin and the
  first-kick correction budget when the requested score radius is at most
  one. This is a verified incompatibility of that adapter's calibrations,
  not a failure of the score small-ball estimate.
- The chart-jet score theorem's **actual scheduled radius** is eventually at
  most one. The new theorem specializes the equal-cap obstruction to that
  radius, for any kick expansion schedule. Thus feeding the verified
  nine-tolerance exact-score tail into the coarse post-kick headline cannot
  close both its chord-margin and first-kick-correction assumptions. The
  existing **direct post-entry energy** certificate removes the correction
  premise entirely, so that is the economical route for entry energy. It
  retains a polylogarithmic entry-energy cap rather than the old constant
  cap, and its remaining chord-margin and stopped-dynamics calibrations
  must be checked at that scale.
- `InitializationChordJetDiskScoreRadiusAlignment.lean` proves that the
  smaller disk-schedule radius `logarithmicTailTolerance n (D + 4)` is
  eventually below the unconditional chart-jet exact-score radius. The
  disk-schedule endpoint-small event therefore has an unconditional
  nine-`logarithmicTailTolerance n D` tail. This removes the score-threshold
  mismatch in the already proved initial-hidden-disk strict-projection
  chord-margin schedule. A further theorem transfers this to the **actual
  strict-projected post-kick chord lower event**, with its failure bounded by
  the four explicit entry, high-source, complement-source, and disk charges
  plus that nine-tolerance score charge.
- `InitializationStrictLocalizedCovarianceScheduledUnconditionalTail.lean`
  inserts the same score tail into the existing scheduled full-entry,
  analytic-net, high-source, complement-source, and disk ledger. Shifting
  the shared Gaussian exponent by three makes its cap agree exactly with
  the score theorem. The **entire disk-localized strict covariance good
  event** now has an unconditional failure bound of ten
  `logarithmicTailTolerance n D`; its Lean theorem has only standard axioms.
  This is a probability theorem, not yet the covariance `1/64` certificate.
- `InitializationStrictLocalizedCovarianceScheduleAccuracyObstruction.lean`
  proves why the latter does not follow from the same coarse analytic-net
  schedule: its accuracy parameter is `1`, and the operator error is at least
  its accuracy parameter. Hence the required `operatorError ≤ 1/128` is
  impossible there. A fine-accuracy analytic-net schedule must replace the
  coarse one before the covariance/parametrix transfer; the existing mixed
  diagonal schedule proves a fine error bound for a different cap/grid and
  needs alignment with the disk-localized event.
- `InitializationPostKickProjectedAmplitudeFineNetSchedule.lean` makes the
  first such alignment: the actual strict-projected cap `sqrt n * B + 1` is
  eventually at most `n`, so the existing finite mixed-net pass-off theorem
  applies. On a common fine schedule it proves both analytic-net operator
  error `≤ 1/128` and the inverse-power net failure bound, with only standard
  axioms.
- `InitializationStrictLocalizedCovarianceFineScheduledLedger.lean` now
  combines that fine projected-cap net with the full-entry, exact-score,
  sharp source, and disk charges in one **unconditional** joint-event failure
  inequality. Its bound retains the exact additive charges, including the
  inverse-power net term.
- `InitializationStrictLocalizedCovarianceFineScheduledCertificate.lean`
  discharges all deterministic side conditions of the existing localized
  Schur theorem on that same event. It proves the **actual post-kick
  strict-reference finite-source covariance norm is at most `1/64`** there,
  and transfers the unconditional joint-event failure bound directly to the
  covariance-bad event. Both results pass targeted Lean verification with
  standard axioms only.
- `InitializationStrictLocalizedCovarianceFineLogTail.lean` absorbs the
  exponential fine-net charge, polynomial source remnants, and shifted
  inverse-logarithmic charges. The resulting **unconditional actual post-kick
  strict-reference covariance failure rate** is at most
  `10 * logarithmicTailTolerance n D` for all sufficiently large widths.
  The theorem passes targeted Lean verification and has only standard axioms.
  Its import of `InitializationStrictLocalizedCovarianceScheduledLedger.lean`
  also requires that previously omitted source file to be tracked for CI.
- `InitializationStrictLocalizedCovarianceFineEnvironmentShell.lean` strengthens
  this from a samplewise covariance statement to a **Borel exposed-pair
  shell**: every fine good sample selects a pair in the shell, the covariance
  norm is `≤ 1/64` for every pair in it, and the probability of selecting a
  pair outside it is at most ten inverse-logarithmic tolerances. This is the
  shellwise form needed by conditional Gaussian estimates. Targeted Lean
  verification and axiom audits pass.
- `InitializationPositiveStrictCutoffComplementTail.lean` defines a strictly
  positive spectral cutoff equal to the direct-Taylor tolerance divided by
  the square root of the selected finite spectral dimension. The resulting
  strict-complement source tail at radius `n⁻¹⁰` has charge
  `2δ + (4/3)n⁻²⁰`; at logarithmic rank with
  `δ = logarithmicTailTolerance n (D+5)`, its entire charge is eventually
  at most `logarithmicTailTolerance n D`. This removes the zero-cutoff
  restriction for the complement-tail estimate itself, with standard axioms
  and targeted verification only.
- `InitializationPostKickPopulationGaussianLocalizedSchurRate.lean` removes
  the fixed `1/64` loss from the deterministic Schur step. For any `κ > 0`,
  a chord floor satisfying `6144πr ≤ lower * κ²` and empirical operator
  error at most `κ/128` give strict-reference covariance at most `κ/64`,
  uniformly on the localized exposed-pair shell. This is the precise
  shrinking-covariance interface needed by Gaussian quadratic concentration;
  the theorem is verified with standard axioms. The fine schedule now meets
  these width-dependent premises on the zero-cutoff shell below.
- `InitializationInitialHiddenDiskScaledSchurMargin.lean` now supplies the
  **chord-floor half** of that recalibration. On the actual shared Gaussian
  threshold and sharp zero-cutoff projection radii, the disk-to-kick margin
  contains `sqrt(6144πr) * (log n)²`, and its square is exactly the floor
  paired with `κ = (log n)⁻²` in the scaled Schur inequality. The theorem
  establishes the literal projected lower-chord premises, not merely an
  asymptotic comparison. The edited target passes Lean with standard axioms.
  The matching operator-net estimate is supplied by the next item, and their
  common shrinking-covariance shell is assembled below.
- `InitializationPostKickProjectedAmplitudeFineNetSchedule.lean` now factors
  the original projected-cap pass-off proof through the quantitative bound
  `operatorError ≤ 2 * postKickMixedRenewalHoeffdingAccuracy n`. Mathlib's
  logarithm-versus-power asymptotic then proves this is eventually at most
  `logarithmicTailTolerance n 2 / 128`, exactly the empirical share for
  `κ = (log n)⁻²`. The prior `1/128` result is preserved, and the edited
  module passes targeted Lean verification with standard axioms.
- `InitializationStrictLocalizedCovarianceFineShrinkingShell.lean` combines
  those two calibrated premises on one Borel exposed-pair shell. Every fine
  shared-Gaussian good sample selects this shell, and every pair in it has
  strict-reference covariance norm at most
  `logarithmicTailTolerance n 2 / 64`. Its complement still costs at most ten
  inverse-logarithmic tolerances. Targeted Lean verification and axiom audits
  pass; this is a zero-strict-cutoff shell, not yet the sharp entry tail.
- `InitializationStrictLocalizedCovarianceFineReferenceGaussianTail.lean`
  integrates the canonical conditional Gaussian norm tail on that shell.
  At covariance `(log n)⁻²/64`, the Gaussian charge is eventually at most
  any chosen inverse-logarithmic tolerance; the unconditional frozen-reference
  norm-tail charge is at most eleven such tolerances. This still excludes the
  strict-high and actual/reference error components of the actual field.
  Its targeted build and standard-axiom audit pass.
- `InitializationRenewalScalePositiveStrictCutoffTail.lean` replaces the
  direct-Taylor-sized positive cutoff by `n⁻¹ᐟ⁸ / sqrt((r+1)(M+1))`.
  Its cutoff-times-square-root-dimension term is exactly `n⁻¹ᐟ⁸`, so the
  strict-complement tail at radius `n⁻¹ᐟ¹⁰` has a power-small Markov charge
  and is eventually within one requested inverse-logarithmic tolerance.
  This is unconditional in the chosen finite degree, with targeted Lean
  verification and standard axioms. It is not yet joined to the fine shell,
  whose current complement radius is the much smaller `n⁻¹⁰`.
- `InitializationActualStrictHighProjectedGaussianNormTail.lean` proves that
  the measurable strict-high projector has rank at most `(r+1)(M+1)`:
  the zero positive cutoff equals the genuine Hilbert-compression Gram, and
  raising the cutoff only shrinks its range. A projection-trace identity then
  gives the same Hilbert--Schmidt mass bound. For each fixed exposed
  environment, the projected standardized amplitude has a Gaussian squared-
  norm tail at `(4/3)(r+1)(M+1)(log(delta⁻¹)+1/2)`, with failure at most
  `delta`. The named Lean 4.34rc2 build passes with standard axioms and no
  `sorry`. This does not yet integrate the estimate over the random exposed
  environment or control the resulting high source field.
- `InitializationActualStrictHighProjectedGaussianGlobalTail.lean` now
  integrates that finite-rank Gaussian estimate over the actual random
  non-amplitude environment. The existing measurable strict-high/complement
  pair kernel has the fixed-environment amplitude law in every fiber, so its
  uniform rank-sized tail transports to the literal sample-selected high
  projection with failure at most `delta` and no environment charge. The
  target passes Lean 4.34rc2 with only standard axioms and no `sorry`.
  The remaining analytic step is to turn this projected-amplitude size into
  a sharp high-source/renewal estimate; the old full-source bound is too large.
- `InitializationActualStrictHighSourceFiniteRankTail.lean` now makes that
  first high-source transfer: on full entry, the complete source map has the
  existing operator factor `sqrt(1+r W²)`, so a rank-sized high-amplitude
  radius `R` bounds the literal strict-high source field at any radius above
  `sqrt(1+r W²) R`. Its unconditional failure charge is the calibrated
  full-entry Gaussian budget plus the independent amplitude allocation
  `delta`. The exact scalar premises are the Gaussian threshold at most
  `R²` and the strict source-radius inequality; both the event theorem and
  its budget corollary pass targeted Lean 4.34rc2 verification with standard
  axioms and no `sorry`. This removes the full-width amplitude radius from
  this source-tail step, but scalar polylog calibration, positive-cutoff
  covariance control, and old--new renewal remain open.
- The same module now exports a fully explicit high-source radius:
  `sqrt(1+r W²)` times the square root of the rank-`(r+1)(M+1)` Gaussian
  threshold, plus one unit of strict slack. For every `0 < delta ≤ 1`, its
  literal high-source event has probability at most the full-entry Gaussian
  budget plus `delta`, with no remaining radius-fitting premise. The edited
  target and standard-axiom audit pass under Lean 4.34rc2. The later proof
  still must show this explicit radius meets the chosen polylogarithmic
  chord/covariance schedule; the theorem does not supply renewal suppression.
- `InitializationPositiveStrictLocalizedSharpTail.lean` now constructs the
  corresponding positive-cutoff probability ledger for the literal joint
  disk-localized event. It uses the renewal cutoff
  `n⁻¹ᐟ⁸ / sqrt((r+1)(M+1))`, the explicit finite-rank high-source radius,
  and strict-complement radius `n⁻¹ᐟ¹⁰`. Its failure is bounded by the
  supplied entry, analytic-net, and score charges, plus the calibrated
  full-entry Gaussian/high-amplitude charges, the positive-cutoff complement
  charge, and the existing disk charge. The named Lean 4.34rc2 target builds
  with standard axioms and no `sorry`. This closes the probability assembly
  at a positive cutoff; the shrinking-shell geometry and inverse-log scalar
  absorption for this new event remain unproved.
- `InitializationPositiveStrictLocalizedFineScheduledLedger.lean` instantiates
  that positive-cutoff event at the logarithmic hidden-rank and fine projected-
  net schedule, assigning `q/4` of the shared tolerance `q` to the source
  split. It proves an eventual explicit sum of the entry, net, nine-tolerance
  score, high-source, renewal-complement, and disk charges. The named Lean
  4.34rc2 target builds with standard axioms and no `sorry`. This is the
  scheduled *probability* milestone only: the new sum has not yet been
  absorbed into ten inverse-log tolerances, and the positive-cutoff sample
  has not yet been shown to enter the shrinking covariance shell.

The named Lean targets for these additions passed local targeted `lake build`
checks without `sorry`; printed axiom audits for the new principal results
show only `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining closure path

1. Extend the now-unconditional shrinking strict-reference covariance shell
   before inserting it into the stopped-dynamics ledger. The current
   shrinking shell still uses strict cutoff `tau = 0`. The sharp Gaussian
   field theorem requires `tau > 0` for its strict-high term. A
   positive-cutoff complement-tail schedule is now proved at a
   renewal-compatible power scale, but it has not been synchronized with the
   disk-localized shell. Its complement radius `n⁻¹ᐟ¹⁰` is too large for the
   current coarse cubic high-source radius in the chord comparison. Moreover the
   existing strict-high norm bound divides a full-source radius by `tau`,
   so even the larger cutoff alone does not meet the field component budget.
   The manuscript instead uses a positive cutoff near `n⁻¹ᐟ⁸`, a
   polylogarithmic projected-amplitude/high-source radius, and old--new
   renewal to suppress the adaptive high field. Those sharper controls,
   positive-cutoff covariance control, and the remaining actual-field tails are
   necessary for the manuscript inverse-logarithmic entry probability. The scaled Schur
   interface, matching fine-net accuracy, stronger chord-floor inequality,
   shrinking environment shell, and integrated frozen-reference Gaussian
   tail are now proved for the shared Gaussian zero-cutoff schedule.
   The coarse chord adapter
   still needs `|expansion| * scoreRadius ≥ n * H` to offset its full-entry
   error. The direct post-entry energy certificate already avoids the
   incompatible separate first-kick correction budget; extending the
   mixed-kernel route solely to reprove entry energy would add conditional
   work without closing this chord-margin requirement. A sharper chord error
   estimate or different calibration remains necessary for that adapter. The
   initial-hidden-disk strict-projection schedule is the available sharper
   chord route. Its exact-score tail and full coarse-scheduled event
   probability are unconditional, but that event's analytic-net operator
   error is provably too large at accuracy `1`. A separate fine schedule now
   meets the shrinking inverse-square-log empirical share at the correct
   projected cap, and its full joint probability ledger, shrinking covariance
   shell, and ten-tolerance tail are proved. The direct-energy
   certificate also leaves its explicit transport, parametrix, horizon,
   curvature, and PL-scale inequalities to be discharged.
   Population decay separately requires a uniform **point-score** lower bound,
   which the chord divided-difference theorem does not supply. The existing
   finite-grid point-score theorem still assumes a stable exposed five-by-five
   determinant margin and a fixed-parameter conditional law; an exposed-kernel
   identity, literal-score measurability, and the sample-selected row-Gram
   conditional tail now handle that transfer. The stable truncated-fiber
   determinant floor remains open. The alternate signed quadratic route
   discharges its spectral budgets on an exposed event, but still needs a
   lower linear-covariance margin. Audit the final
   theorem for remaining conditional hypotheses and nonstandard axioms.

The earlier fixed-node polynomial-grid union bound did not close the desired
inverse-log score estimate. The later chart-field/vector interpolation route
**does** establish an unconditional nine-tolerance compactified exact-score
tail. The post-kick entry-energy, point-score population margin, and
stopped-dynamics closure remain open; the final theorem is not yet proved.

## Positive-cutoff fine-event inverse-log budget

`InitializationPositiveStrictLocalizedFineLogTail.lean` now absorbs the
scheduled positive-cutoff event's exact additive charges into
`10 * logarithmicTailTolerance n D` for all sufficiently large widths. The
proof reuses the existing exponential-net estimate, full-entry Gaussian
budget, shifted logarithmic-tail comparison, and renewal Markov estimate;
it introduces no new probabilistic hypothesis. The edited source passes
`lake env lean` and its named `:olean` target under Lean 4.34.0-rc2, has no
`sorry`, and its main theorem depends only on the standard axioms.

This completes the probability accounting for that event, not its geometric
meaning. The next gap is to prove that the event's positive-cutoff, finite-rank
high-source radius and `n⁻¹ᐟ¹⁰` complement radius enter the shrinking
covariance shell. The global manuscript first-hitting theorem remains open.

## Positive-cutoff chord-error reduction

`InitializationPositiveStrictLocalizedProjectionErrorScale.lean` proves that
the renewal complement radius `n⁻¹ᐟ¹⁰` makes the literal strict-projection
chord error at most one whenever its remaining factors are at most
`n¹ᐟ⁴⁰`. At the manuscript logarithmic rank and kick exponent, Lean now
discharges the rank, expansion, fixed target, and shared-Gaussian entry-cap
factors. The precise remaining scalar hypothesis is

`initializationStrictHighFiniteRankGaussianSourceRadius r M W (q/4) ≤ n¹ᐟ⁴⁰`

for the canonical direct-Taylor degree `M`. This is a bound on the *actual*
finite-rank radius, not a replacement radius. The edited target passes both
its direct source check and named `:olean` build under Lean 4.34.0-rc2, with
no `sorry` and only standard axioms. The radius bound, positive-cutoff shell
inclusion, and final theorem are still unproved.

`InitializationPositiveStrictLocalizedFineShrinkingShell.lean` then verifies
the complete geometric transfer *conditional on precisely that radius cap*:
every positive-cutoff scheduled good sample enters the existing measurable
quadratic-log shrinking environment shell. It reuses the actual disk-score
margin, proves the positive-cutoff projection error estimate, and calls the
generic shell-inclusion theorem. Its direct source check and named `:olean`
build pass with no `sorry` and only standard axioms. The outstanding radius
cap is being treated as a separate quantitative degree-growth problem; this
conditional transfer is not an unconditional shell theorem.

The same conditional module now also transfers the verified ten-tolerance
positive-event probability to the *sample-selected shell failure event*.
Thus the probability and geometry are already joined at exactly one visible
radius-cap hypothesis; no extra measurability or union-bound charge remains
in this splice. Its updated direct source check passes with standard axioms.

The actual positive-cutoff strict-reference covariance bad event is now
defined and its inverse-square-logarithmic threshold has the same conditional
ten-tolerance tail. The proof combines the sample-selected shell failure
bound with the previously verified uniform covariance estimate on that
shell. Its edited source check passes with no `sorry` and standard axioms;
the finite-rank radius cap remains the sole open scalar premise here.

`InitializationPositiveStrictLocalizedHighRadiusCap.lean` verifies the
subpower bounds for the logarithmic rank, calibrated outer Gaussian scale,
and the Gaussian logarithm inside the explicit high-source radius. A finite
scalar square-root calculation proves the required `n¹ᐟ⁴⁰` radius cap from
just `M + 1 ≤ n¹ᐟ²⁰⁰` for the canonical Taylor degree. The follow-on
`InitializationPositiveStrictLocalizedDegreeConditionalCovariance.lean`
threads precisely that degree premise into the ten-tolerance actual
strict-reference covariance tail. Both edited Lean targets pass local named
builds with standard axioms and no `sorry`. The canonical degree subpower
estimate is not yet proved; in particular, the latter theorem is still
conditional and cannot be cited as the manuscript's unconditional tail.

## Unconditional positive-cutoff strict-reference covariance tail

`InitializationPositiveStrictLocalizedDegreeSubpower.lean` closes the
canonical-degree estimate previously left open. It bounds the actual
calibrated mesh by a width power, controls its lattice cardinality and
nested output-row Gaussian quantile, then proves the *selected* direct-Taylor
degree satisfies `M + 1 ≤ n¹ᐟ²⁰⁰` eventually. Consequently the explicit
finite-rank high-source radius is at most `n¹ᐟ⁴⁰`. These are unconditional
eventual statements at the shared logarithmic-rank schedule, not an alternate
degree or an assumed radius.

`InitializationPositiveStrictLocalizedFineUnconditionalCovarianceTail.lean`
uses that radius estimate to remove the final premise from the positive-
cutoff shell and covariance probability theorems. The actual sample-selected
strict-reference covariance exceeds `(log n)⁻²/64` with probability at most
`10 * logarithmicTailTolerance n D` for all sufficiently large `n`.
The two edited targets pass direct Lean 4.34.0-rc2 source checks and named
`:olean` builds; no `sorry` or nonstandard axiom appears in the principal
proofs. This is a strict-reference initialization covariance result. It does
not yet prove the adaptive actual-feature covariance, reconstruction/ridge
estimate, stopped-ball PL/Taylor inequalities, or the final first-hitting
theorem.

The measurable positive-cutoff shrinking shell now also feeds the existing
conditional Gaussian integration theorem. In
`InitializationPositiveStrictLocalizedFineReferenceGaussianTail.lean`, the
frozen-reference complement norm exceeds `2/3` with probability at most
`11 * logarithmicTailTolerance n D` eventually. This combines ten tolerances
for leaving the shell with one for the Gaussian norm on it. The edited target
passes a direct Lean 4.34.0-rc2 check and named `:olean` build with no
`sorry` and only standard axioms. The strict-high component, actual/reference
comparison, adaptive reconstruction, and stopped-dynamics closure remain
separate analytic obligations.

## Rank-sized actual/reference comparison error

`InitializationPostKickStrictReferenceHighSourceErrorBound.lean` replaces the
full-source radius in the existing literal actual/reference complementary
field error estimate by the separately controlled strict-high source radius.
Its measurable bad-event bound now charges full-entry failure, the finite-rank
strict-high source tail, and the strict-complement source tail; it no longer
charges the full-source Gaussian tail. The edited module passes a direct Lean
4.34.0-rc2 check and a named `:olean` build, with no `sorry` and only standard
axioms.

This is not yet the sharp actual-field tail. The pointwise error bound still
multiplies the feature-map discrepancy by a coarse `n * A` complement-amplitude
cap. On the current positive-cutoff schedule, that bound is too large for the
required small field-component budget. A conditional Gaussian or sharper
vector-specific comparison must replace this coarse amplitude step before
the actual-field and stopped-dynamics probability ledgers can close.

## Adaptive cutoff-band Gaussian route

`InitializationAdaptiveCutoffBandNullFieldGlobalTail.lean` identifies the
conditional Gaussian core field with the literal null summand in the
three-way actual/reference error split. Its finite squared-column
Hilbert--Schmidt event therefore gives a global null-summand norm tail, rather
than applying a worst-case complement-amplitude norm to the entire field.

`InitializationLowerCutoffFiniteRankAmplitudeTail.lean` replaces the old
full-width lower-cutoff Gaussian radius by a shifted-Legendre finite-rank
radius. The exposed lower-cutoff radius event fails with probability at most
its allocated `delta`; on the actual positive-cutoff logarithmic schedule,
that radius is eventually at most `n^(1/40)`. These two targets pass direct
Lean 4.34.0-rc2 checks and named `:olean` builds, with no `sorry` and only
standard axioms.

The remaining analytic work is to bound the squared-column Hilbert--Schmidt
event's failure probability at this rank-sized radius, control the small and
negligible summands of the three-way split, and fit all three charges into
the actual-field and stopped-dynamics ledger. The full theorem is still open.

`InitializationAdaptiveCutoffBandFiniteRankInitialBoundsTail.lean` now inserts
the rank-sized lower-cutoff radius into the full three-condition exposure
ledger. Its lower-amplitude charge is exactly the allocated `delta`, plus the
existing literal strict-high source and output-bias tails for the other two
conditions. This named target builds under Lean 4.34.0-rc2 with no `sorry`
and only standard axioms. The next quantitative step is to use these exposed
conditions, together with the full-hidden Cauchy certificate, to control the
squared-column Hilbert--Schmidt event at the rank-sized radius.

`InitializationAdaptiveCutoffBandRankSizedHSEventTail.lean` now carries out
that event-level transfer. It combines the actual raw full-hidden Cauchy good
event with the finite-rank initial-exposure and outer-row bounds, then bounds
the mapped Hilbert--Schmidt bad-event probability by the raw Cauchy failure,
the allocated lower-radius `delta`, and the strict-high source, output-bias,
and outer-weight tails. The new target passes a direct Lean 4.34.0-rc2 source
check and its named `:olean` build, with no `sorry` and only standard axioms.
This is a probability ledger, not yet a calibrated vanishing estimate for the
canonical schedule: the raw Cauchy and remaining component charges still need
to be inserted into the actual-field and stopped-dynamics closure.

`InitializationAdaptiveCutoffBandCalibratedHSEventTail.lean` now spends the
existing radius-seven Cauchy probability ledger in that event: its Cauchy
failure is at most `2 * δ`, alongside the finite-rank lower-radius `delta`
and the still literal strict-high source, output-bias, and outer-row tails.
`InitializationAdaptiveCutoffBandNullFieldHSEventTail.lean` converts any such
real Hilbert--Schmidt failure bound into a real tail for the literal null
summand of the three-way field split, adding the conditional Gaussian charge
`rho² / (3 * radius²)`. Both new modules pass direct Lean 4.34.0-rc2 checks
and named `:olean` builds, with no `sorry` and only standard axioms.
The remaining quantitative step is to choose a canonical `rho` and null-field
radius so this Gaussian charge is small, then calibrate the three literal
Gaussian tails and the other two field summands. This does not yet establish
the actual-field or stopped-dynamics theorem.

`InitializationAdaptiveCutoffBandNullFieldCalibratedCauchyTail.lean` now
composes those two modules for the literal null summand itself. Its tail is
bounded by `2 * δ + delta`, the three still explicit Gaussian source/bias/row
tails, and the exact conditional charge `rho² / (3 * radius²)`. The new file
passes direct Lean 4.34.0-rc2 verification and its named `:olean` build, with
no `sorry` and only standard axioms. This is a finite-parameter theorem;
the next analytic obligation is the canonical-schedule scalar inequality
making `rho² / radius²` small while keeping the radius within the available
actual-field error budget.

`InitializationRenewalCutoffFiniteRankRadiusScale.lean` proves that the
dimension-normalized renewal cutoff cancels the finite-rank Gaussian radius's
spectral dimension, and packages a `2 * n^(-1/10)` exposure bound whenever the
canonical Cauchy remainder and lower-radius cap hold.
`InitializationRenewalCutoffCanonicalCauchyExposureScale.lean` discharges
those premises for the selected radius-seven mesh, logarithmic Taylor degree,
and positive-cutoff schedule. Thus the full Cauchy-plus-cutoff exposure factor
inside `rho` is eventually at most `2 * n^(-1/10)`. Both new Lean 4.34.0-rc2
targets pass direct checks and named `:olean` builds without `sorry` or
nonstandard axioms. The next scalar step must bound the remaining row,
`sqrt(r)`, kick, residual, and strict-high source factors in `rho`, then fit
the resulting null-field Markov charge into the actual-field budget.

`InitializationAdaptiveCutoffBandRowScheduleCap.lean` compares the disk-event
outer-weight quantile with an existing full-entry Gaussian quantile at a
slightly smaller failure allocation. It proves the literal row `ℓ¹` radius
is eventually at most `n^(1/40)`. The deterministic scalar lemma in
`InitializationAdaptiveCutoffBandHilbertSchmidtRadiusScale.lean` combines this
with the tenth-power exposure and the rank, kick, residual, and high-source
caps. Finally,
`InitializationAdaptiveCutoffBandCanonicalHilbertSchmidtRadius.lean` proves
that the full canonical Hilbert--Schmidt radius is eventually at most
`20 * sqrt(n^(1/40)) / n^(1/40)`, and its conditional Gaussian Markov charge
at null-field radius `n^(-1/100)` is eventually at most one quarter of the
shared inverse-logarithmic tolerance. All three new Lean 4.34.0-rc2 targets
pass direct checks and named `:olean` builds, without `sorry` or nonstandard
axioms. The remaining null-field probability ledger must still calibrate
the strict-high source, output-bias, and outer-row tails; the other two
field summands and stopped dynamics remain separate obligations.

`InitializationAdaptiveCutoffBandGaussianTailLedger.lean` now charges those
three literal tails at the canonical full-entry and disk-event quantiles.
For positive finite allocations `q` and `delta`, their total is at most
`2*q + 3*delta/2`. At logarithmic rank with `q = logarithmicTailTolerance n
(D+5)` and `delta = q/4`, this becomes `(19/8)*q` eventually. The new
module passes direct Lean 4.34.0-rc2 checking and its named `:olean` build;
both declarations use only standard axioms and no `sorry`. This closes the
three-tail calibration, not the whole null-field estimate: the calibrated
conditional theorem still needs its canonical hypotheses assembled and the
resulting constant multiple of `q` absorbed into the requested inverse-log
budget. The other field summands and stopped dynamics remain open.

`InitializationAdaptiveCutoffBandNullFieldGaussianCalibratedTail.lean` now
inserts that three-tail ledger into the literal cutoff-band null-field
probability theorem. Its finite conclusion is
`2*q + (9/2)*delta + (1/3)*rho^2/radius^2`; when `delta=q/4` and the already
proved canonical Markov charge is at most `q/4`, the total is `27*q/8`.
The same module proves that this constant is eventually absorbed by the
target inverse-log tolerance using the existing one-exponent-shift lemma.
The module passes direct Lean 4.34.0-rc2 checking and its named `:olean`
build, with only standard axioms. Its reference-condition, mesh-budget,
positive-cutoff, and selected-radius premises were not yet assembled at
that checkpoint; no final null-field or stopped-dynamics conclusion followed.

The five radius-seven finite union-budget inequalities have now been
extracted from `InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate.lean`
as a reusable public theorem. The older degree-certificate proof calls that
same theorem, so the arithmetic is not duplicated. The small-budget
cutoff-band null-field corollary in
`InitializationAdaptiveCutoffBandNullFieldGaussianCalibratedTail.lean` now
requires only `δ ≤ 1`, nonzero widths, and a positive mesh for those five
probability side conditions. Both edited Lean targets compile with only
standard axioms and no `sorry`. The reference condition, canonical cutoff
and selected null radius, and the other field summands remain open.

`InitializationAdaptiveCutoffBandCanonicalNullFieldProbability.lean` now
selects the logarithmic hidden rank, calibrated radius-seven mesh, explicit
Taylor degree, positive renewal cutoff `tau`, actual band cutoff `tau/2`,
and null radius `n^(-1/100)` in a single theorem. It uses the calibrated
literal null-field tail, the canonical Markov estimate, and the proved
`27*q/8` inverse-log absorption to obtain the requested failure tolerance
eventually. This removes the scalar scheduling and finite probability
premises from this particular null-field summand. The theorem quantifies
over a supplied `InitializationPostFirstKickStrictReferenceCondition` with
the candidate feature-map identity; it does **not** prove that such a
condition exists. The other first-kick summands and stopped dynamics are
also still open. The edited module passes direct Lean 4.34.0-rc2 checking
and its named `:olean` build with no `sorry` and only standard axioms.

`InitializationAdaptiveCutoffBandCanonicalNullFieldUnconditionalTail.lean`
now removes the supplied strict-reference condition from this *one* null
summand. The existing frozen-high candidate constructor provides its
measurable feature map and inverse-ridge effective-dimension field for
each positive width. The covariance-comparison shell and its error value
do not enter the cutoff-band null-tail bound, so no covariance-margin
hypothesis is introduced. Thus the actual positive-cutoff null-field event
has the requested inverse-log probability bound eventually at logarithmic
rank, unconditionally. The target passes direct Lean 4.34.0-rc2 checking
and its named `:olean` build without `sorry` or nonstandard axioms. This is
not an unconditional bound for the complete first-kick error: its other
field summands, the strict-reference covariance margin used elsewhere,
and stopped dynamics still require separate proofs.
