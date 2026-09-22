# Conditional-fiber fix progress

Date: 2026-09-21

## Verified joint raw/reference determinant ledger (2026-09-22)

- Added `InitializationDirectTaylorH10ActualCovarianceHighShellJointRawReference.lean`.
  It intersects the existing H10 actual/reference shell with an independent
  raw direct-Taylor determinant event and charges the raw complement explicitly.
- This closes the event-bookkeeping gap without identifying the raw and
  actual/reference determinants definitionally; the analytic raw-tail and
  reference-tail charges remain visible hypotheses.
- Direct checking and the targeted Lake build pass (`4476/4476`), with only
  pre-existing linter/info diagnostics.

## Verified reverse determinant transfer (2026-09-22)

- Added `InitializationActualTargetGramReverseDeterminantTransfer.lean` for
  the reusable reverse `2 x 2` stability lemma, transferring a raw
  direct-Taylor determinant lower bound to the literal actual target Gram.
- Added `InitializationDirectTaylorActualReferenceTransfer.lean`, which
  specializes this pathwise bridge to the source-map error and supplies an
  explicit operator-norm cap, yielding a deterministic raw-event threshold.
- Extended the H10 joint ledger with a raw-shell-first variant that retains
  the raw event while intersecting the high-source, strict-complement, and
  actual/reference determinant complements.  No definitional event equality
  is used.
- The three changed targets build together at `4480/4480`; only existing
  linter/info diagnostics remain.

## Verified transfer-margin and fixed-subspace projection interfaces (2026-09-22)

- Added nonnegativity and strict-threshold calibration lemmas for the capped
  raw-to-actual determinant loss in
  `InitializationDirectTaylorActualReferenceTransfer.lean`.
- Added `InitializationFixedSubspaceAllOuterWeightMatrixActionIndependence.lean`,
  transporting the existing componentwise tangential/normal independence back
  to the native Euclidean row-valued matrix actions.
- Direct checks pass; the targeted action-independence build passes (`4084/4084`)
  and the transfer target was rebuilt successfully.  No random projector or
  fifth-margin claim is introduced by these interfaces.

## Full-entry outer-row envelope (2026-09-22)

- Added `fullEntryEvent_decoded_outerWeight_row_sum_le` to
  `InitializationFullEntryEvent.lean`.
- It sums the existing coordinatewise outer-weight cap into the canonical row
  envelope `(r : ℝ) * W`, removing a repeated hand-supplied row-`\ell^1`
  premise from later first-kick covariance transport.
- Direct Lean verification is the next gate; the covariance specialization
  now specializes the preceding target-subspace covariance lower bound to the
  full-entry row cap, with all source and determinant assumptions still shown.
- The edited `InitializationFullEntryEvent.lean` and
  `InitializationPostKickStrictActualCovarianceTransport.lean` pass direct
  checks; their targeted builds pass (`3757/3757` and `4206/4206`).

## Verified strict-reference candidate Gram measurability repair (2026-09-22)

- Repaired the finite-dimensional adjoint-coordinate continuity proof in
  `InitializationPostKickStrictReferenceCandidateTargetGramMeasurability.lean`.
  The proof now expands the `PiLp` inner product into a finite coordinate sum,
  and the initialized event uses explicit finite-dimension arguments.
- Direct checking and the targeted Lake build pass (`3964/3964`); the only
  output is a pre-existing unused-variable warning in an imported module.

## Full-entry strict-reference tail wrapper (2026-09-22)

- Added a wrapper in `InitializationPostKickStrictReferenceConditionFullEntryTailBounds.lean`
  deriving the high-field norm bound directly from the full-source and strict-
  complement tail exclusions.
- The original constructor remains unchanged; the new variant removes only a
  duplicated premise and keeps both tail events explicit.
- Direct checking and the targeted Lake build pass (`4220/4220`); only a
  pre-existing unused-variable warning in an imported module was emitted.

## Verified covariance-Hoeffding timeout repair (2026-09-22)

- Repaired the deterministic `isDefEq` timeout in
  `InitializationFrozenHiddenTaylorFiberCovarianceHoeffding.lean` by unfolding
  the local row-feature wrapper explicitly before the continuity conversion.
- Direct Lean 4.34.0-rc2 checking passes, and the changed-file Lake build passes
  (`4106/4106`); only pre-existing linter/info messages were emitted.
- This removes the reported kernel-timeout blocker without changing the
  covariance statement or hiding any analytic hypothesis.

## Verified eventual stopped-horizon parameter adapter (2026-09-22)

- Extended `InitializationStoppedDynamicsCalibrationLedger.lean` with
  `eventually_highProbability_initializedMMNN_selectedLogarithmicHorizon_of_selectedStoppedParameters`.
  For the manuscript's explicit choices of `etaInfinity`, `nmu`, and
  `logarithmicTailTolerance`, the existing horizon asymptotics now discharge
  the scalar stopped-region horizon budget eventually.  The stopped-region
  certificate and its entry-energy cap remain explicit; no trajectory
  containment or analytic probability claim is hidden.
- Direct Lean 4.34.0-rc2 checking and the targeted build pass (`3912/3912`);
  only pre-existing tactic/info messages were emitted.

## Verified umbrella API integration (2026-09-22)

- Exported the new common-energy, fixed-minor, entry-tail certificate, and
  entry-tail probability modules through `MMNNTrain.lean`.
- The edited umbrella file passes direct Lean 4.34.0-rc2 verification; no
  project-wide build was run.

## Verified frequency-unit common-energy tail closure (2026-09-22)

- Added `InitializationCompactifiedChordCommonEnergyFrequencyUnitTailConcrete.lean`.
  Its frequency-unit score-energy theorem instantiates the literal
  compactified-chord output-bias/amplitude/residual upper tail, removing the
  abstract common-energy upper-tail premise. The fibrewise lower-tail and
  volume-atlas calibration remain explicit analytic inputs.
- Direct checking and the targeted Lean 4.34.0-rc2 build pass (`4111/4111`;
  warnings only).

## Verified initialized entry-tail probability splice (2026-09-22)

- Added `InitializationPostKickStrictReferenceHilbertDeterminantHighShellEntryTailProbability.lean`.
  `exists_etaInfinity_initializedMMNNEntryTailCertificate_and_paperFirstHitting`
  composes the existential initialized entry-tail certificate with the generic
  paper-horizon probability theorem. It adds no analytic assumptions and does
  not weaken the certificate boundary.
- Direct checking and the targeted Lean 4.34.0-rc2 build pass (`4588/4588`;
  warnings/info only).

## Verified common-section atlas tail bridge (2026-09-22)

- Added `InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionVolumeAtlasTail.lean`.
  Its two lemmas turn the existing common-section volume-atlas box estimate
  into a finite-row score-energy tail, with the complement of the conditioning
  event charged explicitly. The common-energy probability itself remains an
  analytic input.
- Direct checking and the targeted Lean 4.34.0-rc2 build pass (`4051/4051`;
  warnings only).

## Verified fixed reference-cosine minor tail bridge (2026-09-22)

- Added `InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorFixedTailEnergy.lean`.
  `measure_compactifiedEnergy_referenceCosineFixedMinorTail` composes the
  prescribed injective five-row determinant tail with the measurable adaptive
  event and conditional-energy estimate, retaining the exact bias, covariance,
  envelope, and Gaussian charges.
- Direct checking and the targeted Lean 4.34.0-rc2 build pass (`4114/4114`;
  existing warnings/info only).

## Verified initialized entry/tail certificate wrapper (2026-09-22)

- Added `InitializationPostKickStrictReferenceHilbertDeterminantHighShellEntryTailCanonical.lean`.
  The new wrapper selects `etaInfinity` from the strict-reference ball PL
  coefficient, derives the positive full-entry energy cap, and packages the
  synchronized high-shell event as `InitializedMMNNEntryTailCertificate`.
  Probability, margin, transport, candidate-ball, and other analytic inputs
  remain explicit.
- Direct checking and the targeted Lean 4.34.0-rc2 build pass (`4587/4587`;
  warnings only).

## Verified explicit-threshold canonical step selector (2026-09-22)

- Added a strict-reference canonical stopped-radius selector that accepts the
  concrete threshold `exp(1/2) * epsilon ≤ 2 * E` and derives the logarithmic
  budget internally.  This removes another scalar bookkeeping premise while
  preserving the first-kick, PL, transport, and curvature interfaces.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `4455/4455` jobs, with warnings only.

## Verified explicit positive stopped-radius bridge (2026-09-22)

- Added `paperStoppedRadius_pos_of_exp_half_mul_epsilon_le`, deriving strict
  radius positivity from the same explicit threshold comparison used for the
  logarithmic budget.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `3035/3035` jobs.

## Verified explicit logarithmic budget bridge (2026-09-22)

- Added `logarithmic_budget_of_exp_half_mul_epsilon_le` to
  `CandidateRadiusBudget.lean`.  A concrete inequality
  `exp(1/2) * epsilon ≤ 2 * E` now discharges the manuscript's
  `1/2 ≤ log (2 * E / epsilon)` premise by the standard monotonicity lemma.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `3035/3035` jobs.

## Verified concrete post-entry rate sandwich (2026-09-22)

- Added `eventually_learningRate_postEntry_bounds_parameters`, combining the
  explicit-rate comparison with the standard schedule lemma.  For positive
  rank, expansion, and step exponent, every post-entry update eventually lies
  strictly between `etaInfinity` and `2 * etaInfinity` for all positive
  iteration indices.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `3033/3033` jobs.

## Verified positive-parameter step selector (2026-09-22)

- Added a strict-reference step-selector wrapper that derives the first-kick
  positivity from `0 < n`, `0 < r`, and `0 < expansion` via the existing
  `etaKick_pos` theorem.  The rate, tangent-margin, and curvature controls
  remain exactly the generic selector's explicit conclusions.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `4455/4455` jobs, with warnings only.

## Replayed six reported CI targets (2026-09-22)

- Rechecked the previously reported hosted failures
  `ConditionalKernelTailIntegrationOnEvent`,
  `InitializationActualCompressionSpectralCutoff`,
  `InitializationSourceOutputSecondMoment`, `ParametricL2Icc`,
  `InitializationFullEntryTailRate`, and `PositiveRidgeLowFilter`.
- Each targeted Lean 4.34.0-rc2 Lake build completed successfully (2946,
  3794, 3874, 3261, 3879, and 3473 replayed jobs respectively); only
  pre-existing linter/info diagnostics remain.  These results are local
  replays, not a replacement for a fresh hosted CI run.

## Verified compactified common-energy upper-tail closure (2026-09-22)

- Added `InitializationReferenceCosineCommonEnergyScoreTailConcrete.lean`.
  It specializes the reference-cosine row-combination score tail to the
  literal compactified-chord/output-bias upper-energy estimate, removing the
  separate common-energy charge premise while retaining the genuine
  fifth-singular-value and fibrewise lower-tail inputs.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `4137/4137` jobs.

## Verified eventual concrete schedule comparison (2026-09-22)

- Added `eventually_etaInfinity_lt_etaKick` to `ScheduleParameters.lean`.
  For fixed positive rank, expansion, and step exponent, it derives the
  eventual positivity and strict comparison of the explicit rates from
  `log n ^ stepExponent → ∞`; the proof uses Mathlib's standard asymptotic
  power/logarithm lemmas rather than an opaque schedule hypothesis.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `3033/3033` jobs.

## Eliminated frozen-covariance measurability timeout (2026-09-22)

- Simplified the row-local frozen cosine-feature measurability proof in
  `InitializationFrozenHiddenTaylorFiberCovarianceHoeffding.lean`: the
  existing continuity composition is now used directly, avoiding an
  expensive explicit definitional `change` and `convert`.
- The theorem now compiles with a 10,000-heartbeat local budget instead of
  the previous 800,000-heartbeat escape hatch.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted Lake build complete at `4106/4106` jobs, with only existing
  linter/info diagnostics.

## Verified positive-energy scalar closure (2026-09-22)

- Added `fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos`.
  It derives strict positivity of the canonical full-entry energy cap from a
  nonzero positive-frequency coefficient, positive centered target energy, and
  nonnegative entry envelopes.
- The selected deterministic and probability hitting wrappers now consume
  `0 < target.centeredTargetL2Energy` directly instead of a separate opaque
  `0 < fullEntryPostEntryEnergyCap` premise.
- Changed-file verification passes under Lean 4.34.0-rc2: the energy module
  builds at `3823/3823`, and the canonical hitting target at `4584/4584`.

## Rechecked stale CI blocker targets (2026-09-22)

- Replayed the previously reported syntax/private-constant/heartbeat targets:
  `InitializationSourceOutputFiniteRankTrace`,
  `InitializationSourceHilbertBasisMeasurability`,
  `InitializationFrozenHiddenTaylorFiberCovarianceHoeffding`, and
  `InitializationFullEntryGaussianBudgetCalibration`.
- The scoped Lean 4.34.0-rc2 replay completed successfully at `4166/4166`
  jobs.  Only existing linter/info diagnostics remain; these hosted failures
  are stale relative to the current local interfaces.

## Verified probability-to-hitting step-selection bridge (2026-09-22)

- Added
  `exists_etaInfinity_measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent_of_canonicalStepControls`.
- Given the synchronized high-shell event lower bound, it selects a positive
  post-entry step internally and transfers the `1 - failure` event mass to the
  initialized first-hitting event.  The first-kick, determinant-margin,
  transport, and PL-scale inequalities remain explicit analytic inputs.
- Changed-file verification passes under Lean 4.34.0-rc2: direct checking and
  the targeted build complete at `4585/4585` jobs, with warnings/info only.

## Verified canonical hitting step-selection bridge (2026-09-22)

- Generalized `exists_etaInfinity_initializationPostKickStrictReferenceHighShell_canonicalStepControls`
  to an arbitrary outer cap `W`, so it matches the actual canonical event
  rather than one fixed quantile.
- Added
  `initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_canonicalHitting_of_canonicalStepControls`.
  It selects a positive post-entry step and derives the rate, step-margin, and
  curvature-stability controls before invoking the existing finite-horizon
  hitting theorem.  First-kick curvature, determinant margin, PL scale,
  transport, and high-shell membership remain explicit analytic inputs.
- Changed-file verification passes under Lean 4.34.0-rc2: the selector module
  builds at `4455/4455`, and the canonical hitting module builds at
  `4584/4584`; only pre-existing linter/info diagnostics remain.

## Verified canonical stopped-radius step selector (2026-09-22)

- Added `exists_etaInfinity_initializationPostKickStrictReferenceHighShell_canonicalStepControls`
  to `InitializationPostKickStrictReferenceDeterminantHighShellTail.lean`.
- It specializes the generic positive-step selector to the manuscript's
  `paperStoppedRadius`, including the tangent-displacement, learning-rate,
  and uniform-curvature inequalities.  The first-kick, determinant-margin,
  transport, and stopped-trajectory hypotheses remain explicit rather than
  being smuggled into the scalar selector.
- The edited module passes direct Lean checking and the targeted
  `lake build MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellTail`
  (`4455/4455` jobs).  Only the existing unused-parameter linter warning for
  the explicit epsilon-positivity input remains.

## Verified row-floor/charge synchronization (2026-09-22)

- Added `exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal_with_sigma` to the synchronized probability module.  It pairs the positive diagonal determinant floor with an explicit positive
  `sigma := sqrt(((d / 2500)^5) / 1875) / 2`, proving the exact
  `sigma^2 ≤ (d / 2500)^5 / 1875` relation required by the high-shell theorem.
- Added `exists_pos_eventually_diagonalCanonicalFailureCharge_le_q_and_row_event`, which selects one fixed determinant floor and small-ball scale for both the measurable row event and the eventual eight-component charge bound.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability.lean` and
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability` (`4665/4665` jobs).
- This closes the row-floor/σ scalar handoff only; the mesh-to-shell parameter schedule, determinant-margin/PL calibration, candidate-ball transport, and unconditional stopped-GD certificate remain explicit.

## Verified mesh-budget width control (2026-09-22)

- Added `diagonalGaussianChord_mesh_delta_le_of_profile_budget` to
  `InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailEventually.lean`.
- It uses only positivity of the profile's `2 * delta / 9` term and of the
  compactified mesh excess to derive
  `delta ≤ 9 * rho / (2 * C^2)` from the returned mesh budget, where `C` is
  the centered-target envelope.
- This exposes the strict-complement width control without changing the
  existing eventual-selector API or duplicating its construction.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailEventually.lean` and
  `lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailEventually`
  (`4232/4232` jobs).

## Verified strict-complement width selector (2026-09-22)

- Added `eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration_with_delta_le_q_div_sixty_four`.
- It chooses the existing diagonal mesh data with budget `q * C^2 / 288` and
  uses the new budget inequality to obtain `delta ≤ q / 64`, while retaining
  the rank admissibility, mesh, and hidden-energy failure bounds.
- This is the exact width-side scalar needed to make the canonical complement
  contribution `2 * delta` fit below `q / 16`; it does not assert the stopped
  trajectory or unconditional main theorem.
- Changed-file verification passes under Lean 4.34.0-rc2 with direct Lean and
  `lake build MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMeshTailEventually`
  (`4232/4232` jobs).

## Verified determinant-component mesh splice (2026-09-22)

- Added `eventually_diagonalMesh_hiddenEnergyDeterminant_component_lt_q_div_eight` to the synchronized high-shell probability module.
- It invokes the `q/8` mesh selector, rewrites the hidden-energy ledger with
  `initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget`,
  and exports the exact determinant component appearing in the canonical
  eight-slot charge, together with the mesh budget and `delta ≤ q/64`.
- Changed-file verification passes under Lean 4.34.0-rc2; the targeted build
  completes successfully at `4665/4665` jobs.

## Verified determinant/complement mesh synchronization (2026-09-22)

- Added `eventually_diagonalMesh_determinant_and_complement_components_lt_q_div_eight`.
- It reuses the common mesh-selected data and combines the determinant ledger
  with the inverse-log tail, proving both scalar components are below `q/8`
  while retaining the same `δ ≤ q/64` choice.
- Changed-file verification passes under Lean 4.34.0-rc2; the targeted build
  remains green at `4665/4665` jobs.

## Verified row/determinant/complement synchronization (2026-09-22)

- Added `exists_pos_eventually_diagonalRowDeterminantComplementComponents_lt_q_div_eight`.
- It combines the measurable row-Gram event, the determinant component, and
  the strict-complement component at the common shifted width `t + 2`, with a
  single positive determinant floor and compatible `σ`.
- Changed-file verification passes under Lean 4.34.0-rc2; the targeted build
  completes at `4665/4665` jobs.

## Verified mesh-selected canonical charge (2026-09-22)

- Added `exists_pos_eventually_diagonalCanonicalFailureCharge_le_q_of_mesh_components`.
- It combines the synchronized row/determinant/complement package with the
  constructive source exponent, the width-aware entry radius, and the shared
  full-entry/small-ball/amplitude quantiles.  The result is an eventual
  canonical eight-component failure charge `≤ q` for the actual mesh-selected
  parameters, not only for a separately fixed diagonal schedule.
- The measurable row event and compatible positive `σ` remain in the output;
  stopped-ball transport and the unconditional main theorem remain explicit.
- Changed-file verification passes under Lean 4.34.0-rc2; targeted build:
  `4665/4665` jobs.

## Verified strict-complement scale exponent (2026-09-22)

- Added `initializationStrictComplementScaleExponent` and
  `initializationStrictComplementScale_le_logPower`.
- The exponent is constructed from the actual tolerance plus the
  square-root rank/degree term, and the proof derives the exact `hscale`
  inequality by the standard logarithmic-power comparison.
- Changed-file verification passes under Lean 4.34.0-rc2; targeted build:
  `4665/4665` jobs.

## Verified probability-level mesh bridge (2026-09-22)

- Added `exists_pos_eventually_measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_one_sub_q_of_mesh_components`.
- The theorem combines the shifted mesh data, the measurable trigonometric-five
  row event, the width-aware source exponent, and the constructive
  strict-complement scale exponent to obtain an eventual lower bound
  `1 - q` for the actual high-shell good-event probability.
- The proof keeps the target-energy assumption and all scalar calibration
  conditions explicit; it does not claim stopped-trajectory closure or the
  unconditional first-hitting theorem.
- Changed-file verification passes under Lean 4.34.0-rc2; direct Lean check
  and targeted build both complete successfully (`4665/4665` jobs).

## Rechecked former CI failure targets (2026-09-22)

- The six targets named in the earlier hosted failure were replayed locally:
  `InitializationActualCompressionSpectralCutoff`,
  `InitializationSourceOutputSecondMoment`, `ParametricL2Icc`,
  `InitializationFullEntryTailRate`, `PositiveRidgeLowFilter`, and
  `ConditionalKernelTailIntegrationOnEvent`.
- The scoped Lean 4.34.0-rc2 build completed successfully (`3939/3939`
  jobs); only pre-existing linter/info messages remain.  No project-wide
  rebuild was used.

## Latest verified dependency-tail checkpoint (2026-09-22)

- Repaired and directly verified the tensor-moment bridge in
  `InitializationUniformSineFeatureTensorMoment.lean`, including explicit
  finite-measure instances, bounded product integrability, Fubini
  factorization, factorial-series normalization, and the square-integrability
  consequences.
- Repaired and directly verified `InitializationUniformSineFeatureTensorCoordinate.lean`
  and `InitializationUniformSineFeatureCompactMomentTransport.lean`.
- Repaired and directly verified
  `InitializationUniformSineFeatureTrigonometricFiveDensity.lean`, including
  its finite envelope, compact transport, and five-test orthogonality route.
- The dependency replay reached **4266/4268** successfully.  The current
  next failing target is
  `InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitStrict`;
  its remaining issues are a missing/nonnegative kernel lemma, a finite-sum
  commutation identity, and the final matrix quadratic-form transport.
- Those strict-limit and tail-wrapper gaps are now repaired.  The complete
  targeted replay reaches **4268/4268** successfully, including
  `InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitStrict`
  and `InitializationTrigonometricFiveDiagonalTailEventually`.
- Changed-file verification used only `lake env lean` for the four edited
  modules above plus the targeted dependency replay; no project-wide build was
  run.  No `sorry` was introduced in these repaired modules.

## Latest verified scalar-ledger checkpoint (2026-09-22)

- Added
  `eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_q_diagonal`
  to `InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability.lean`.
  It assembles the eight canonical failure slots on the diagonal schedule
  `n = r = 2 + t`: shared full-entry, amplitude, and small-ball quantiles;
  the width-aware entry radius with the constructive source exponent; the
  inverse-log strict-complement budget; and the diagonal determinant ledger.
- The theorem proves an eventual total charge `≤ q`; it does not assert the
  corresponding stopped-trajectory event or promote the conditional shell
  interface to the unconditional main theorem.
- Changed-file verification passes with:
  `lake env lean MMNNTrain/InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability.lean`
  under Lean 4.34.0-rc2 (pre-existing linter warning only).

## Latest verified row-event splice (2026-09-22)

- Added
  `exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal`.
  It specializes the existing diagonal trigonometric-five determinant tail to
  the shifted width `t + 2` and supplies a positive determinant floor whose
  measurable row-Gram failure event is eventually at most `q / 8`.
- The row-event theorem and the scalar-ledger theorem are both covered by the
  changed-file Lean check above; no project-wide verification was run.

## Latest verified margin calibration (2026-09-22)

- Added
  `exists_pos_expansion_initializationPostKickReferenceDeterminantMargin_pos`
  to `InitializationPostKickStrictReferenceDeterminantEntry.lean`. It chooses
  an explicit sufficiently small positive expansion and proves the strict
  determinant margin positive from positive centered target energy and
  nonnegative envelope/radius inputs.
- The edited module passes:
  `lake env lean MMNNTrain/InitializationPostKickStrictReferenceDeterminantEntry.lean`
  under Lean 4.34.0-rc2; only pre-existing linter warnings remain.

## Completed in this fix

- Repaired the finite-source Gram-ridge measurability bridge in
  `MMNNTrain.FiniteSourceRidgeQuadraticMeasurability`: the matrix inverse and
  source action are now handled by finite-coordinate `mulVec` measurability,
  and the covariance energy is identified with the corrected Gram-shift
  quadratic form.
- Repaired the literal frozen-high candidate consumer, including its local
  finite-measure/separable-`L²` instances and the previously underconstrained
  strict-cutoff parameter.  Checkpoint commit: `e11bbb0`.
- Verified the edited slice under Lean 4.34.0-rc2 with
  `lake env lean MMNNTrain/FiniteSourceRidgeQuadraticMeasurability.lean` and
  `lake build MMNNTrain.InitializationPostKickStrictReferenceCandidateProjectedEnergyGlobalTail`.

- Moved the strict-complement covariance-resolvent fiber Chernoff and trace
  bounds out of the deterministic spectral module.
- Added a standalone measurable preimage transport lemma for the exposed
  environment/high conditional kernel.
- Verified the fiber module with Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationActualStrictComplementCovarianceResolventFiber`.
- Repaired and verified the two immediate consumers:
  `MMNNTrain.InitializationActualStrictComplementRidgeEnergyGlobalTail` and
  `MMNNTrain.InitializationPostKickStrictReferenceCandidateProjectedEnergyTail`.

## Boundary

The fix removes the deterministic `whnf` timeout and proves the conditional
fiber transport.  It does not close the remaining analytic shell/event tail,
the common ridge comparison, or the final stopped-dynamics theorem.  Those
interfaces remain explicit rather than being promoted to an unconditional
main theorem.

## Frozen-covariance Hoeffding timeout fix

- Reworked `measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2`
  in `MMNNTrain/InitializationFrozenHiddenTaylorFiberCovarianceHoeffding.lean`
  to expose the continuous composition explicitly, avoiding the previous
  proof-shape conversion that timed out in `whnf`/`isDefEq`.
- Scoped `maxHeartbeats 800000` to this single theorem because its existing
  finite-dimensional `L²` continuity dependency is expensive to elaborate.
- Verified the complete edited module with:

  `lake env lean MMNNTrain/InitializationFrozenHiddenTaylorFiberCovarianceHoeffding.lean`

  under Lean 4.34.0-rc2; it completed successfully.  No project-wide build
  was run, and no unrelated worktree files were staged.

## Canonical half-ridge ledger bridge

- Repaired the Lean 4.34rc2 namespace declarations and explicit half-ridge
  parameter in `InitializationPostKickStrictReferenceRationalFilterEntry`.
  Its initialized-run entry certificate now unfolds the concrete loss and
  gradient traces explicitly, so the population-gradient PL inequality has
  the exact certificate type.
- Added and verified the canonical half-ridge parametrix module
  `InitializationPostKickStrictReferenceCanonicalRidgeBudget`.  The proof now
  uses the half-ridge low filter consistently and supplies the finite-dimensional
  norm/algebra steps without hidden scalar inference.
- Added `InitializationPostKickStrictReferenceComplementEnergyTail`, which
  reduces the literal residual's half-ridge ledger to the target, frozen
  complement, strict-high, map-error, and correction components and transports
  the frozen-complement Chernoff tail under the installed candidate condition.
- Added the small conditional-kernel pair-event adapter
  `InitializationAnchorConditionalKernelTailTransport`.
- Verified the edited dependency slice with:

  `lake build MMNNTrain.InitializationPostKickStrictReferenceRationalFilterEntry`

  `lake build MMNNTrain.InitializationPostKickStrictReferenceCanonicalRidgeBudget`

  `lake build MMNNTrain.InitializationPostKickStrictReferenceComplementEnergyTail`

  All three builds completed successfully under Lean 4.34.0-rc2.  The
  probabilistic target/strict-high/map-error tails and stopped-dynamics
  hypotheses remain explicit inputs; this milestone does not claim the main
  theorem unconditionally.

## Entry-rate and adaptive-error follow-up

- Repaired the ENNReal finite-addition compatibility in
  `InitializationPostKickStrictReferenceGoodEventRate`; its logarithmic good
  event lower bound now builds under Lean 4.34rc2.
- Added and verified
  `InitializationPostKickStrictReferenceComplementErrorBound`, which applies
  the existing Hilbert--Schmidt comparison directly to the literal strict
  complement and exposes the scalar error bound consumed by the half-ridge
  ledger.  This is deterministic and conditional on the installed candidate
  reference; it does not assert the missing candidate event probability.
- Verification commands:

  `lake build MMNNTrain.InitializationPostKickStrictReferenceGoodEventRate`

  `lake build MMNNTrain.InitializationPostKickStrictReferenceComplementErrorBound`

  Both completed successfully under Lean 4.34.0-rc2.

## Compact five-row reference margin

- Repaired the literal selected five-row reference-cosine minor's explicit
  finite-coordinate APIs and its exact row-map identity in
  `InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor`.
- Added continuity of the compactified minor and its Gram determinant, plus
  the determinant-to-fifth-singular-value quantitative bridge.
- Added the compactness splice
  `exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMargin`:
  a compact environment set with a pointwise positive selected determinant now
  yields one uniform positive fifth-singular-value floor.
- Verified the chain with:

  `lake build MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorCompactMargin`

  under Lean 4.34.0-rc2.  The compact witness and its probability charge are
  still explicit hypotheses; this is not an unconditional determinant tail.

## Adaptive five-row compact tail splice

- Added the measurable finite-selector event for an adaptive five-row minor,
  the fibrewise selected-minor small-ball transport, and the output-bias/
  compactified coefficient-energy reductions.
- Added the compact adaptive-tail wrapper, which cleanly leaves only the
  complement of the compact positive-minor witness as an explicit probability
  term.
- Repaired the supporting compactified minor measurability and common-event
  APIs with explicit dimension parameters.
- Verified the full edited chain with:

  `lake build MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveCompactTail`

  under Lean 4.34.0-rc2.  This is still conditional on a charged compact
  witness; no unconditional analytic determinant tail is being asserted.

## Compact witness regularization

- Added `CompactEventRegularization`, an inner-regularity bridge from a
  measurable finite-measure adaptive-minor event to a compact subset with an
  explicit complement-loss budget.
- Added `AdaptiveCompactEventTail`, which applies that bridge to the literal
  adaptive five-row determinant event and records the remaining witness
  complement exactly.
- Verified with:

  `lake build MMNNTrain.AdaptiveCompactEventTail`

  under Lean 4.34.0-rc2.  The measurable witness and its quantitative mass
  remain analytic inputs; no unconditional probability estimate is asserted.

## Verification policy

Only the changed/dependency slices above were built.  No project-wide build
was run.  The worktree remains mixed; only the files belonging to this
milestone should be staged.

## Anchor determinant tail transport

- Added the measurable reassembly and conditional-population bridge for the
  literal anchor Gram, including the exact centered remainder identity.
- Added the determinant-stability and conditional complementary-row Hoeffding
  transport, ending in
  `measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_anchor_det_lower`.
- The endpoint transports a measurable conditional anchor determinant floor to
  the adaptive five-row minor event and retains the explicit complementary-row
  failure charge.  It does not manufacture the missing anchor-floor event or
  its width-uniform probability.
- Re-verified the complete dependency slice with:

  `lake build MMNNTrain.InitializationReferenceCosineAnchorDeterminantAdaptiveTail`

  under Lean 4.34.0-rc2; the build completed successfully (4121 cached jobs).

## Actual common-section atlas repair

- Repaired the finite-dimensional actual-score volume-atlas transfer in
  `InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall`.
- The fixes are purely proof-shape repairs: the correct three-point absolute
  value triangle, the orientation of ENNReal monotonicity, inferred event
  arguments, the `RealTrigPolynomial.eval` coercion, and explicit associative
  rearrangement of the final measure budget.
- Verified the edited dependency slice with:

  `lake build MMNNTrain.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall`

  under Lean 4.34.0-rc2; it completed successfully (4054 cached jobs).

## Anchor energy-band composition

- Repaired the block-family energy tail so the finite product charge is
  normalized from `∏ i, anchorFailure` to `anchorFailure ^ m`, and the final
  ENNReal budget is assembled with explicit associativity.
- Repaired the direct anchor-column common-energy route by making the necessary
  calibration interface explicit:
  `energyCeiling = amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius)^2`.
  This is a parameter-selection equality, not an hidden analytic estimate.
- The two endpoints now pass targeted Lean 4.34rc2 builds:

  `lake build MMNNTrain.InitializationReferenceCosineAnchorBlockFamilyEnergyTail`

  `lake build MMNNTrain.InitializationReferenceCosineAnchorDirectCommonEnergyBand`

  The builds completed successfully (4183 and 4180 cached jobs respectively).

## Frozen covariance Hoeffding timeout repair

- Repaired the declaration-scoped heartbeat option in
  `InitializationFrozenHiddenTaylorFiberCovarianceHoeffding`; the option now
  applies directly to the theorem instead of being separated from it by its
  documentation comment.
- Replaced the expensive direct continuity composition with the established
  `have hcont := ...; convert hcont using 1` proof shape used by the neighboring
  conditional-law module.
- Verified only the edited dependency slice with:

  `lake build MMNNTrain.InitializationFrozenHiddenTaylorFiberCovarianceHoeffding`

  under Lean 4.34.0-rc2; it completed successfully (4106 jobs).  This repairs
  the reported deterministic `whnf` timeout, while the analytic covariance
  identification and width-uniform margin remain separate obligations.

## CI runner disk reclamation

- The hosted CI run reached 4,634 successful Lean targets and then stopped with
  `no space left on device` while compiling
  `InitializationFullEntryGaussianBudgetCalibration`; this was an environment
  capacity failure, not a theorem error.
- Added a workflow preflight that removes only unused hosted-runner SDKs
  (Android, .NET, GHC) and cleans the apt cache before Lean setup.  The Lean
  toolchain and Mathlib cache are preserved.
- Reclaimed the local generated `.lake/build` cache with `lake clean`; source
  files, dependency packages, and the shared 4.35 toolchain were retained.

## Mixed reference-cosine witness

- Added the explicit width-five mixed sine/cosine witness in
  `InitializationReferenceCosineMixedWitness`, including its centered hidden
  curve, degree-one Taylor identity, coefficient factorization, finite
  determinant witness, and positive-measure support interfaces.
- Added the padded `5 + m` by `1 + s` witness in
  `InitializationReferenceCosineMixedWidthWitness`, with active-row
  reassembly, zero padded columns, anchor-column transport, and the compact
  common-energy-band interface.
- Repaired the centered-curve algebra, derivative composition, Taylor
  simplification, matrix scalar application, support interval proofs, and
  compactified-chord argument shapes.  The padded energy-band statement now
  retains the covariance, envelope, and small-scale charges supplied by the
  underlying theorem; it does not claim a width-uniform tail.
- Verified only the changed witness slices with:

  `lake build MMNNTrain.InitializationReferenceCosineMixedWitness`

  `lake build MMNNTrain.InitializationReferenceCosineMixedWidthWitness`

  under Lean 4.34.0-rc2; both completed successfully (4132 and 4158 jobs).
  The final analytic globalization and uniform probability estimate remain
  open interfaces rather than being hidden behind an unconditional claim.

## Cutoff-tail deterministic handoff

- Verified `InitializationActualCompressionCutoffNesting`, which identifies
  the strict-high projector as a deterministic function of the lower-cutoff
  amplitude and expresses the cutoff band as its complementary component.
- Verified `InitializationActualCompressionCutoffBandSourceBound`, which
  bounds the actual source field on that band by `(rho + tau) * ‖Q_a ξ‖`.
- Targeted Lean 4.34.0-rc2 builds completed successfully (3795 and 3800
  jobs).  These modules close only the deterministic half of the analytic
  tail; the fibrewise conditional Gaussian bound, integration charge, and
  stopped-dynamics ledger are still required.

## Conditional cutoff-band tail layer

- Verified the conditional cutoff-band law and conditional tail, the core
  fibre/global tails, the measurable squared-Hilbert--Schmidt event and its
  global tail, and the initial-bounds global tail.
- Verified the HSEvent bound, its Cauchy refinement, and the source-bound
  adapter.  The targeted Lean 4.34.0-rc2 slices completed successfully,
  including builds ranging from 3919 to 4148 jobs.
- These results provide the conditional Gaussian and finite-net charges for
  the cutoff band.  They still do not prove the common event needed to join
  the adaptive error, target-energy, ridge ledger, and stopped-GD conclusions.

## Strict-reference ledger adapter repair

- Repaired the final cached target in the strict-reference ledger slice,
  `InitializationPostKickStrictReferenceLedgerFullEntryBounds`.  Its component
  event is a left-associated intersection, so the membership proofs now unpack
  and rebuild that structure explicitly; the frozen-energy nonmembership is
  unfolded before deriving the strict inequality.
- Direct Lean checking passed, followed by:

  `lake build MMNNTrain.InitializationPostKickStrictReferenceLedgerFullEntryBounds`

  under Lean 4.34.0-rc2; the target built successfully after replaying the
  4335-job dependency slice.  This closes a deterministic ledger adapter only;
  it does not supply the remaining analytic common-event probability or
  stopped-dynamics globalization.

## Common-energy atlas chain

- Replayed and verified the actual common-section volume-atlas transfer:
  `lake build MMNNTrain.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall`
  completed successfully (4054 jobs).
- Verified the anchor block-family energy tail and the direct common-energy
  band endpoints:

  `lake build MMNNTrain.InitializationReferenceCosineAnchorBlockFamilyEnergyTail`

  `lake build MMNNTrain.InitializationReferenceCosineAnchorDirectCommonEnergyBand`

  Both completed successfully under Lean 4.34.0-rc2 (4183 and 4180 jobs).
- Repaired the final addition step in
  `InitializationCompactifiedChordCommonEnergyFrequencyUnitTail`: the two
  tail charges are now added with an explicit `convert ... using 1 <;> ac_rfl`,
  avoiding a heartbeat-heavy commutative simplification.  Direct Lean checking
  and the targeted build completed successfully (4087 jobs).
- This closes the deterministic/common-energy transport chain.  The fibrewise
  lower-tail hypothesis and the eventual stopped-dynamics globalization remain
  explicit inputs rather than silently discharged claims.

## Previously reported CI-target repair verification

- Rechecked the six targets that had failed in the earlier hosted CI report:
  `InitializationFullEntryTailRate`,
  `InitializationActualCompressionSpectralCutoff`,
  `InitializationSourceOutputSecondMoment`, `ParametricL2Icc`,
  `PositiveRidgeLowFilter`, and `ConditionalKernelTailIntegrationOnEvent`.
- Each scoped Lean 4.34.0-rc2 Lake build completed successfully (from 2946
  through 3879 replayed jobs); the earlier failures are no longer present in
  the current checkout.  These checks do not replace the remaining analytic
  common-event and stopped-dynamics obligations.

## Frozen Gaussian-chord five-test bridge

- Repaired `InitializationFrozenHiddenTaylorFiberGaussianChordActualComparison`:
  the factorial-Cauchy hidden remainder is transferred to the frozen chord
  energy and then to the literal Gaussian-chord kernel.  Its direct Lean
  check and scoped Lake build both pass under Lean 4.34.0-rc2 (4142 jobs).
- Repaired `InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean`:
  the normalized product-row identity now uses the product-measure
  coordinate-integral theorem, the L² phase representatives are measurable,
  and the quadratic polarization is normalized entry-by-entry.  Its direct
  Lean check and scoped Lake build both pass under Lean 4.34.0-rc2 (4127
  jobs).
- The two targets close the literal five-test population-center handoff.  The
  reference-tail parameter calibration, compact fifth-margin transport, and
  stopped-dynamics/ridge analytic closure remain open; these are not hidden
  behind an unconditional theorem.

## Frozen-kernel reference bridge

- Repaired and verified `InitializationFrozenHiddenTaylorFiberGaussianChordReferenceBridge`.
  The normalized five-test reference entries are converted to the iterated
  source integrals with the existing Fubini theorem, so the explicit uniform
  frozen-kernel comparison now yields the sine and cosine population-mean
  bounds with factor `4 * epsilon`.
- Direct Lean checking and the scoped Lake build completed successfully under
  Lean 4.34.0-rc2 (4144 jobs).  The uniform comparison hypothesis is still an
  explicit input; the subsequent reference-tail event and compact determinant
  calibration remain separate obligations.

## Simultaneous frozen covariance good event

- Repaired the finite sine--cosine covariance good-event decoder.  The
  initialized matrix measurability maps now use an explicit measurable
  composition, the union-bound charge is parenthesized in `ENNReal`, and the
  reassembled sample identity is used when decoding fibre entries.
- The direct Lean check and scoped Lake build pass under Lean 4.34.0-rc2
  (4192 jobs; warnings only).  This verifies the finite-test empirical-to-
  fibre-mean event and its measure charge; it does not prove the compact
  fifth-margin or the stopped-dynamics/ridge continuation.

## Frozen Gaussian-chord reference tail

- Repaired `InitializationFrozenHiddenTaylorFiberGaussianChordReferenceTail`.
  The Taylor-error limit now uses explicit constant multiplication, the
  deterministic mesh budget is positivity-safe for the charged cutoff, and
  the finite covariance bridge unfolds the fixed five-test family explicitly.
  The compactified tail measure is converted from subtype sums to Finset sums
  with the existing `Finset.sum_subtype` theorem.
- Direct Lean checking and the scoped Lake build pass under Lean 4.34.0-rc2
  (4255 jobs).  This verifies the deterministic reference-tail transfer and
  its calibrated ENNReal ledger interface; it still does not choose the
  manuscript's asymptotic failure budget or establish the compact determinant
  margin.

## Frozen five-test determinant handoff

- Repaired `InitializationFrozenHiddenTaylorFiberGaussianChordReferenceDeterminant`.
  The determinant-stability bridge now propagates the nonnegativity of the
  deviation and mesh tolerance required by the reference-tail finite-matrix
  bounds, and applies one common positive entrywise radius to the sine and
  cosine covariance matrices.
- Direct Lean checking and the scoped Lake build pass under Lean 4.34.0-rc2
  (4256 jobs).  This closes the fixed-test finite-dimensional determinant
  handoff only; compact chart calibration, parameter probability, and the
  stopped-dynamics/ridge analytic continuation remain open.

## Compactified reference-cosine margin

- Added the verified compactified-chord small-ball specialization, endpoint
  margin, and joint compact-chart margin for the selected five-row reference
  cosine minor.  The endpoint and environment parameters are assembled into
  one compact continuity argument, with the determinant floor kept explicit
  as an environmental hypothesis.
- Direct Lean checks pass for the new modules, and the scoped Lake build of
  `InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorJointMargin`
  passes under Lean 4.34.0-rc2 (4095 jobs).  This closes the deterministic
  compactness bridge; it does not supply the missing pointwise determinant
  positivity, its probability estimate, or the stopped-dynamics continuation.

## Anchor determinant conditional tail transport

- Added the verified complementary-row integrability, positive-semidefinite
  population, quadratic-margin, and determinant-tail dependency chain for the
  literal reference-cosine anchor Gram.  The initialization-law transport now
  exposes the determinant-floor event, its measurable complement charge, and
  the explicit Hoeffding term.
- Direct Lean checks pass for the added dependency slice, and the scoped Lake
  build of `InitializationReferenceCosineAnchorDeterminantTailTransport`
  passes under Lean 4.34.0-rc2 (4112 jobs).  The determinant floor and its
  probability estimate remain explicit inputs; this milestone does not claim
  the missing analytic anchor positivity or stopped-dynamics conclusion.

## Cauchy actual-reference determinant ledger

- Rechecked the actual-reference determinant event and its probability ledger,
  including the centered-target-energy specialization and the fully displayed
  Cauchy/actual-reference failure charge.
- Direct Lean checks pass for
  `InitializationCauchyActualReferenceDeterminantEvent`,
  `InitializationCauchyActualReferenceDeterminantProbability`,
  `InitializationCauchyPositiveReferenceDeterminantProbability`, and
  `InitializationCauchyPositiveReferenceDeterminantExplicitProbability`.
  The scoped Lake build of the final target passes under Lean 4.34.0-rc2
  (4156 jobs).  This verifies the finite ledger composition; its row-energy
  certificate and reference-tail charges remain hypotheses of the theorem.

## Anchor determinant direct quadratic bridge

- Added the finite-column restriction and direct anchor-minor bridge.  An
  exposed anchor determinant and the trace ceiling now give the literal
  complementary-row Gram quadratic lower bound and determinant floor used by
  the anchor tail interface.
- Direct Lean checks pass for `FiniteGramColumnRestriction`,
  `InitializationReferenceCosineAnchorDirectMinor`, and
  `InitializationReferenceCosineAnchorDirectDeterminant`; the scoped Lake
  build of the final target passes under Lean 4.34.0-rc2 (4100 jobs).
  This is still conditional on the anchor determinant floor and does not
  discharge the analytic positivity or probability estimate.

## Independent anchor-block amplification

- Added and verified the disjoint-anchor block-family independence, direct
  anchor-tail adapter, two-block compact-tail composition, and finite product
  amplification.  The resulting adaptive five-row minor complement is bounded
  by the common environment complement plus the product of the conditional
  block charges.
- Direct Lean checks pass for all ten newly added dependency modules, and the
  scoped Lake build of
  `InitializationReferenceCosineAnchorBlockFamilyAdaptiveTail` passes under
  Lean 4.34.0-rc2 (4126 jobs).  This is the exact finite amplification
  endpoint; compact-event mass, width-uniform charge, and analytic stopped-
  dynamics inputs remain explicit.

## Compact anchor-fiber uniformization

- Added the continuity, support, conditional-witness, compact fiber-mass, and
  two-block tail layers for literal reference-cosine anchors.  A compact
  common environment with pointwise interior positive determinants now yields
  uniform determinant floors and positive anchor-law fiber masses, which feed
  the two-block adaptive-minor tail.
- Direct Lean checks pass for all 12 changed modules in this dependency slice,
  and the scoped Lake build of
  `InitializationReferenceCosineTwoCompactAnchorBlocksTail` passes under Lean
  4.34.0-rc2 (4140 jobs).  The compact set's initialization mass and a
  width-uniform quantitative charge are still not established.

## Anchor determinant energy-tail splice

- Added the compactified energy-tail adapter from an anchor determinant floor.
  The deterministic energy ledger now combines the adaptive five-row minor
  complement with the bias, envelope, covariance, and Gaussian small-ball
  charges without adding a redundant complementary-row tail.
- Direct Lean checks pass for the residual-amplitude upper-tail dependency and
  `InitializationReferenceCosineAnchorDeterminantEnergyTail`; the scoped Lake
  build of the final target passes under Lean 4.34.0-rc2 (4124 jobs).  The
  anchor margin event and all scalar budget hypotheses remain explicit.

## Anchor population energy-tail bridge

- Added the population-adaptive-margin specialization of the anchor tail and
  its compactified coefficient-energy transport.  The conditional population
  determinant floor now feeds the same explicit covariance, envelope, bias,
  and Gaussian small-ball ledger as the direct anchor route.
- Direct Lean checks and the scoped Lake build of
  `InitializationReferenceCosineAnchorPopulationEnergyTail` pass under Lean
  4.34.0-rc2 (4115 jobs).  The population determinant margin and its
  environment/event probability are still supplied as hypotheses.

## Direct anchor energy-tail bridge

- Added the direct anchor-margin transport through the adaptive five-row minor
  and compactified coefficient-energy ledger.  This route avoids an extra
  complementary-row concentration term when the literal anchor margin event
  is available.
- Direct Lean checks and the scoped Lake build of
  `InitializationReferenceCosineAnchorDirectEnergyTail` pass under Lean
  4.34.0-rc2 (4125 jobs).  The measurable anchor-margin event and its
  probability remain explicit inputs.

## Product-charge decay lemma

- Added the finite independent-amplification decay estimate used by the
  anchor-block route: a uniform one-block conditional failure charge produces
  the exact exponential/product decay after the selected number of disjoint
  blocks.
- Direct Lean checking and the scoped Lake build of
  `FiniteIndependentAmplificationDecay` pass under Lean 4.34.0-rc2 (2948
  jobs).  This is a standard finite probability lemma and introduces no new
  analytic assumption.

## Stopped-horizon asymptotic ledger

- Added the explicit horizon-budget asymptotics connecting the selected
  logarithmic exponents to the manuscript's fixed polynomial-in-log horizon.
  The existing exponent and horizon comparison lemmas are now exposed through
  one checked initialization-facing target.
- Direct Lean checking and the scoped Lake build of
  `InitializationHorizonBudgetAsymptotics` pass under Lean 4.34.0-rc2 (3885
  jobs).  This closes scalar horizon algebra only; it does not construct the
  common good event or prove its stopped-trajectory conditions.

## Selected stopped-horizon conclusion

- Added the eventual initialized stopped-region adapter.  Once a stopped
  region certificate supplies its probability and entry-energy cap, the
  selected logarithmic step/time exponents now produce the manuscript's
  fixed-horizon first-hitting event with the exact initialized loss trace.
- Direct Lean checking and the scoped Lake build of
  `InitializationSelectedStoppedHorizon` pass under Lean 4.34.0-rc2 (3912
  jobs).  The stopped-region certificate itself remains the unresolved
  analytic/dynamical input.

## Anchor-column energy-tail specialization

- Added the direct conditional anchor-column energy-tail target.  It combines
  the literal anchor Gram margin event with the coefficient-energy ledger and
  retains the exact Gaussian small-ball and envelope charges.
- Direct Lean checking and the scoped Lake build of
  `InitializationReferenceCosineAnchorColumnEnergyTail` pass under Lean
  4.34.0-rc2 (4128 jobs).  The anchor-column margin probability remains an
  explicit analytic input.

## Positive anchor witness to margin event

- Added the finite-row rank-to-determinant reduction and the support/continuity
  witness lemmas.  An interior linear-independent anchor witness now yields a
  positive-measure literal anchor-column margin event, and the population
  determinant floor follows from the anchor determinant plus the trace ceiling.
- Direct Lean checks pass for `InitializationReferenceCosineAnchorColumnRank`,
  `InitializationReferenceCosineAnchorColumnWitness`, and
  `InitializationReferenceCosineAnchorPopulationDeterminant`; the latter's
  scoped dependency build passes under Lean 4.34.0-rc2 (4100 jobs).  The
  remaining gap is to construct such an interior witness on a charged,
  width-uniform environment event.

## Direct-Taylor positive population reference

- Added the positive centered-target-energy bridge for the direct-Taylor
  population reference determinant.  The explicit near-identity witness now
  supplies a positive determinant baseline for the actual/reference Cauchy
  ledger without introducing a new numerical axiom.
- Direct Lean checking and the scoped Lake build of
  `InitializationDirectTaylorPositivePopulationReference` pass under Lean
  4.34.0-rc2 (4028 jobs).  The remaining work is the quantitative event and
  stopped-dynamics assembly around this baseline.

## Direct-Taylor mean-reference tail calibration

- Repaired and verified the direct-Taylor truncated-mean reference tail.  The
  tail event now uses the full deterministic mean-reference radius (including
  direct-Taylor and row-truncation terms), the mesh excess is proved
  nonnegative explicitly, and all hidden width/rank parameters are supplied
  where Lean cannot infer them.
- Repaired the associated finite `2 x 2` determinant calibration with explicit
  `(n, r, N)` parameters.  Direct Lean checks pass for both new modules, and
  the scoped Lake build of
  `InitializationOuterFeatureMatrixFiberDirectTaylorMarginCalibration` passes
  under Lean 4.34.0-rc2 (4320 jobs).  The scalar margin hypothesis remains
  explicit; no probability estimate is silently introduced.

## Adaptive minor support and compact base

- Added the support-level adaptive-minor witness reduction and its compact
  positive-mass base-set version.  A single interior positive selected minor
  now yields a positive adaptive determinant event and a compact environment
  subset with a common determinant floor.
- Direct Lean checks and the scoped Lake build of
  `AdaptiveMinorCompactBase` pass under Lean 4.34.0-rc2 (4099 jobs).  The
  interior witness and any width-uniform mass lower bound remain explicit
  analytic inputs.

## Adaptive compact energy-band transport

- Added the compact-rank-to-common-energy-band transport.  A compact
  pointwise-positive adaptive minor now feeds the literal compactified energy
  band with the existing bias, covariance, envelope, amplitude, and Gaussian
  charges.
- Direct Lean checking and the scoped Lake build of
  `AdaptiveCompactEnergyBand` pass under Lean 4.34.0-rc2 (4100 jobs).  The
  compact environment complement and pointwise minor witness remain the
  explicit analytic inputs.

## Frozen sine/cosine covariance vocabulary

- Added the literal conditional sine/cosine factorization and product-row
  conditional kernels, normalized sine/cosine covariance operators, tangential
  `L²` realizations, continuity layers, and the affine Gaussian covariance
  identities.  These modules expose the exact objects needed by the frozen
  five-test and adaptive-minor routes without changing their conditional
  interfaces.
- Direct Lean checks pass for all six added modules, and the scoped Lake build
  of `InitializationFrozenHiddenTaylorConditionalSineCosineFactorization`
  passes under Lean 4.34.0-rc2 (4073 jobs).  This is analytic vocabulary and
  measurability infrastructure; the global determinant tail remains open.

## Actual strict-reference conditional kernel

- Verified the actual post-kick strict-reference kernel, its split bridge, the
  eventwise strict-reference condition, the concrete full-entry/common-tail
  shell, and the stopped-dynamics scalar ledger.  The finite-dimensional
  basis expansion supplies joint measurability before pushing the existing
  complementary conditional kernel through the reference map.
- Direct Lean checks pass for all five changed modules, and the scoped Lake
  build of `InitializationActualPostKickStrictReferenceKernel` passes under
  Lean 4.34.0-rc2 (3910 jobs).  Effective-dimension, strict-complement tail,
  and trajectory certificate hypotheses remain explicit.

## Direct-Taylor H¹⁰ stopped-ball bridge

- Repaired the direct-Taylor H¹⁰ operator and finite-rank interfaces, and
  connected them to the actual covariance stopped-ball PL estimate.  The
  residual covariance perturbation dependency now builds cleanly with the
  existing stopped-ball tangent certificate.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationDirectTaylorH10ActualCovarianceStoppedBallPL`
  passes under Lean 4.34.0-rc2 (4287 jobs).  This supplies a deterministic
  stopped-ball interface; the eventwise radius and global trajectory budget
  remain separate inputs.

## Environment-dependent frozen Schur margin

- Repaired the environment-dependent frozen hidden-Taylor eigenfamily,
  weighted small-ball, energy upper bound, and Schur-margin interfaces.  The
  candidate covariance route now has a checked finite-dimensional spectral
  margin and conditional small-ball plumbing.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationEnvironmentDependentFrozenHiddenTaylorSchurMargin`
  passes under Lean 4.34.0-rc2 (3952 jobs; warnings only).  The event's
  probability charge and its connection to the final stopped certificate
  remain explicit.

## Environment-dependent frozen conditional law

- Repaired the environment-dependent frozen conditional law and common-section
  energy/normal-Gram decoders.  The conditional kernels now expose the
  normalized hidden-Taylor section data with the corrected measurable event
  interfaces.
- Direct Lean checks pass for all three changed modules, and the scoped Lake
  build of `InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw`
  passes under Lean 4.34.0-rc2 (3919 jobs).  The conditional event's global
  probability and final trajectory use remain explicit.

## Conditional reference-cosine small-ball repair

- Repaired the conditional reference-cosine small-ball transport and its
  measurable finite-test event interface.  The Gaussian small-ball estimate
  now composes with the corrected frozen conditional covariance objects.
- Direct Lean checking and the scoped Lake build of
  `InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall`
  pass under Lean 4.34.0-rc2 (4046 jobs).  This remains a conditional
  small-ball estimate; the global determinant-tail and stopped certificate are
  not asserted here.

## Frozen conditional covariance transport

- Repaired the frozen conditional covariance energy bridge, finite-net
  transport, Markov kernel, reference-cosine finite margin, residual envelope,
  and residual-section Gaussian interfaces.  The finite-net lower-tail route
  now composes with the literal conditional covariance law without duplicate
  residual-field assumptions.
- Direct Lean checks pass for all six changed modules, and the scoped Lake
  build of `InitializationFrozenHiddenTaylorConditionalCovarianceFiniteNetTransport`
  passes under Lean 4.34.0-rc2 (3922 jobs).  The resulting probability
  charge is still an input to the global common event.

## Frozen cosine feature coordinate bridge

- Repaired the frozen cosine feature coordinates, Hilbert--Schmidt map, and
  span interfaces.  The normalized finite-coordinate representation now
  agrees with the literal frozen feature map used by the covariance and
  conditional-kernel layers.
- Direct Lean checks pass for all three changed modules, and the scoped Lake
  build of `InitializationFrozenCosineFeatureHilbertSchmidt` passes under
  Lean 4.34.0-rc2 (3901 jobs).  The subsequent global determinant and
  stopped-dynamics estimates remain separate.

## Centered covariance and finite-rank ridge bridge

- Repaired the centered covariance second-moment calculation, trigonometric
  five-test covariance matrix, finite-rank codomain eigenfamily, and ridge
  energy interfaces.  The finite-rank covariance objects now share the exact
  normalized centered-entry formulas used by the Gaussian lower-tail route.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationCenteredCovarianceMatrixSecondMoment` passes under
  Lean 4.34.0-rc2 (3726 jobs).  This is finite-rank covariance infrastructure;
  the global event calibration remains open.

## Finite Gram/ridge analytic utilities

- Repaired the finite five-Gram eigenvalue lower bound, source-ridge
  effective-dimension Hilbert--Schmidt estimate, bounded-interval Sobolev
  algebra, and conditional phase-product utilities.  These standard finite
  lemmas now compile against the current Lean 4.34.0-rc2 interfaces.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `FiniteSourceRidgeEffectiveDimensionHilbertSchmidt` passes (3940
  jobs).  They provide reusable deterministic inputs; no new probability or
  dynamical claim is made here.

## Hidden quadratic covariance route

- Repaired the hidden quadratic covariance certificate, energy majorant,
  Gaussian tail, PSD spectral data, row-Gram covariance, spectral remainder
  family/rotation, point-kernel tail transport, amplitude tail, and
  quantitative rank-margin modules.
- Direct Lean checks pass for all ten changed modules, and the scoped Lake
  build of `InitializationHiddenQuadraticQuantitativeRankMargin` passes under
  Lean 4.34.0-rc2 (3935 jobs).  This closes the finite hidden-quadratic
  analytic route's interfaces; the final width-uniform event assembly remains.

## Post-kick strict-reference certificate normalization

- Repaired the frozen-high strict-reference candidate and its Hilbert--Schmidt,
  normalized, and zero-cutoff certificate layers.  The normalized candidate
  now feeds the strict-reference condition with the correct finite-dimensional
  covariance-error bookkeeping.
- Direct Lean checks pass for all seven changed modules, and the scoped Lake
  build of `InitializationPostKickStrictReferenceCertificateNormalized` passes
  under Lean 4.34.0-rc2 (4264 jobs).  The effective-dimension and
  trajectory-tail hypotheses remain explicit.

## Strict-reference condition tail bounds

- Repaired the full-entry candidate, full-entry tail bounds, strict-reference
  condition tail bounds, and strict score-covariance interfaces.  The
  normalized certificate now receives consistent ordinary-entry and
  strict-complement tail parameters.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationPostKickStrictReferenceConditionFullEntryTailBounds`
  passes under Lean 4.34.0-rc2 (4172 jobs).  The resulting shell probability
  ledger remains conditional on the displayed tail hypotheses.

## Adaptive complement error and amplitude-tail transport

- Repaired the adaptive complement three-way split, first-kick complement
  difference, compactified quadratic-remainder bound, and conditional
  amplitude-tail transport.  The literal strict-complement error is now
  decomposed with the correct source norms and existing conditional kernels.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationAdaptiveComplementErrorThreeWaySplit` passes under
  Lean 4.34.0-rc2 (4045 jobs; warnings only).  The quantitative adaptive tail
  and common stopped-region probability remain open inputs.

## Outer-weight normal-coordinate chart partition

- Repaired the finite normal-coordinate Gram, positive-volume witness,
  measurable chart, countable partition, chart Schur-margin, and finite-stratum
  interfaces.  The chart family now has the measurable/disjoint covering
  structure needed before the conditional Gaussian determinant estimate.
- Direct Lean checks pass for all six changed modules, and the scoped Lake
  build of `InitializationOuterWeightNormalProjectionCoordinateChartStratumSchurMargin`
  passes under Lean 4.34.0-rc2 (3958 jobs; warnings only).  The subsequent
  quantitative volume lower bound and global determinant probability ledger
  remain open.

## Source-output measurability and Markov tail

- Repaired the source Hilbert-basis measurability map, the conditional
  source-output norm identity/tail, the logarithmic Markov tail rate, and the
  residual-offset/full-entry comparison.  These modules now expose the source
  norm and its conditional tail in the same coordinates consumed by the
  full-entry budget ledger.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationSourceOutputMarkovTailRate` passes under Lean
  4.34.0-rc2 (3902 jobs).  The source tail is still an input to the final
  common-event probability closure.

## Standardized-output amplitude tails

- Repaired the standardized-output amplitude rotation-invariance/covariance
  interface, its quadratic Chernoff upper tail, the non-amplitude frequency
  support event, and the strict-complement logarithmic Markov rate.  The
  amplitude tail now uses the existing Gaussian law and conditional scale
  without introducing a second probabilistic interface.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationStandardizedOutputAmplitudeQuadraticUpperChernoff`
  passes under Lean 4.34.0-rc2 (3727 jobs).  The tail charges still need to be
  inserted into the final common-event ledger.

## Full-entry budget calibration and stopped-radius bridge

- Repaired the full-entry Gaussian budget calibration, manuscript budget
  prefix/descent interface, general-delta strict-complement logarithmic rate,
  and paper stopped-radius budget bridge.  The calibrated shared quantile now
  feeds the manuscript prefix with the same trainable/outer-tail budget split,
  while the stopped-radius statement reuses the existing candidate-radius
  budget rather than duplicating a descent argument.
- Direct Lean checks pass for all four changed modules.  Scoped Lake builds of
  `InitializationFullEntryManuscriptBudgetPrefix` (3829 jobs) and
  `InitializationPaperStoppedRadiusBudget` (3710 jobs) both pass under Lean
  4.34.0-rc2.  The calibrated budgets remain conditional on the final event
  charges and do not by themselves close the global theorem.

## Compactified chord energy and score measurability

- Repaired the compactified chord section/energy identity, the conditional
  amplitude normal form, the compactified score measurability maps, and the
  environment-dependent compactified chord section.  The score objects now
  have a single measurable representative feeding both the physical-high and
  physical-complement branches.
- Direct Lean checks pass for all four changed modules, and the scoped Lake
  build of `InitializationCompactifiedChordConditionalAmplitudeNormalForm`
  passes under Lean 4.34.0-rc2 (3945 jobs; warnings only).  The resulting
  measurable fields still require the global conditional tail and stopped
  event closure.

## Frozen hidden factorization and row-law interfaces

- Repaired the environment-dependent normal-coordinate atlas small-ball
  estimate, frozen hidden conditional-amplitude factorization, residual
  section norm bound, selected-score five-row anti-concentration adapter, and
  outer-feature conditional row law.  The factorization now identifies the
  standardized conditional coefficient before the row-wise Gaussian law is
  applied, while the residual and row-law statements remain reusable
  deterministic/conditional interfaces.
- Direct Lean checks pass for all five changed modules, and the scoped Lake
  build of `InitializationOuterFeatureMatrixConditionalLaw` passes under Lean
  4.34.0-rc2 (3761 jobs).  The anti-concentration and small-ball charges still
  need the final common-event probability assembly.

## Reference-cosine common-energy score bridge

- Repaired the common-energy score bridge after the finite row-combination and
  five-row-minor APIs were normalized.  The bridge now uses explicit named
  dimensions, fixes the section-cap normalization in the Markov small-ball
  call, and keeps the selected-minor endpoint definitionally aligned with the
  row-combination map.
- Direct Lean verification and a scoped Lake build of
  `InitializationReferenceCosineCommonEnergyScoreTail` pass under Lean
  4.34.0-rc2 (4135 jobs; warnings only).  The aggregate import had previously
  stopped at this module; its remaining validation is the root aggregate build.

## Aggregate import closure

- Updated the aggregate `MMNNTrain.lean` import list to expose the repaired
  initialization, reference-cosine, covariance, and adaptive-tail modules.
- The complete aggregate target now builds successfully under Lean 4.34.0-rc2
  (`lake build MMNNTrain`, 4685 jobs), and a direct `lake env lean MMNNTrain.lean`
  check also passes.  Warnings are limited to existing linter/deprecation
  notices; no target failure remains in the aggregate import.

## CI disk-safe changed-file build

- Updated `.github/workflows/lean-changed-files.yml` to build each changed
  module with Lake's `:olean` facet before the direct `lake env lean` check.
  This retains changed-file theorem verification while avoiding generated C
  artifacts for the full transitive graph, the source of the previous hosted
  runner `no space left on device` failure.
- The local OLean-only scoped build of
  `InitializationReferenceCosineCommonEnergyScoreTail` passes (4135 jobs;
  warnings only).  A hosted rerun is still needed to confirm the runner's
  disk ceiling is cleared.

## Private continuity-name and stopped-horizon closure

- Promoted the source-coordinate continuity helper used by the Hilbert-basis
  measurability theorem from a private declaration to a stable module theorem.
  This removes the private-name/OLean incremental-build failure reported by CI;
  the source module and its covariance downstream target pass direct OLean and
  Lean checks.
- Added the fixed-horizon corollary for
  `InitializedMMNNStoppedRegionCertificate`: a per-sample paper-horizon bound
  now extends the stopped-region hit to the common logarithmic horizon without
  adding analytic hypotheses.  The full aggregate rebuild passes under Lean
  4.34.0-rc2 (4685 jobs).

- Added the combined fixed-horizon/geometric-decay stopped-region theorem.
  It transports both conclusions from the same good event using the existing
  paper-horizon capture and exponential-bound lemmas; direct Lean verification
  and the scoped OLean build of `InitializedStoppedRegionCertificate` pass
  (3708 jobs).

## Joint frozen-covariance/reference determinant splice

- Added `InitializationFrozenHiddenTaylorFiberGaussianChordReferenceJointDeterminantTail.lean`.
- The new event intersects the simultaneous literal sine/cosine covariance
  Hoeffding event with the factorial/Taylor Gaussian-chord reference event.
- Its main theorem supplies one positive entrywise neighbourhood, lower-bounds
  both scaled five-test determinants by half of the positive reference
  determinant, and carries the exact sum of the two existing failure charges.
- Verification under Lean 4.34.0-rc2 passed for the new module and the edited
  aggregate root (`lake build MMNNTrain.lean:olean`).

This is the finite-dimensional determinant handoff.  It remains conditional on
the positive population reference determinant and the displayed Taylor/profile
budgets; it does not assert the missing width-uniform margin or the stopped
trajectory certificate.

## Near-identity determinant specialization

- Added `InitializationFrozenHiddenTaylorFiberGaussianChordReferenceJointDeterminantNearIdentity.lean`.
- The wrapper supplies the standard near-identity positivity theorem for the
  population reference determinant and exposes the joint determinant event for
  widths `5 + m` and positive hidden ranks `1 + s`.
- It retains the required `0 < N` mesh-size hypothesis; it removes only the
  determinant-positivity premise, not the entrywise budget.

The wrapper and its imported generic splice pass direct Lean 4.34.0-rc2 and
OLean-only checks.  The remaining analytic budget and global event closure are
unchanged.

## Verified mixed reference-cosine witnesses

- Direct checks now pass for `InitializationReferenceCosineMixedWitness.lean`
  and `InitializationReferenceCosineMixedWidthWitness.lean`.
- The fixed-width witness and its padded width/rank extension are therefore
  checked Lean interfaces, including the finite coefficient/Gram reduction and
  positive-minor base event statements.
- These witnesses remain qualitative: their neighbourhood mass is not yet
  bounded uniformly in width/rank, so they do not close block amplification or
  the stopped-dynamics certificate.

## Verified anchor amplification interfaces

Direct Lean checks also pass for the direct adaptive-tail, finite anchor-block
amplification, compact anchor-block tail, and adaptive compact-tail modules.
They are now exposed through `MMNNTrain.lean`.  These modules compose existing
conditional-independence and compact-event estimates, but still require the
uniform one-block anchor-margin charge that the analytic argument must supply.

## Verified direct-anchor and score-margin layers

Targeted Lean checks also pass for the direct-anchor determinant, energy-tail,
tail facade, quantitative-margin, and compactified small-ball modules.  These
checked layers now enter the aggregate import and complete the deterministic
score-to-anchor composition; the width-uniform anchor margin and stopped-GD
probability estimate remain open.

## Verified finite common-event probability splice

- Added `measureReal_five_inter_lower_of_lower` to
  `MeasureRealIntersectionLowerBound.lean`.
- The lemma iterates the existing binary union-bound estimate for one entry
  event and four measurable component events, preserving the exact summed
  failure charge and left-associated intersection used by the strict-reference
  half-ridge ledger.
- The edited module passes a direct Lean 4.34.0-rc2 check.  This closes the
  generic probability-bookkeeping step only; the four component lower bounds,
  their measurability proofs, and the stopped-trajectory transport remain
substantive inputs.

## Verified real frozen-complement ridge tail

- Added the real-measure facade
  `measureReal_initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_le_exp`.
- It converts the existing candidate Chernoff estimate from `ENNReal` to the
  real probability form consumed by the common-event ledger, under the literal
  frozen-high reference-map equality.
- Direct Lean and the scoped OLean build of
  `InitializationPostKickStrictReferenceComplementEnergyTail.lean` pass under
  Lean 4.34.0-rc2 (4334 jobs; existing linter warnings only).  This discharges
  one of the four non-elementary ledger inputs; target energy, strict-high, and
actual/reference-error tails still remain.

## Verified deterministic target-energy collapse

- Added `initializationPostFirstKickStrictReferenceTargetEnergyEvent_eq_univ`.
- The existing resolvent quadratic estimate is uniform in the initialization
  point, so choosing target budget `2 * target.coefficientSum ^ 2` removes the
  target component from the final probability union bound entirely.
- Direct Lean and the scoped OLean build of
  `InitializationPostKickStrictReferenceCanonicalRidgeBudget.lean` pass under
  Lean 4.34.0-rc2 (4284 jobs; existing linter warnings only).  The remaining
  hard ledger components are frozen-complement, strict-high, and
actual/reference-error tails, together with stopped dynamics.

The strict-reference ledger now also has a checked membership adapter at the
same target budget: once full entry, frozen-complement energy, strict-high,
and actual/reference-error bounds hold, the target-energy premise is supplied
automatically by the uniform coefficient-sum estimate.

The same ledger module now proves a width-correct strict-high output tail
adapter.  The normalized post-kick feature synthesis is Hilbert--Schmidt
contractive, and the cutoff high sector has source singular value at least
`tau`; hence its output bad event is contained in the existing full-source
union strict-complement tail.  Direct Lean and the scoped OLean build pass
(4335 jobs).  This supplies a concrete strict-high probability charge once
the existing source-tail parameters are calibrated.

## Verified full-entry/source-tail actual-reference error splice

- Added `norm_initializationPostFirstKickStrictComplementFieldError_le_of_fullEntry_sourceTails`.
  Full entry supplies the residual offset and outer-row envelope; exclusion of
  the full Hilbert source tail and strict-complement source tail supplies the
  high and complement source norms.  Full entry also bounds the projected
  complement amplitude by `n A`, so no extra amplitude-tail charge is needed.
- Added the corresponding three-way ENNReal failure splice.  Its bad event is
  contained in full-entry failure, full-source failure, or strict-complement
  failure, with no independence premise.
- Direct Lean 4.34.0-rc2 verification passes for the edited ledger module
  (existing deprecation warnings only).  This closes the deterministic error
  bookkeeping; the remaining inputs are only the already named full-source
  and strict-complement tail charges.

## Verified common-event membership adapter

- Added `mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_fullEntry_sourceTails_not_frozenEnergy`.
- The adapter combines full entry, the full Hilbert source-tail exclusion, and
  the strict-complement source-tail exclusion.  It derives the strict-high
  output bound, reuses the actual/reference error bound, and converts the
  complement-energy exclusion directly into the component event.
- The target term remains deterministic at `2 * target.coefficientSum ^ 2`;
  the remaining component budgets are the explicit strict-high radius,
  `mu * threshold`, and the three-factor error scalar.
- Direct Lean and the scoped OLean build of the edited ledger module pass under
  Lean 4.34.0-rc2 (4338 jobs; existing warnings only).

## Verified full-Hilbert strict-reference shell

- Added `InitializationPostKickStrictReferenceHilbertGoodEvent.lean`.
- The new shell intersects the existing strict-reference good event with the
  complement of the full Hilbert source tail required by the actual/reference
  error estimate.  Its measure lower bound charges that additional tail
  explicitly, without assuming it away.
- Added the corresponding frozen-high condition constructor and a pointwise
  component-event adapter.  The only remaining probabilistic input at this
  layer is the full-Hilbert tail charge (and the existing effective-dimension
  bound).
- Direct Lean verification passes for the new module; it is exposed through
  `MMNNTrain.lean`.

## Verified real full-Hilbert source-tail facade

- Added `measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_hsEvent`.
- The theorem converts the existing ENNReal conditional Markov bound into the
  real-measure form consumed by the strict-reference shell.  The failure of
  the environment Hilbert--Schmidt event remains an explicit hypothesis, so
  this closes bookkeeping only and does not hide the missing analytic charge.
- Direct Lean 4.34.0-rc2 verification passes for
  `InitializationActualStrictHighSourceTail.lean`.

The source-tail module also now exports the canonical-Hilbert-event wrapper
`measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent`,
so downstream ledgers only supply the real failure charge of the environment
Hilbert--Schmidt event.

## Verified finite half-ridge common-event splice

- The full-Hilbert shell module now defines
  `initializationPostKickStrictReferenceHalfRidgeGoodEvent`, obtained by
  removing the frozen complementary-energy tail from the augmented source
  shell.
- Its real-measure lower bound is the existing source-shell charge minus the
  supplied frozen-energy charge.  A monotonicity theorem transfers that bound
  to the canonical half-ridge component event using the deterministic target,
  strict-high, and actual/reference-error adapters.
- Direct Lean verification of the edited module passes; all analytic charges
  remain explicit hypotheses.

The same module now exports a ledger-facing lower bound that consumes the
full-entry, output-source, strict-complement, and full-Hilbert charges together
with the existing frozen-complement Gaussian energy tail.  It returns the
canonical component-event probability in one theorem; no charge is hidden.

The module also exports an HSEvent-specialized version that inserts the
canonical fiber-Markov term `(1/3) * hilbertScale^2 / fullRadius^2` from a
single environment-event failure charge.

Finally, the common event now has a pointwise adapter into the literal
half-ridge ledger under the displayed scalar budget inequality.

This adapter is verified in the scoped 4339-job OLean build and is the 20th
local milestone prepared for publication.

The augmented-shell module now also supplies
`initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv`,
using the existing uniform candidate Hilbert--Schmidt bound to discharge the
effective-dimension premise at `mu⁻¹`.

## Verified full-entry Hilbert--Schmidt envelope (2026-09-22)

- `InitializationActualStrictHighSourceTail.lean` now proves the complete
  source-map operator bound on full entry:
  `‖T ξ‖ ≤ sqrt (1 + r W²) * ‖ξ‖`.  The proof combines the contractive output
  coordinate with the `W`-bounded hidden coordinates through the finite `PiLp`
  option sum.
- The standard finite-input Hilbert--Schmidt conversion then yields the
  canonical event scale `sqrt (1 + r W²) * sqrt n`.
- The module also proves that the canonical Hilbert--Schmidt event failure
  pulls back into full-entry failure under the non-amplitude map.  The new
  strict-reference wrapper therefore charges the analytic source tail using
  only the existing full-entry failure budget plus the fiber Markov term; the
  previously free-standing Hilbert--Schmidt failure premise is removed.
- Direct Lean 4.34.0-rc2 checks pass for both edited modules.  CI for the
  previous push is still running its changed-file build.

The shell module also packages the inverse-ridge condition with the explicit
scalar covariance budget: if four times the displayed covariance error is at
most `mu`, it returns a condition whose error is at most `mu / 2`.  This is
the exact side condition needed by the ridge-resolvent comparison.

## Verified Hilbert/determinant target-margin splice (2026-09-22)

- Added `InitializationPostKickStrictReferenceHilbertDeterminantGoodEvent.lean`.
- On the intersection of the augmented Hilbert shell and the initialized
  target-Gram determinant event, the existing target-subspace covariance lower
  form now applies without a separate high-field hypothesis: the high field is
  bounded by the full-source plus strict-complement exclusions.
- The event probability is the direct two-event real-measure splice, so the
  source-shell and determinant failure charges remain explicit.  This does not
  assert a uniform positive determinant or hide its analytic calibration.
- The new module is exposed by `MMNNTrain.lean`; direct verification passes.

The same module now exports first-kick PL adapters for the Hilbert/determinant
event (including the positive-margin specialization).  They derive the
strict-high field bound from the augmented shell and reuse the existing
determinant-to-PL theorem, so the entry certificate no longer takes that
high-field estimate as a separate premise.

## Verified Hilbert/determinant high-shell synchronization

- Added `InitializationPostKickStrictReferenceHilbertDeterminantHighShell.lean`.
- The new event intersects the existing direct-Taylor high shell with the
  full Hilbert-tail complement, while retaining the determinant and strict
  source conditions already present in that shell.
- Its measure splice charges only the additional Hilbert-tail failure, and its
  pointwise adapters derive the high-field norm internally.
- The positive-margin first-kick PL certificate and the scheduled-tail
  certificate now accept this synchronized event without a separate
  `hhighFull` premise.  Candidate-ball containment remains the explicit
  dynamic input.
- Direct Lean verification passes; root import verification is next.

The same module now has a centered-energy specialization: when the target's
centered energy is positive, the existing positive-reference determinant tail
supplies the determinant failure charge.  The resulting lower bound consumes
only the direct high-shell, output-tail, strict-complement, and Hilbert-tail
charges.  A latent parenthesis error in the imported determinant-probability
ledger was corrected and that dependency now builds cleanly.

It also exports `hasInitializationPostKickRelativeTargetResidual_of_`
`hilbertDeterminantHighShellGoodEvent`.  The direct-Taylor projection shell
and its movement budget now discharge the post-kick relative residual on the
synchronized event, removing that residual as a separate pointwise premise.

## Verified synchronized canonical hitting bridge (2026-09-22)

- Added `InitializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalHitting.lean`.
- The synchronized Hilbert/determinant high-shell event now feeds the existing
  canonical finite stopped-prefix hitting theorem directly. Its high-source
  field norm is derived from the event, so the wrapper has no duplicated
  `hhighFull` premise.
- Added the corresponding real-measure monotonicity bridge from a synchronized
  event lower bound to the actual initialized paper-horizon hitting event.
- The edited module builds under Lean 4.34.0-rc2 (`4581/4581` jobs, warnings
  only). The root import is updated; scalar schedules and analytic tail
  charges remain explicit inputs.

## Verified full-entry Hilbert-tail charge splice (2026-09-22)

- The centered-energy synchronized high-shell ledger now derives its Hilbert
  tail from the ordinary full-entry failure budget plus the canonical fibre
  Markov term `(1/3) * (sqrt (1 + r W^2) * sqrt n)^2 / fullRadius^2`.
- It reuses the existing full-entry-to-Hilbert--Schmidt pullback and
  `measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent`;
  no independent Hilbert-tail premise is introduced.
- Direct verification and the root import build pass under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShell`
  and `lake build MMNNTrain.lean:olean` (`4839/4839` jobs).

## Verified trigonometric-five high-shell probability splice (2026-09-22)

- Added `InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability.lean`.
- The existing trigonometric-five row-Gram tail now instantiates the projected
  direct-Taylor high-shell charge inside the synchronized centered-energy
  ledger. The full-entry Gaussian, row-tail, Gaussian small-ball, amplitude,
  output, complement, determinant, and Hilbert--Schmidt charges remain visible
  as one explicit union bound.
- The new module builds under Lean 4.34.0-rc2 (`4594/4594` jobs); the root
  import is updated. This is a probability-ledger splice, not yet a claim that
  the total charge is asymptotically subunit.

## Verified strict-reference PL margin barrier (2026-09-22)

- Added `initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant_nonneg_of_margin_barrier`.
- The lemma turns the displayed scalar margin-versus-radius inequality into
  the nonnegativity premise required by the scheduled-tail adapter.
- The determinant margin and candidate-ball hypotheses remain explicit; this
  is only a scalar interface reduction, not an analytic calibration theorem.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellTail`
  (`4448/4448` jobs).

## Verified canonical source-tail splice (2026-09-22)

- The trigonometric-five synchronized ledger now has a canonical-tail wrapper
  using `sourceOutputMarkovRadius` and `strictComplementMarkovRadius`.
- It derives the full-entry charge, source-output Markov charge, and
  general-`delta` strict-complement charge internally; mesh, logarithmic, and
  determinant calibration inputs remain visible.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability`
  (`4594/4594` jobs).

The same tail module now also proves that the ballwise PL coefficient is at
most the first-kick entry coefficient (the difference is exactly the
nonnegative candidate-ball transport penalty).  The changed module remains
verified (`4448/4448` jobs).

The generic positive post-entry step selector is now public and reused by the
strict-reference tail.  The strict route inherits checked controls for
`etaInfinity`, the rate budget, step-margin budget, and curvature stability;
the PL-scale and candidate-ball conditions remain explicit.
Changed-file verification passes for the selector (`3809/3809`) and strict
tail (`4449/4449`).

## Verified synchronized entry-tail certificate (2026-09-22)

- Added `InitializationPostKickStrictReferenceHilbertDeterminantHighShellEntryTailCertificate.lean`.
- The synchronized event now packages directly into
  `InitializedMMNNEntryTailCertificate`: the first-kick PL alternative is
  derived from the entry bridge plus the ball-to-entry PL comparison, and the
  later scheduled tail is derived from candidate-ball containment.
- Probability, determinant margin, transport, and candidate-ball conditions
  remain explicit inputs; no unconditional analytic claim is introduced.
- Changed-file verification passes (`4583/4583` jobs), and the root import
  builds under Lean 4.34.0-rc2 (`4857/4857` jobs).

The certificate layer now centralizes real-to-ENNReal probability conversion
with `initializedMMNNEntryTailCertificate_of_real_good_probability`. The
synchronized constructor accepts a real failure charge and real measure lower
bound, then stores the corresponding `ENNReal.ofReal` charge. Verification
passes for the changed certificate dependency (`4584/4584`) and root import
(`4858/4858`).

## Verified finite candidate-ball bridge (2026-09-22)

- The synchronized strict-reference high-shell event now exposes the finite
  candidate-segment bridge
  initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_candidateSegment_distance_le_of_manuscriptBudget.
- It transports the existing full-entry stopped-prefix induction through the
  direct-Taylor shell's literal full-entry component, giving candidate
  containment for every t < N and s in Icc 0 1.
- This is the finite paper-horizon bridge; it deliberately does not claim
  post-horizon infinite containment.
- Changed-file verification passes under Lean 4.34.0-rc2:
  lake build MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellHitting
  (4577/4577 jobs).

## Verified canonical stopped-radius budget (2026-09-22)

- The synchronized high-shell route now exports a single deterministic
  paper-horizon budget theorem using the full-entry energy cap.
- It covers both zero-time capture and the nontrivial branch through the
  nonnegative-entry budget lemma.
- Changed-file verification passes under Lean 4.34.0-rc2:
  lake build MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellCanonicalHitting
  (4582/4582 jobs).

## Verified nonnegative-entry horizon monotonicity (2026-09-22)

- Added paperHorizon_mono_of_nonneg_of_le, covering both zero-time capture
  and the nontrivial entry branch.
- This removes the need to assume epsilon < loss at time zero when comparing
  a sample-dependent paper horizon with a deterministic energy cap.
- The corresponding initialized stopped-radius budget theorem now consumes
  only nonnegativity and the deterministic entry cap.
- Changed-file verification passes under Lean 4.34.0-rc2:
  lake build MMNNTrain.InitializationPaperStoppedRadiusBudget (3711/3711 jobs).

## Verified named canonical failure charge (2026-09-22)

- Named the synchronized Hilbert/determinant failure ledger as
  `initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge`.
- Proved its nonnegativity from the row-tail measure bound, finite Gaussian
  charge, nonnegative Markov/rpow terms, and finite rank-tail charge.
- Replaced the expanded conclusion of the canonical trigonometric-five source-tail
  theorem with this named charge, without changing its hypotheses or event.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability`
  (`4596/4596` jobs).
- The earlier hosted private-constant failure is not reproduced locally: the
  source measurability target passes (`3993/3993`) and its dependent joint target
  passes (`3994/3994`); a hosted rerun is still required.

## Verified canonical event-to-hitting probability bridge (2026-09-22)

- Added a synchronized-event wrapper that consumes the canonical finite-horizon
  scalar conditions and automatically supplies the eventwise paper-horizon
  hitting premise to the existing measure-monotonicity bridge.
- The probability lower bound remains an explicit input; no concentration or
  asymptotic calibration is hidden by the wrapper.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalHitting`
  (`4583/4583` jobs).

## Verified componentwise canonical-charge calibration interface (2026-09-22)

- Added a reusable bound reducing the named synchronized failure charge to
  eight independent component budgets.
- Added the equal-share specialization: if every component is at most `q / 8`,
  the complete charge is at most `q`.
- These are calibration interfaces; actual logarithmic choices still need to
  discharge the eight component inequalities.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability`
  (`4596/4596` jobs).

## Verified diagonal determinant-tail calibration (2026-09-22)

- The determinant component is now compared directly with the diagonal
  Gaussian-chord ledger using the exact target-test variance-sum identity.
- The diagonal mesh/rank charge is consequently shown eventually below every
  fixed inverse-logarithmic tolerance, with the unit ledger coefficient made
  explicit.
- Two imported diagonal-grid tail lemmas received minimal exponential-sign
  normalization fixes required by Lean 4.34.0-rc2.
- Changed-file verification passes:
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability`
  (`4606/4606` jobs).
- This closes one of the eight quantitative charge interfaces; common
  logarithmic scheduling and the remaining seven component calibrations are
  still open.

## Verified source/complement rate and full-entry calibrations (2026-09-22)

- Added the reusable fact that every positive inverse-logarithmic tolerance
  tends to zero, together with its eventual fixed-budget form.
- Added shifted-width source and strict-complement `q / 8` interfaces; the
  latter makes the deterministic `2 * delta` budget explicit.
- Added a full-entry `q / 8` theorem reusing the existing shared Gaussian
  quantile calibration.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationFullEntryTailRate` (`3879/3879` jobs)
  and
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability`
  (`4608/4608` jobs).
- The remaining open components are small-ball, amplitude, row, entry-Markov,
  and the common schedule/dynamical closure.

## Verified amplitude shared-quantile module (2026-09-22)

- Exposed the generic Gaussian shared-quantile identity as a reusable public
  theorem.
- Added `InitializationAmplitudeBudgetCalibration.lean`, defining an explicit
  amplitude threshold and proving that its finite `n`-coordinate union charge
  is at most `q / 8`.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationAmplitudeBudgetCalibration`
  (`3854/3854` jobs).
- The legacy diagonal five-tail wrapper was not changed because rebuilding it
  exposes unrelated pre-existing uniform-sine instance failures and a
  diagonal-mesh timeout.

## Verified small-ball shared-quantile module (2026-09-22)

- Added `InitializationSmallBallBudgetCalibration.lean`.
- The explicit residual floor normalizes the one-coordinate factor to `q/16`,
  and the fifth-power ENNReal charge is proved to be at most `q/8`.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationSmallBallBudgetCalibration`
  (`3855/3855` jobs).
- Entry-Markov scaling and the common parameter schedule remain separate
  quantitative obligations.

## Verified width-aware entry-Markov calibration (2026-09-22)

- Added `InitializationEntryMarkovBudgetCalibration.lean`.
- Its radius is chosen from the actual width/rank numerator and proves the
  Markov term is exactly `q / 16`; combined with the shared full-entry
  quantile, the entry component is at most `q / 8`.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationEntryMarkovBudgetCalibration`
  (`3856/3856` jobs).
- This exposes the required width-aware radius choice; integrating that
  radius into the synchronized stopped-dynamics theorem remains open.

## Verified larger-radius entry integration (2026-09-22)

- Added a monotonic-radius form of the entry-Markov calibration.  It proves
  that the `q / 8` entry component remains valid whenever the actual source
  radius dominates the width-aware shared radius.
- Added the corresponding canonical-charge theorem with the full-entry
  quantile spent at `q / 16`; the remaining seven charge slots stay explicit
  at `q / 8`.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationEntryMarkovBudgetCalibration`
  (`3856/3856` jobs) and
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellTrigonometricProbability`
  (`4611/4611` jobs).
- The genuine remaining integration condition is now the displayed radius
  domination inequality, together with row-tail, determinant, and stopped-
  trajectory schedule choices; no unconditional analytic claim is hidden.

## Verified constructive entry-radius exponent (2026-09-22)

- Added `initializationEntrySourceExponent`, choosing the logarithmic source
  exponent from the width-aware radius itself.
- Proved that, whenever `1 < log n`, the resulting
  `sourceOutputMarkovRadius` dominates the width-aware entry radius.  This
  removes the radius-domination inequality as an independent premise; the
  source-tail budget still has to be calibrated for this width-dependent
  exponent.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationEntryMarkovBudgetCalibration`
  (`3941/3941` jobs).

## Verified Lean 4.34 dependency-chain repairs (2026-09-22)

- Repaired twelve local Lean 4.34.0-rc2 compatibility/dependency blockers
  across the diagonal five-tail chain: Hoeffding decay algebra, uniform sine
  coordinate/support, sine moment algebra and density, Gaussian profile mean
  and limit, Gaussian reference centering/radius, fixed-block profile mean,
  compact source functional, and the diagonal mesh-tail ledger.
- Every edited source target passes changed-file verification, with replay
  sizes from `3694/3694` through `4233/4233` jobs; no full-project build was
  used.
- The dependent `InitializationTrigonometricFiveDiagonalTailEventually`
  replay now reaches `4254/4268` jobs. Its remaining failures are isolated
  to two next modules not edited in this checkpoint:
  `InitializationUniformFixedBlockGaussianChordReferenceLimit` and
  `InitializationUniformSineFeatureCompactSupport`.
- This removes the original timeout/API failures but does not yet claim the
  complete five-diagonal tail theorem or the unconditional main theorem.

## Verified diagonal five-tail replay completion (2026-09-22)

- Replayed `MMNNTrain.InitializationTrigonometricFiveDiagonalTailEventually`
  after the dependency repairs; the target now completes at `4268/4268`.
- The two previously isolated replay gaps,
  `InitializationUniformFixedBlockGaussianChordReferenceLimit` and
  `InitializationUniformSineFeatureCompactSupport`, both replay successfully.
- The result is a clean Lean 4.34.0-rc2 dependency checkpoint; it does not by
  itself provide the remaining width-uniform analytic tail calibration or the
  unconditional main theorem.

## Verified constructive source-tail budget (2026-09-22)

- Proved that the same width-dependent source exponent spends at most `q / 8`
  on `logarithmicTailTolerance` once `12 / q ≤ n` and `q ≤ 1`.
- This turns the entry-radius/source-tail pair into a single explicit scalar
  schedule.  The remaining charge slots and stopped-dynamics conditions are
  unchanged.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationEntryMarkovBudgetCalibration`
  (`3941/3941` jobs).

## Verified scalar-stability high-shell hitting wrapper (2026-09-22)

- Added `initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_captureBy_paperHorizon_of_scalarStability`.
- The wrapper replaces the repeated per-time learning-rate premise with the
  single curvature sign condition and the scalar inequality
  `2 * etaInfinity * curvature ≤ 1`, using the existing schedule lemma to
  derive each time-indexed bound.  The entry, transport, margin, PL, and
  finite-horizon budget hypotheses remain explicit.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationPostKickStrictReferenceDeterminantHighShellHitting.lean`
  and
  `lake build MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellHitting`
  (`4582/4582` jobs; only pre-existing linter/info messages).
- This compresses the dynamic interface but does not assert the missing
  unconditional curvature, probability, or stopped-trajectory calibration.

## Verified explicit-threshold canonical hitting wrapper (2026-09-22)

- Added `exists_etaInfinity_measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent_of_canonicalStepControls_of_explicitThreshold`.
- The wrapper derives the logarithmic horizon budget from
  `exp(1/2) * epsilon ≤ 2 * fullEntryPostEntryEnergyCap` and then invokes the
  existing canonical probability bridge.  First-kick curvature, transport,
  determinant margin, PL scale, and event-probability inputs remain explicit.
- Changed-file verification passes under Lean 4.34.0-rc2:
  direct checking and
  `lake build MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalHitting`
  (`4585/4585` jobs; only pre-existing linter/info messages).

## Verified coupled post-entry rate ledger (2026-09-22)

- Added `etaInfinity_mul_width_mu_schedule_bounds` to
  `ManuscriptScalarCandidate.lean`.
- For the manuscript normalization `nmu = n * mu`, `mu ≤ 1/4`, and the
  explicit logarithmic-rate hypotheses, it derives both
  `etaInfinity * nmu ≤ 1/4` and `etaInfinity * nmu / 2 ≤ 1` in one theorem.
- Changed-file verification passes under Lean 4.34.0-rc2:
  direct checking and `lake build MMNNTrain.ManuscriptScalarCandidate`
  (`3034/3034` jobs).

## Verified concrete manuscript ridge-scale asymptotics (2026-09-22)

- Added `manuscriptRidgeScale`, the literal normalization
  `q / Lambda = (log n)^(-Q) / (log n)^lambda` from the manuscript.
- Proved its exact reduction to `(log n)^(-(Q + lambda))` on the positive-log
  region and its eventual convergence to zero when `Q + lambda > 0`.
- The resulting eventual theorem now supplies positivity, the quarter-size
  bound `mu ≤ 1/4`, and both finite-horizon conditions
  `etaInfinity * (n * mu) ≤ 1/4` and
  `etaInfinity * (n * mu) / 2 ≤ 1` to the existing rate ledger.
- This removes the concrete `mu ≤ 1/4` schedule premise for the displayed
  logarithmic normalization; first-kick curvature, transport, PL scale, and
  the joint analytic event remain explicit.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/ManuscriptScalarCandidate.lean` and
  `lake build MMNNTrain.ManuscriptScalarCandidate` (`3034/3034` jobs).

## Verified selected-exponent schedule instantiation (2026-09-22)

- Added `ManuscriptExponentSchedule.lean`, which proves positivity of the
  selected `Q` and `lambda` exponents and nonnegativity of the selected
  post-entry step exponent under the scalar ledger hypotheses.
- Its eventual theorem instantiates the concrete ridge-scale schedule with
  those selected exponents, yielding both finite-horizon rate inequalities.
- The assumptions remain explicit (`zeta`, effective/target/shell/anchor
  exponents nonnegative and positive slack); no analytic tail premise is
  silently discharged.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/ManuscriptExponentSchedule.lean` and
  `lake build MMNNTrain.ManuscriptExponentSchedule` (`3036/3036` jobs).

## Verified target-energy branch split (2026-09-22)

- Added `centeredTargetL2Energy_eq_zero_or_exists_nonzero_positiveCoefficient`
  to the finite target-space coefficient module.
- Every target is now explicitly split into the constant-mode branch or the
  positive-frequency branch used by the nonconstant determinant route.
- This closes a finite algebra/case-analysis gap only; it does not assert a
  covariance lower tail, first-kick event, or training conclusion.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/TargetCenteredEnergyCoefficient.lean` and
  `lake build MMNNTrain.TargetCenteredEnergyCoefficient` (`3524/3524` jobs).

## Verified selected paper-horizon budget (2026-09-22)

- Added `InitializationSelectedPaperHorizonBudget.lean` with the concrete
  selected-parameter horizon theorem.
- For positive `zeta`, positive energy cap, and the selected exponent margins,
  it proves eventually that the inverse-log tolerance is positive and below
  the energy cap, the horizon is nontrivial, and
  `paperHorizon + 1 ≤ logarithmicHorizon`.
- This removes the explicit horizon-budget premise for the displayed
  logarithmic normalization; it leaves the initialization event and the
  stopped-dynamics certificate separate.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationSelectedPaperHorizonBudget.lean` and
  `lake build MMNNTrain.InitializationSelectedPaperHorizonBudget`
  (`3886/3886` jobs).

- Added the companion ridge-scale form, so the horizon theorem now consumes
  the exact `manuscriptRidgeScale` used by the selected rate ledger rather
  than relying on a syntactically separate inverse-power expression.
- Rechecking the edited target succeeds at `3887/3887` jobs.

## Verified positive-reference raw determinant wrapper (2026-09-22)

- Added `InitializationDirectTaylorPositiveReferenceTail.lean`.
- For positive centered target energy, it chooses the existing population
  reference and the positive half-determinant floor, reducing the raw
  determinant complement bound to the four entrywise concentration tails.
- This removes the deterministic-reference and determinant-floor premises from
  the nonconstant raw route; the four analytic entrywise tails and later
  stopped-path/scalar closure remain explicit.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationDirectTaylorPositiveReferenceTail.lean`
  and `lake build MMNNTrain.InitializationDirectTaylorPositiveReferenceTail`
  (`4327/4327` jobs).

## Verified positive-reference transfer cap wrapper (2026-09-22)

- Added `InitializationDirectTaylorPositiveReferenceCapTail.lean`.
- The positive centered-energy transfer corollary now selects both the
  half-reference-determinant floor and the canonical finite factorial cap.
- Its output names the remaining three explicit transfer charges, making the
  analytic profile, truncation, and reference-tail obligations visible without
  repeating finite bookkeeping at each caller.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationDirectTaylorPositiveReferenceCapTail.lean`.

## Verified positive-reference H10 shell wrapper and probability-ledger repair (2026-09-22)

- Added `InitializationDirectTaylorH10PositiveReferenceHighShellTail.lean`.
- On the positive centered-energy branch, the shell-first H10 covariance ledger
  now derives the strict population-reference determinant premise and exposes a
  named determinant charge.
- Repaired two elaboration/parser defects in
  `InitializationDirectTaylorH10ActualCovarianceHighShellProbability.lean`:
  the shell's implicit dimensions are now explicit, and the nested event
  intersection is constructed without the malformed tuple syntax. The scalar
  subtraction steps are also normalized explicitly.
- Changed-file verification passes under Lean 4.34.0-rc2:
  direct checking of the repaired ledger and the new wrapper, plus targeted
  `lake build MMNNTrain.InitializationDirectTaylorH10PositiveReferenceHighShellTail`
  (`4506/4506` jobs).

## Verified deterministic-reference direct-Taylor splice (2026-09-22)

- Added `InitializationOuterFeatureMatrixFiberDirectTaylorDeterministicReferenceTail.lean`.
- The mapped raw determinant bridge now consumes the existing explicit
  truncated-mean reference radius and replaces the external mean-reference
  event premise by the common-environment and compactified Gaussian-chord
  charges.
- The reference is specialized to the existing target-basis population
  reference, matching the available deterministic mean-tail theorem; the
  determinant floor and scalar profile assumptions remain explicit.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorDeterministicReferenceTail.lean`
  and `lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorDeterministicReferenceTail`
  (`4321/4321` jobs).

## Verified selected stopped-rate controls (2026-09-22)

- Added `InitializationSelectedStoppedRateControls.lean`.
- The selected schedule now proves eventual positivity of the limiting step
  size and scaled sample count, the strict kick-size comparison, and the two
  budget inequalities used by the stopped-rate ledger.
- These bounds reduce the selected product to
  `(log n)^(-(selectedStepExponent + Q + lambda))`; candidate-ball transport
  and the analytic initialization/stopped-path events remain explicit.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationSelectedStoppedRateControls.lean`
  and `lake build MMNNTrain.InitializationSelectedStoppedRateControls`
  (`3035/3035` jobs).

## Verified shell-level deterministic-reference splice (2026-09-22)

- Added `InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceShell.lean`.
- The explicit truncated-mean radius and determinant perturbation threshold
  now feed directly into the projected-high residual-shell/raw-determinant
  intersection ledger. The shell theorem consumes one named
  deterministic-reference failure charge instead of a separate mapped-tail
  premise.
- Changed-file verification passes under Lean 4.34.0-rc2:
  `lake env lean MMNNTrain/InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceShell.lean`
  and `lake build MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceShell`
  (`4322/4322` jobs).

## Verified H10 covariance-tail dependency repair (2026-09-22)

- Repaired `InitializationDirectTaylorH10ActualCovarianceGoodEventRate.lean`:
  the strict-high tail adapter now has explicit dimensions, and the
  `ENNReal` sum/to-real conversions use the current Mathlib interfaces.
- Repaired `InitializationDirectTaylorH10ActualCovarianceHighShellTail.lean`:
  all rate/envelope definitions are imported explicitly, shell dimensions are
  explicit in the measurability premise, and the same finite probability
  conversions are normalized.
- Changed-file verification passes under Lean 4.34.0-rc2:
  direct checks of both edited files and
  `lake build MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellTail`
  (`4571/4571` jobs).

## Verified joint minor patch and budget calibrations (2026-09-22)

- Added `InitializationReferenceCosineMixedWidthJointMinorPatch.lean`. At
  every padded width `5 + m` and rank `1 + s`, the explicit mixed witness now
  has one positive literal cross-minor floor on a joint open neighbourhood of
  the environment and both compactified-chord endpoints.
- Added `InitializationFrozenHiddenTaylorCovarianceFailureCalibration.lean`.
  The simultaneous sine--cosine five-test Hoeffding charge is exactly
  `ofReal (200 * exp (-(epsilon^2 * n / 2)))`, hence tends to zero for every
  fixed positive tolerance.
- Added `InitializationFullEntryScaledFactorialBudgetCalibration.lean`. The
  canonical `q / 8` factorial allocation now follows from `r != 0`, `0 < q`,
  and `q <= 1`, removing the repeated `q / 8 <= 20 r` premise.
- Added `InitializationSelectedRateHilbertDeterminantHighShellHitting.lean`.
  The selected logarithmic schedule now discharges all scalar rate premises
  of the synchronized Hilbert/determinant high-shell hitting bridge.
- Targeted Lean 4.34.0-rc2 verification passes for all four changed modules;
  the largest target completed at `4258/4258` jobs. No full-project replay was
  used.
- The remaining analytic obstruction is global, not local: cover the full
  compact point/chord chart by source-specific positive cross-minor patches
  with a width-uniform margin and a high-probability failure bound. Separate
  sine/cosine covariance determinant bounds do not imply this cross-minor.

## Verified limiting analytic tail and uniform five-test margin (2026-09-22)

- Added the generic strict quadratic-form route for the literal limiting
  Gaussian-chord kernel and injective `L∞` multiplication on source `L²`.
- Added the exact normalized cosine transform, global analyticity of
  `Real.sinc`, and the closed sinc expression for the uniform sine-feature
  inner product.
- Proved the point, off-diagonal, and diagonal compactified limiting sections
  are nontrivial and nonzero almost everywhere.  The diagonal proof uses
  dominated differentiation and a supported positive witness.
- Proved the compactified family is jointly continuous across the diagonal via
  its interval-average representation.
- Added the weighted limiting five-test matrix, strict positive definiteness,
  determinant continuity, and compactness arguments giving positive uniform
  determinant floors for both the point and compactified-chord charts.
- Verification is intentionally scoped to the edited modules under Lean
  4.34.0-rc2; no whole-project replay is used.
- Remaining: a uniform finite-width approximation/concentration theorem below
  this limiting margin, followed by its splice into the existing joint
  high-probability entry event and stopped-gradient-descent closure.  This
  checkpoint does not assert the unconditional final theorem.

## Verified uniform finite-width weighted determinant transfer (2026-09-22)

- Added `InitializationUniformSineFeatureWeightedFiniteFiveMatrix.lean`, the
  exact finite-width analogue of the limiting weighted five-test matrix.
- Proved the finite reference kernel converges in normalized source-square
  `L¹`; this single error controls all 25 entries uniformly for every
  continuous section of norm at most one.
- Added `FiniteFiveMatrixDeterminantLipschitz.lean` with the explicit bound
  `|det B - det A| ≤ 600 * rho * C^4`.
- Added unit-norm bounds for both limiting point sections and the full
  compactified-chord family, including its derivative-valued diagonal.
- Combined these results in
  `InitializationUniformSineFeatureWeightedFiniteFiveMatrixUniformMargin.lean`:
  both compact charts now have a fixed positive determinant floor for all
  sufficiently large diagonal widths.
- Targeted Lean 4.34.0-rc2 verification passes for the four edited targets;
  the combined build completed at `4102/4102`. No full-project build was run.
- Remaining: transfer the finite deterministic floor to the literal
  environment-dependent frozen residual Gram with a measurable probability
  bound, then splice that event into the existing compactified small-ball,
  high-shell, and stopped-dynamics ledger. This checkpoint does not claim the
  unconditional final theorem.

## Verified weighted frozen-Gram transfer layer (2026-09-22)

- Identified every literal `frozenResidualFiveRowGram` entry with a frozen
  sine-covariance entry on the corresponding section-weighted trigonometric
  tests.
- Proved that a uniform section approximation error `delta` contributes at
  most `8 * delta` to each covariance entry.
- Combined section and fixed-test covariance errors into one entrywise finite
  reference comparison.
- Transferred a finite-reference determinant floor `d` to the literal floor
  `d - 600 * rho * (2 + rho)^4` under entrywise error `rho`.
- Added direct pointwise Hoeffding concentration for the compactified chord,
  uniformly valid across its removable diagonal singularity.
- Repaired and rechecked the five-Gram source and its immediate compactified
  conditional-amplitude tail consumer after stale cached artifacts exposed
  implicit-width and parser failures.
- Targeted Lean 4.34.0-rc2 verification passed for the seven affected modules;
  the combined build completed at `4223/4223`. No full-project build was run.
- Remaining: uniform-in-source chord concentration, the weighted fibre-mean
  comparison, and the measurable intersection event feeding the determinant
  and stopped-dynamics ledgers.

## Verified literal determinant-event assembly (2026-09-22)

- Proved fixed-endpoint compactified-chord concentration uniformly over the
  source variable using `N + 1` grid points and mesh correction `4 / N`.
- Converted the uniform raw event into the exact non-amplitude compactified
  section approximation required by the weighted Gram comparison.
- Proved the weighted frozen sine fibre mean equals its Gaussian-chord double
  integral and transfers a uniform kernel error with loss `4 * epsilon`.
- Combined centered covariance, fibre-mean, section, entrywise determinant,
  and finite-reference estimates into a literal frozen-Gram determinant floor.
- Defined the four-component raw determinant good event and proved it is
  contained in the pullback of the exact non-amplitude determinant event.
- Generalized the finite-reference comparison interface from a needlessly
  diagonal reference `t,t` to independent reference widths.
- Targeted Lean 4.34.0-rc2 builds pass through
  `InitializationFrozenResidualCompactifiedChordDeterminantEvent`; no
  full-project replay was used.
- Remaining: determinant-event measurability, the explicit four-way union
  charge, and its conditional-energy/stopped-dynamics splice.

## Verified explicit determinant-to-score probability chain (2026-09-22)

- Proved measurability of the literal compactified frozen-residual five-row
  Gram determinant event by reducing every matrix entry to a jointly
  measurable source integral.
- Bounded the complement of the four-component raw determinant event by the
  explicit sum of the zero frequency-support charge, the source-uniform
  Hoeffding charge, two centered weighted-covariance charges, and the
  calibrated factorial/Gaussian-chord reference charge.
- Transported that ledger through the non-amplitude pushforward and removed
  the formerly abstract environment-failure parameter from the determinant
  score-tail theorem.
- Spliced the determinant event through the conditional five-dimensional
  Gaussian small-ball estimate, the common coefficient-energy band, and the
  normal-volume atlas to obtain a literal compactified kick-score lower tail.
- Generalized the deterministic finite-reference margin from diagonal widths
  to one rectangular tail: all independently sufficiently large width/rank
  pairs share a fixed positive compactified-chord determinant floor.
- Added the canonical centered-covariance amplitude event and perturbation
  adapter for the two remaining fibre hypotheses.
- Targeted Lean 4.34.0-rc2 verification passed for each new module; no
  whole-project replay was used.
- Remaining: establish the restricted reference-covariance coercivity only on
  the moving compactified residual family, then calibrate the displayed
  charges and insert the resulting score tail into the stopped-dynamics
  first-hitting ledger.  No global reference-cosine coercivity is claimed.

## Verified kernel-adapted and post-kick bridge checkpoint (2026-09-22)

- Added the exact kernel-adapted cosine row matrix
  `P_{i,k} = n^(-1/2) <cos_k, phi_i>` and proved that its normalized row
  combination is the empirical cosine-covariance action `K_c phi_i`.
- Added the fixed-pair post-first-kick chord-energy event and proved that the
  intersection of the full-entry event with the strict score event is
  contained in it. Its complement costs exactly the entry and score failure
  charges, with no independence assertion.
- Repaired three post-kick derivative/vector identities for Lean 4.34.0-rc2;
  these are elaboration changes only and do not alter their statements.
- Targeted builds of the two new endpoints passed at `4430/4430`; no
  whole-project build was run, and the edited files contain no `sorry` or
  `admit`.
- The manuscript-faithful remaining analytic route is the three-factor Gram
  `K_c M_v K_s M_v K_c`. Its limiting uniform determinant floor, finite-width
  concentration, and a quantitative compactified endpoint modulus are still
  required before the pointwise score tail can enter the uniform high-shell
  stopped-dynamics ledger.

## Verified kernel-adapted domination and exact triple-Gram algebra (2026-09-22)

- Proved that normalized frozen-cosine synthesis is contractive and that the
  kernel-adapted row matrix contracts squared Euclidean energy for every
  orthonormal finite test family.
- Specialized this to the five trigonometric tests, removing the earlier
  invalid global observability premise from the reference-energy small-ball
  route.
- Defined the exact kernel-adapted residual-analysis matrix and proved that
  its row Gram has the empirical `K_c M_v K_s M_v K_c` entry formula.
- The combined targeted build passed at `4077/4077`; neither new module uses
  `sorry` or `admit`, and no whole-project build was run.
- Remaining on this route: the limiting triple-kernel uniform determinant
  floor, its finite-width stochastic transfer, and the resulting singular
  margin in the existing fifth-power small-ball theorem.

## Verified exact-score endpoint modulus (2026-09-22)

- Proved a full-entry coordinatewise Lipschitz bound for the literal nonlinear
  compactified score in both endpoints, including the diagonal chart.
- Lifted it to the Euclidean score vector with the explicit factor `sqrt r`.
- Proved that the existing endpoint grid covers the entire compactified chart
  with score inflation
  `sqrt r * ((B + n*A + coefficientSum) * (n*A*W)) * (4/N)`.
- Converted an arbitrary-endpoint small-score witness into a finite union of
  inflated fixed-grid-node events.  The targeted build passed at `3914/3914`
  with no whole-project replay.
- The next probability step is finite: union-bound the fixed-pair score tail
  over this grid and add the full-entry complement charge.

## Verified triple-kernel strictness and uniform-score finite ledger (2026-09-22)

- Constructed the continuous limiting reference-kernel action and proved it
  injective from the existing strict quadratic-form theorem.
- Proved independence of the five kernel-applied trigonometric tests and
  strict positive definiteness, hence positive determinant, of the literal
  limiting `K_c M_v K_s M_v K_c` five matrix for every compactified chord
  section, including the diagonal.
- Converted positive adapted row-Gram determinant into rank five,
  surjectivity, and a positive fifth singular value, and specialized the
  existing fifth-power conditional small-ball theorem to the adapted tests.
- Added the exact finite-grid probability closure: arbitrary endpoint failure
  is bounded by the full-entry complement plus the node charges, or by
  `(N+1)^2` times a common node charge.
- The combined three-target build passed at `4275/4275`; no whole-project
  build was run and no new module contains `sorry` or `admit`.
- Remaining on this chain: continuity and a uniform compact minimum for the
  limiting triple determinant, finite-width transfer/concentration, and the
  explicit fixed-node score-tail substitution into the new grid ledger.

## Verified kernel-adapted common-energy score splice (2026-09-22)

- Specialized the existing reference-cosine common-energy and normal-volume
  score theorem to the kernel-adapted trigonometric row matrix.
- The row-contraction premise is now discharged automatically by
  orthonormality; the remaining environmental input is exactly a uniform
  fifth singular-value margin for the finite empirical triple-kernel analysis
  map.
- This is the manuscript-faithful fixed-endpoint score route and does not use
  the earlier global residual-observability comparison.
- Targeted Lean 4.34.0-rc2 source verification passed with no `sorry` or
  `admit`; no whole-project build was run.

## Verified uniform limiting triple-kernel determinant floor (2026-09-22)

- Proved continuity of every entry and of the determinant of the limiting
  `K_c M_v K_s M_v K_c` five-test matrix as a function of the compact source
  section.
- Composed this with the jointly continuous compactified point/chord section
  family and used compactness plus pointwise strict positivity to obtain one
  determinant floor `d > 0` over the entire endpoint square, including the
  diagonal.
- The targeted build passed at `4100/4100`; no whole-project replay was used.
- The remaining triple-kernel analytic step is finite-width approximation and
  concentration below this fixed limiting margin.

## Verified explicit fixed-node-to-uniform score ledger (2026-09-22)

- Instantiated the exact-score endpoint net with the existing explicit
  determinant-event fixed-pair tail at every grid node.
- Proved the exact norm-square identity needed to convert the Euclidean score
  sublevel to the fixed-pair sum-of-squares theorem.
- The resulting bound is the full-entry complement plus `(N+1)^2` times the
  explicit inflated-radius node charge.
- This remains a conditional secondary route: its grid-indexed
  residual-to-coefficient lower comparison and amplitude good-set hypotheses
  are not supplied here.  The kernel-adapted triple-Gram route is the intended
  mechanism for replacing those premises.
- The targeted build passed at `4429/4429`; no whole-project build was run.

## Verified kernel-adapted common-energy finite-grid tail (2026-09-22)

- Lifted the manuscript-faithful kernel-adapted fixed-endpoint score theorem
  to the full compactified endpoint chart.
- Each of the `(N+1)^2` grid nodes retains its own measurable environment
  event, fifth singular-value margin, and common-energy upper-tail charge.
- The conclusion is the full-entry complement plus the literal finite sum of
  these node charges; the exact score norm-square conversion and endpoint
  inflation are internal to the theorem.
- The targeted build passed at `4151/4151` with no `sorry` or `admit`; no
  whole-project build was run.
- Remaining: construct the grid environment events from finite-width
  triple-kernel concentration and calibrate the summed charges.

## Verified finite triple-kernel objects and dependence audit (2026-09-22)

- Defined the deterministic finite-width four-variable
  `K_t M_v K_t M_v K_t` five matrix, its expanded limiting counterpart, and
  the natural `L1` three-kernel-product error.
- Added the exact fibre-mean comparison interface and determinant-ready
  entrywise/quadratic perturbation bounds for the adapted analysis Gram.
- The combined targeted build passed at `4317/4317`; neither module contains
  `sorry` or `admit`.
- The audit exposed a necessary probabilistic correction: the empirical
  cosine-kernel images depend on the same sampled rows used by the sine
  covariance.  Therefore the existing fixed-test Hoeffding theorem cannot be
  applied to them directly.  The remaining proof must use direct concentration
  for the triple statistic (or a mathematically justified decoupling), plus
  the deterministic identification with the finite triple-kernel matrix.

## Verified finite triple-kernel convergence and sensitivity (2026-09-22)

- Proved that the deterministic diagonal-width three-kernel product converges
  in `L1`, and transferred this to every entry of the finite five-test matrix
  with the explicit bound `4 * E_t` for compact sections of norm at most one.
- Identified the four-variable conditional fibre mean with the deterministic
  finite `K M_v K M_v K` matrix.  The initialized-amplitude normalization is
  exactly `1/3` at matrix level and `(1/3)^5` at determinant level.
- Proved the generic one-row replacement estimate `6 * C / m` for a bounded
  normalized ordered degree-three statistic; repeated row indices are covered
  by the same three-slot telescoping bound.
- Each changed source file passed targeted Lean 4.34.0-rc2 verification and
  contains no `sorry` or `admit`; no whole-project build was run.
- The unconditional bridge still requires either a concentration theorem for
  the dependent degree-three statistic or, preferably if shorter, the
  manuscript's Hilbert--Schmidt/operator convergence of the empirical sine and
  cosine covariance operators.  A fixed-test Hoeffding theorem alone is not
  sufficient because the adapted tests use the same sampled rows.

## Verified arbitrary-L2 sine population kernel bridge (2026-09-22)

- Extended the one-row frozen sine covariance identity from the original five
  trigonometric tests to two arbitrary source `L2` vectors.
- Polarized the complete-row quadratic population mean and identified its
  bilinear form exactly with the frozen Gaussian-chord kernel integral.
- This permits the middle sine covariance to be tested on deterministic finite
  reference-kernel images, avoiding the invalid use of fixed-test Hoeffding on
  empirical cosine images built from the same sampled rows.
- The dedicated Lean 4.34.0-rc2 target passed; no whole-project build was run,
  and the new module contains no `sorry` or `admit`.
- Remaining on this bridge: compare the frozen population integral with the
  finite reference operator, then combine it with the empirical sine tail and
  the strong empirical cosine-image event.

## Verified finite-width adapted-Gram stochastic transfer (2026-09-22)

- Identified the bilinear form of the finite Gaussian-chord reference operator
  with its symmetric double-kernel integral for arbitrary source `L2` vectors.
- Proved a sharp constant-one transfer from a uniform frozen/reference kernel
  error to the bilinear integral on deterministic weighted reference images;
  after the initialized-amplitude factor the error is exactly divided by three.
- Combined the deterministic comparison with the existing weighted sine
  Hoeffding event and intersected it with the strong cosine-image reference
  event, retaining the explicit sum of their failure charges.
- Proved the decisive diagonal-width statement: on this joint event, every
  entry of the literal empirical `K_c M_v K_s M_v K_c` Gram differs from one
  third of the deterministic finite triple-kernel matrix by the displayed sum
  of the two outer-image errors and the middle-covariance error.
- The final composed Lean 4.34.0-rc2 target passed at `4395/4395`; only edited
  targets were requested, and the new modules contain no `sorry` or `admit`.
- Remaining: feed this entrywise estimate and the already verified uniform
  finite determinant floor through determinant stability to obtain a charged
  fifth singular-value event, then instantiate the existing common-energy
  finite-grid score tail and final stopped-dynamics calibration.

## Verified adapted determinant and quantitative singular margin (2026-09-22)

- Transferred the uniform finite triple-kernel determinant floor through the
  initialized-amplitude normalization, including the exact factor `1 / 3^5`.
- Combined entrywise Gram comparison with the explicit determinant stability
  bound `600 * rho * (1 + rho)^4`, yielding a positive half-margin under the
  displayed error budget.
- Proved positivity, the exact `L * L† = Gram` identity, trace at most five,
  and the quantitative determinant-to-fifth-singular-value implication for the
  adapted analysis map.
- Proved measurability of every adapted Gram entry, its determinant, and fixed
  determinant-threshold events for deterministic compact sections.
- All three dedicated Lean 4.34.0-rc2 targets passed; they contain no `sorry`
  or `admit`, and no whole-project build was run.
- Remaining analytic bridge: replace the deterministic compact section by the
  actual environment-dependent compactified chord section on its uniform tail
  event.  Then construct the measurable finite-grid environment event, sum its
  probability charges, and invoke the existing common-energy and stopped-
  dynamics tail theorems.

## Verified actual compactified-section adapted-Gram transfer (2026-09-22)

- Restricted the environment-dependent compactified chord section to a
  continuous map on the source interval and proved its unit norm and uniform
  distance to the limiting compact section outside the existing source-tail
  event.
- Proved that normalized-source sine-section columns, adapted analysis
  matrices, and adapted Grams are invariant under almost-everywhere changes of
  a continuous real-line representative.  This identifies the literal actual
  section with the canonical extension of its compact restriction.
- Established the constant-one Lipschitz bound for compact-section `L∞`
  multipliers and the resulting sharp adapted-Gram perturbation
  `2 * ‖v - w‖ / 3`.
- Combined this section perturbation with the verified stochastic triple-
  kernel comparison.  The literal environment-dependent adapted Gram is now
  entrywise close to the scaled finite triple matrix, with the sole added loss
  `2 * (sectionEpsilon + 4 / sectionN) / 3`.
- Proved measurability of the literal environment-dependent adapted Gram
  determinant and its threshold event.  All dedicated Lean 4.34.0-rc2 targets
  passed and contain no `sorry` or `admit`; no whole-project build was run.
- Remaining: transfer the entrywise bound to the actual determinant and fifth
  singular value, charge the measurable threshold-event complement on the
  endpoint grid, and splice this event into the common-energy tail ledger.

## Verified actual-section determinant and fifth singular margin (2026-09-22)

- Applied five-by-five determinant stability directly to the literal
  environment-dependent adapted Gram.  The total entry error is exactly the
  previous empirical/reference error plus
  `2 * (sectionEpsilon + 4 / sectionN) / 3`.
- Preserved the initialized-amplitude determinant scaling `d / 3^5` and proved
  a positive half-margin `d / (2 * 3^5)` under the displayed scalar budget.
- Converted this determinant half-margin, the unit-frequency section bound,
  and trace at most five into the quantitative fifth singular-value estimate
  with `sigma^2 ≤ (d / (2 * 3^5)) / 5^4`.
- Defined the raw sufficient event joining unit-frequency support, the source-
  section tail complement, and the cosine-image/weighted-sine reference event;
  its complement has an explicit sum of the three existing charges.
- Every dedicated Lean 4.34.0-rc2 target passed and contains no `sorry` or
  `admit`; no whole-project build was run.
- Remaining: transfer the raw-event charge to the measurable determinant
  threshold event, specialize the finite endpoint-grid common-energy theorem,
  and finish the scalar probability and stopped-dynamics calibration.

## Verified measurable determinant-event finite-grid closure (2026-09-22)

- Proved inclusion of the raw sufficient event in the literal measurable
  actual-section determinant threshold event and transferred its explicit
  failure ledger through the non-amplitude pushforward law.
- Packaged one positive finite-triple determinant margin uniformly over every
  compact endpoint pair and eventually over diagonal width; the common scalar
  determinant and `sigma^2` budgets yield the fifth singular margin at every
  endpoint-grid node.
- Specialized the kernel-adapted common-energy finite-net theorem to the
  literal determinant events.  Measurability and the nodewise singular-value
  premise are now derived internally rather than supplied abstractly.
- Substituted the existing output-bias, standardized-amplitude, and residual-
  radius estimate for the abstract fixed-node common-energy upper-tail input.
- All four dedicated Lean 4.34.0-rc2 targets passed and contain no `sorry` or
  `admit`; no whole-project build was run.
- Remaining: combine the concrete upper-energy wrapper with the determinant
  finite-net specialization, select width-dependent meshes/errors so the
  determinant budgets hold, sum the node charges at rate `(log n)^(-D)`, and
  connect the resulting entry event to the stopped-dynamics certificate.

## Verified strong population-image concentration bridge (2026-09-22)

- Proved the exact second-moment identity and inverse-cardinality Markov bound
  for finite averages of independent centered Hilbert-valued random variables.
- Realized one frozen cosine row as a Bochner-integrable rank-one population
  image and proved that the empirical conditional covariance image is its
  normalized independent sample average.
- Obtained the dimension-free fixed-test estimate
  `4 * ‖f‖^2 / (n * epsilon^2)`, then union-bounded the five orthonormal
  trigonometric tests to the exact charge `20 / (n * epsilon^2)`.
- Constructed the measurable conditional kernel for these five strong image
  errors and transported the same bound from every fixed row fibre to the
  original initialization probability space.
- Added the deterministic triple-operator perturbation estimate: outer image
  error `delta` and middle bilinear error `eta` give entry error at most
  `(2 * delta + eta) / 3` after initialized-amplitude normalization.
- Realized the finite and limiting deterministic Gaussian-chord kernel images
  of all five tests in source `L²`, with the strong comparison
  `‖K_t phi_i - K_infinity phi_i‖^2 ≤ 2 * gaussianChordReferenceKernelL1Error`.
- Every listed source module passed its own Lean 4.34.0-rc2 target check; no
  whole-project build was run.
- Remaining on this bridge: identify the Bochner population image with the
  explicit frozen Gaussian-chord kernel action for arbitrary `L²` pairings,
  combine it with the existing frozen/reference event and middle sine
  fixed-test concentration, and transfer the resulting entrywise estimate to
  the uniform fifth singular-value margin.
