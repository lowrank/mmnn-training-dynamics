import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickFullActualLowFilterEntryBudget
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedCurveGaussianKernel
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedKernelAmplitudeCorrection
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetRenewal
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedNetScoreConditionalAdapter
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedTargetSharpEntry
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharpEntryEnergyGoodEvent
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceComplementEnergyTail
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHilbertGoodEvent
import MMNNTrain.Model.Network.InitializedRun
import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterCaptureOrPLPrefix

/-!
# Literal post-kick low filter as the scheduled run's fixed entry filter

The first kick in the recursively defined run is definitionally the update
used by the strict-reference reconstruction budget. This module transports
the numerical entry bound to the fixed-filter premise of the scheduled
capture-or-PL theorem without an additional analytic assumption.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The explicit multiplicative error in the manuscript mixed analytic-net
bound for the first-kick amplitude correction. This names the coefficient
shared by the entry-energy and strict-reference filter adapters. -/
def postKickMixedAnalyticCurveNetScheduleCorrectionFactor
    (target : RealTrigPolynomial) (K M N₀ D n r : ℕ)
    (B A W H epsilon expansion _q Lambda s : ℝ) : ℝ :=
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H expansion
  Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 +
    (epsilon + ((r : ℝ) * W +
        postKickMixedAnalyticCurveCommonEnvelope target n r d L B A W H step expansion / 3) *
      (2 * postKickMixedAnalyticCurveCommonApproximationError
          target n r d B A W H step expansion +
      postKickMixedAnalyticCurveCommonLipschitz
          target n r d L B A W H step expansion * (4 / ((n - 1 : ℕ) : ℝ))))

private theorem postKickMixedAnalyticCurveNetScheduleCorrectionFactor_nonneg
    (target : RealTrigPolynomial) (K M N₀ D : ℕ) {n r : ℕ}
    (hn : 2 ≤ n) {B A W H epsilon expansion q Lambda s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) :
    0 ≤ postKickMixedAnalyticCurveNetScheduleCorrectionFactor target K M N₀ D n r
      B A W H epsilon expansion q Lambda s := by
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H expansion
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  let Rnew := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  have hP : 0 ≤ P := by
    exact postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hRnew : 0 ≤ Rnew := by
    dsimp only [Rnew]
    unfold initializationPostFirstKickAnalyticTaylorCoefficientRadius
    exact le_max_of_le_left (mul_nonneg (by positivity) hP)
  have hstep : 0 ≤ step := by
    dsimp only [step, postKickMixedAnalyticCurveCanonicalStep]
    apply div_nonneg
    · have hmax : 0 ≤ max Rnew
          (initializationInitialAnalyticTaylorCoefficientRadius n r H) :=
        le_trans hRnew (le_max_left _ _)
      positivity
    · positivity
  have hLipschitz : 0 ≤ postKickMixedAnalyticCurveCommonLipschitz
      target n r d L B A W H step expansion := by
    unfold postKickMixedAnalyticCurveCommonLipschitz
    apply le_max_of_le_left
    unfold postKickAnalyticCurveGridLipschitz
    apply mul_nonneg
    · apply Finset.sum_nonneg
      intro k hk
      positivity
    · positivity
  have hApproximation : 0 ≤ postKickMixedAnalyticCurveCommonApproximationError
      target n r d B A W H step expansion := by
    unfold postKickMixedAnalyticCurveCommonApproximationError
    apply le_max_of_le_left
    unfold postKickAnalyticCurveGridApproximationError
    positivity
  have hEnvelope : 0 ≤ postKickMixedAnalyticCurveCommonEnvelope
      target n r d L B A W H step expansion := by
    unfold postKickMixedAnalyticCurveCommonEnvelope
    apply le_max_of_le_left
    exact mul_nonneg (by positivity) hP
  have hnminus : 0 < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  unfold postKickMixedAnalyticCurveNetScheduleCorrectionFactor
  dsimp only [d, L, step]
  positivity

/-- The scheduled mixed analytic-net estimate, combined with a cap on the
initial residual, yields the exact `1/16` output-amplitude correction needed
by both sharp entry energy and strict-reference reconstruction. -/
theorem norm_postKickAmplitudeCorrection_le_of_mixedAnalyticCurveNetSchedule
    (target : RealTrigPolynomial) (K M N₀ D : ℕ) {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≠ 0)
    {B A W H epsilon expansion q Lambda s residualCap : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) (hq : 0 ≤ q)
    {z : InitializationCoordinate n r → ℝ}
    (hzMixedScore : z ∈ initializationPostKickMixedNetScoreGoodEvent target n r
      (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
      (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
      (n - 1) B A W H
      (postKickMixedAnalyticCurveCanonicalStep target n r
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        B A W H expansion)
      epsilon expansion q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hresidualCap :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualCap)
    (hamplitudeScale :
      |etaKick n r expansion| * (n : ℝ) *
        postKickMixedAnalyticCurveNetScheduleCorrectionFactor target K M N₀ D n r
          B A W H epsilon expansion q Lambda s * residualCap ≤ 1 / 16) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
      (etaKick n r expansion) z‖ ≤ 1 / 16 := by
  change z ∈ initializationPostKickMixedAnalyticCurveNetGoodEvent target n r
      (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
      (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
      (n - 1) B A W H
      (postKickMixedAnalyticCurveCanonicalStep target n r
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        B A W H expansion) epsilon expansion ∧
    z ∈ initializationPostKickMixedPointScoreGoodEvent target n r q at hzMixedScore
  have hscore : ∀ x ∈ Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q := by
    change z ∈ initializationPostKickMixedPointScoreGoodEvent target n r q
    exact hzMixedScore.2
  have hamp := norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_schedule
    target K M N₀ D hn hr hB hA hW hH hepsilon hq hzMixedScore.1 hscore hs hLambda hkick hold
  have hfactor := postKickMixedAnalyticCurveNetScheduleCorrectionFactor_nonneg
    target K M N₀ D (n := n) (r := r) hn (B := B) (A := A) (W := W) (H := H)
      (epsilon := epsilon) (expansion := expansion) (q := q) (Lambda := Lambda) (s := s)
      hB hA hW hH hepsilon
  calc
    _ ≤ |etaKick n r expansion| * (n : ℝ) *
        postKickMixedAnalyticCurveNetScheduleCorrectionFactor target K M N₀ D n r
          B A W H epsilon expansion q Lambda s *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := by
      simpa [postKickMixedAnalyticCurveNetScheduleCorrectionFactor] using hamp
    _ ≤ |etaKick n r expansion| * (n : ℝ) *
        postKickMixedAnalyticCurveNetScheduleCorrectionFactor target K M N₀ D n r
          B A W H epsilon expansion q Lambda s * residualCap := by
      exact mul_le_mul_of_nonneg_left hresidualCap (by positivity)
    _ ≤ 1 / 16 := hamplitudeScale

/-- Sharp entry plus separate `1/16` bounds on both exact output-block
corrections imply the post-kick loss cap. This is the shared endpoint for
either a pointwise mixed-kernel estimate or the mixed analytic-net renewal
estimate. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_sharpEntry_and_correctionCaps
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (expansion etaInfinity B W : ℝ) (htargetUnit : populationNormSq target.eval = 1)
    (hBcap : B ≤ 1 / 8) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B B W B (etaKick n r expansion))
    (hamplitudeCorrection :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16)
    (hbiasCorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16) :
    initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2 := by
  have htargetNorm : ‖target.evalL2‖ ≤ 1 := by
    rw [RealTrigPolynomial.norm_evalL2_eq_one_of_populationNormSq_eq_one target
      htargetUnit]
  have htargetBias :=
    RealTrigPolynomial.norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
      target B B W B hBcap htargetNorm z hz.1
  have hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target
        (etaKick n r expansion) z‖ ≤ 3 / 4 := le_of_not_gt hz.2
  have hcorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
          (etaKick n r expansion) z‖ +
        ‖initializationPostFirstKickOutputAmplitudeCorrection target
          (etaKick n r expansion) z‖ ≤ 1 / 8 := by
    linarith
  exact initializedMMNNPostEntryLoss_zero_le_two_of_component_norms
    target hn (etaKick n r expansion) etaInfinity z htargetBias hinitialized hcorrection

/-- The literal post-kick filter is the filter frozen at post-entry time zero
of the initialized, concrete scheduled run. -/
theorem initializationPostFirstKickFullActualLowFilter_eq_runEntryFilter
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    initializationPostFirstKickFullActualLowFilter target hn etaKick z hmu =
      positiveRidgeLowFilter
        (populationL2TangentOperator
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) := by
  simp only [initializationPostFirstKickFullActualLowFilter,
    initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero]

/-- The sharp entry event and a mixed-kernel renewal estimate imply the
post-kick loss cap. The empirical amplitude correction is bounded by the
population kernel plus its uniform deviation, avoiding the coarser
coordinatewise entry estimate. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_sharpEntry_and_mixedKernelDeviation
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (expansion etaInfinity B W residualCap populationBound kernelDeviation : ℝ)
    (htargetUnit : populationNormSq target.eval = 1)
    (hBcap : B ≤ 1 / 8)
    {z : InitializationCoordinate n r → ℝ}
    (hresidualCap :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualCap)
    (hpopulationBound : 0 ≤ populationBound)
    (hkernelDeviation : 0 ≤ kernelDeviation)
    (hpopulation : ∀ x y,
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z) x y ≤ populationBound)
    (hdeviation : ∀ x y,
      |postKickMixedCurveCovarianceKernelDeviation
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z) x y| ≤ kernelDeviation)
    (hamplitudeScale :
      |etaKick n r expansion| * (n : ℝ) *
        (populationBound + kernelDeviation) * residualCap ≤ 1 / 16)
    (hbiasCorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16)
    (hz : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B B W B (etaKick n r expansion)) :
    initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2 := by
  have hamp := norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixed_deviation
    hn target expansion z hpopulationBound hkernelDeviation hpopulation hdeviation
  have hamp' :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16 := by
    calc
      _ ≤ |etaKick n r expansion| * (n : ℝ) *
          (populationBound + kernelDeviation) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := hamp
      _ ≤ |etaKick n r expansion| * (n : ℝ) *
          (populationBound + kernelDeviation) * residualCap :=
        mul_le_mul_of_nonneg_left hresidualCap (by positivity)
      _ ≤ 1 / 16 := hamplitudeScale
  exact initializedMMNNPostEntryLoss_zero_le_two_of_sharpEntry_and_correctionCaps
    target hn expansion etaInfinity B W htargetUnit hBcap hz hamp' hbiasCorrection

/-- The joint mixed-net/point-score event and its scheduled separation bound
the first-kick amplitude correction by the named schedule factor. With the
sharp entry event and calibrated residual scalar, this gives the post-kick
loss cap without assuming a pointwise population/deviation split. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_mixedAnalyticCurveNetSchedule
    (target : RealTrigPolynomial) (K M N₀ D : ℕ) {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≠ 0)
    {B A W H epsilon expansion q Lambda s residualCap etaInfinity : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) (hq : 0 ≤ q)
    {z : InitializationCoordinate n r → ℝ}
    (hzMixedScore : z ∈ initializationPostKickMixedNetScoreGoodEvent target n r
      (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
      (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
      (n - 1) B A W H
      (postKickMixedAnalyticCurveCanonicalStep target n r
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        B A W H expansion)
      epsilon expansion q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hresidualCap :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualCap)
    (htargetUnit : populationNormSq target.eval = 1) (hBcap : B ≤ 1 / 8)
    (hbiasCorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16)
    (hzEntry : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B B W B (etaKick n r expansion))
    (hamplitudeScale :
      |etaKick n r expansion| * (n : ℝ) *
        postKickMixedAnalyticCurveNetScheduleCorrectionFactor target K M N₀ D n r
          B A W H epsilon expansion q Lambda s * residualCap ≤ 1 / 16) :
    initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2 := by
  have hamp' := norm_postKickAmplitudeCorrection_le_of_mixedAnalyticCurveNetSchedule
    target K M N₀ D hn hr hB hA hW hH hepsilon hq hzMixedScore hs hLambda hkick hold
      hresidualCap hamplitudeScale
  exact initializedMMNNPostEntryLoss_zero_le_two_of_sharpEntry_and_correctionCaps
    target (by omega) expansion etaInfinity B W htargetUnit hBcap hzEntry hamp'
    hbiasCorrection

/-- The reconstruction budget yields exactly the entry-filter premise of
`ScheduledMMNNRun.capture_or_populationGradient_pl_of_fixedFilterBudgets`
for the initialized concrete run. -/
theorem InitializationPostFirstKickStrictReferenceCondition.run_entryFilter_le
    {n r M : ℕ} {target : RealTrigPolynomial} {etaKick etaInfinity tau mu : ℝ}
    {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target etaKick M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) {delta eps residualUpper : ℝ}
    (hdelta : 0 ≤ delta)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target etaKick z‖ ≤
      residualUpper)
    (hscalar : delta * residualUpper ≤ Real.sqrt eps / 32) :
    ‖positiveRidgeLowFilter
        (populationL2TangentOperator
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          (initializedPopulationGradientRun target etaKick etaInfinity z).target.continuous_eval)‖ ≤
      Real.sqrt eps / 32 := by
  simpa only [initializationPostFirstKickFullActualLowFilter,
    initializationPostFirstKickOutputResidual,
    initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero] using
    condition.norm_fullActualEntryLowFilter_le hn hz hsmall hdelta hparametrix
      hresidualUpper hscalar

/-- The numerical smooth-filter estimate transports to the exact time-zero
residual premise of the scheduled smooth capture-or-PL theorem.  For the
initialized concrete run, post-entry index zero is precisely the first
simultaneous-gradient kick, so no separate run-entry residual assumption is
needed. -/
theorem InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le
    {n r M : ℕ} {target : RealTrigPolynomial} {etaKick etaInfinity tau mu : ℝ}
    {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target etaKick M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) {delta eps residualUpper : ℝ}
    (hdelta : 0 ≤ delta)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target etaKick z‖ ≤
      residualUpper)
    (hscalar : delta * residualUpper ≤ Real.sqrt eps / 32)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi) :
    ‖normalizedTangentSmoothSpectralLowFilter
        (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        chi mu
        (simultaneousGDResidualL2
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          (initializedPopulationGradientRun target etaKick etaInfinity z).target
          (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)‖ ≤
      Real.sqrt eps / 16 := by
  simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero, simultaneousGDResidualL2,
    initializationPostFirstKickOutputResidual] using
    condition.norm_fullActualSmoothEntryLowFilter_le hn hz hsmall hdelta hparametrix
      hresidualUpper hscalar chi hcut

/-- Paper-facing smooth-filter entry estimate: the sharp three component
bounds give the residual cap, and the selected half-sized reconstruction
scale supplies the scalar estimate.  This is stated directly for the exact
post-entry iterate of the initialized run. -/
theorem InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le_of_entry_components
    {n r M : ℕ} {target : RealTrigPolynomial}
    {etaKick etaInfinity tau mu eps delta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target etaKick M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) (heps : 0 < eps)
    (hdelta : 0 ≤ delta)
    (hdeltaScale : delta ≤ Real.sqrt eps / 128)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta)
    (htargetBias :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8)
    (hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ ≤ 3 / 4)
    (hcorrections :
      ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
        ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤ 1 / 8)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi) :
    ‖normalizedTangentSmoothSpectralLowFilter
        (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        chi mu
        (simultaneousGDResidualL2
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          (initializedPopulationGradientRun target etaKick etaInfinity z).target
          (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)‖ ≤
      Real.sqrt eps / 32 := by
  simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero, simultaneousGDResidualL2,
    initializationPostFirstKickOutputResidual] using
    condition.norm_fullActualSmoothEntryLowFilter_le_of_entry_components
      hn hz hsmall heps hdelta hdeltaScale hparametrix htargetBias hinitialized
      hcorrections chi hcut

namespace InitializationPostFirstKickStrictReferenceCondition

/-- Strict-reference half-ridge and sharp-entry events give the smooth entry
filter once the exact output-amplitude correction has already been bounded.
This is the interface used by the mixed-curve renewal estimate: it lets that
result hand over one norm bound, without repeating its population/deviation
decomposition here. -/
theorem run_smoothEntryFilter_le_of_halfRidge_and_amplitudeCorrectionCap
    {n r M : ℕ} {target : RealTrigPolynomial}
    {expansion tau mu covarianceError etaInfinity epsilon delta zeta : ℝ}
    {hmu : 0 < mu}
    {B A W H fullRadius complementRadius threshold : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius) mu⁻¹ covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (hW : 0 ≤ W) (htau : 0 < tau)
    (hsmall : covarianceError ≤ mu / 2)
    (htargetUnit : populationNormSq target.eval = 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hBcap : B ≤ 1 / 8)
    {z : InitializationCoordinate n r → ℝ}
    (hzRidge : z ∈ initializationPostKickStrictReferenceHalfRidgeGoodEvent
      condition B A W H fullRadius complementRadius threshold)
    (hzEntry : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B B W B (etaKick n r expansion))
    (hamplitudeCorrection :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16)
    (hbiasCorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16)
    (huncaptured : epsilon <
      populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion)) target.eval)
    (hledgerBudget :
      16 * (2 * target.coefficientSum ^ 2) + 8 * (mu * threshold) +
        16 * ((fullRadius + complementRadius) / tau) ^ 2 +
        16 * (((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius))))) ^ 2 +
        32 * B ^ 2 +
        8 * (|etaKick n r expansion| *
          (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
        8 * (|etaKick n r expansion| *
          ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 ≤ zeta ^ 2 / 2)
    (hzeta : 0 ≤ zeta) (heps : 0 < epsilon) (hdelta : 0 ≤ delta)
    (hdeltaScale : delta ≤ Real.sqrt epsilon / 128)
    (hreconstructionBudget :
      2 * zeta * 2 + 2 * zeta ^ 2 ≤ 2 * delta ^ 2 * epsilon)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi) :
    ‖normalizedTangentSmoothSpectralLowFilter
      (initializedPopulationGradientRun target (etaKick n r expansion)
        etaInfinity z).fixed
      ((initializedPopulationGradientRun target (etaKick n r expansion)
        etaInfinity z).postEntryTrajectory 0)
      chi mu
      (simultaneousGDResidualL2
        (initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).fixed
        (initializedPopulationGradientRun target (etaKick n r expansion)
          etaInfinity z).target
        (initializedPopulationGradientRun target (etaKick n r expansion)
          etaInfinity z).postEntryTrajectory 0)‖ ≤ Real.sqrt epsilon / 32 := by
  have hledger :=
    mem_initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent_of_mem_halfRidgeGoodEvent
      expansion condition hreference hn B A W H fullRadius complementRadius threshold hB hA hW
      htau hledgerBudget hzRidge
  have htargetNorm : ‖target.evalL2‖ ≤ 1 := by
    rw [RealTrigPolynomial.norm_evalL2_eq_one_of_populationNormSq_eq_one target
      htargetUnit]
  have htargetBias :=
    RealTrigPolynomial.norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
      target B B W B hBcap htargetNorm z hzEntry.1
  have hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target
        (etaKick n r expansion) z‖ ≤ 3 / 4 := le_of_not_gt hzEntry.2
  have hcorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
          (etaKick n r expansion) z‖ +
        ‖initializationPostFirstKickOutputAmplitudeCorrection target
          (etaKick n r expansion) z‖ ≤ 1 / 8 := by
    linarith
  have hresidualUpper :
      ‖initializationPostFirstKickOutputResidual target (etaKick n r expansion) z‖ ≤ 2 :=
    initializationPostFirstKickOutputResidual_norm_le_two_of_component_norms
      target hn (etaKick n r expansion) z htargetBias hinitialized hcorrection
  have hnormSq :
      ‖initializationPostFirstKickOutputResidual target (etaKick n r expansion) z‖ ^ 2 =
        2 * populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) (etaKick n r expansion)) target.eval := by
    dsimp only [initializationPostFirstKickOutputResidual]
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss _ _ target.continuous_eval
  have hresidualFloor :
      Real.sqrt (2 * epsilon) ≤
        ‖initializationPostFirstKickOutputResidual target (etaKick n r expansion) z‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [hnormSq]
    nlinarith
  have hfloorNonneg : 0 ≤ Real.sqrt (2 * epsilon) := Real.sqrt_nonneg _
  have hreconstructionBudget' :
      2 * zeta * 2 + 2 * zeta ^ 2 ≤
        delta ^ 2 * (Real.sqrt (2 * epsilon)) ^ 2 := by
    calc
      _ ≤ 2 * delta ^ 2 * epsilon := hreconstructionBudget
      _ = delta ^ 2 * (Real.sqrt (2 * epsilon)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        ring
  have hparametrix := condition.hasRidgeReconstructionBudget_of_memHalfRidgeLedger
    hn hzeta hledger hresidualUpper hfloorNonneg hresidualFloor hreconstructionBudget'
  exact condition.run_smoothEntryFilter_le_of_entry_components
    hn hzRidge.1 hsmall heps hdelta hdeltaScale hparametrix htargetBias hinitialized
    hcorrection chi hcut

end InitializationPostFirstKickStrictReferenceCondition

/-- The common strict-reference half-ridge and sharp entry-energy events give
the literal smooth entry filter. The output-amplitude correction is split
into the population renewal term and empirical mixed-kernel deviation. On
the uncaptured branch, the exact loss-residual identity supplies the floor. -/
theorem InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le_of_halfRidge_and_mixedKernelDeviation
    {n r M : ℕ} {target : RealTrigPolynomial}
    {expansion tau mu covarianceError etaInfinity epsilon delta zeta
      residualCap populationBound kernelDeviation : ℝ}
    {hmu : 0 < mu}
    {B A W H fullRadius complementRadius threshold : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius) mu⁻¹ covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (hW : 0 ≤ W) (htau : 0 < tau)
    (hsmall : covarianceError ≤ mu / 2)
    (htargetUnit : populationNormSq target.eval = 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hBcap : B ≤ 1 / 8)
    {z : InitializationCoordinate n r → ℝ}
    (hzRidge : z ∈ initializationPostKickStrictReferenceHalfRidgeGoodEvent
      condition B A W H fullRadius complementRadius threshold)
    (hzEntry : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B B W B (etaKick n r expansion))
    (hresidualCap :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualCap)
    (hpopulationBound : 0 ≤ populationBound) (hkernelDeviation : 0 ≤ kernelDeviation)
    (hpopulation : ∀ x y,
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z) x y ≤ populationBound)
    (hdeviation : ∀ x y,
      |postKickMixedCurveCovarianceKernelDeviation
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z) x y| ≤ kernelDeviation)
    (hamplitudeScale :
      |etaKick n r expansion| * (n : ℝ) * (populationBound + kernelDeviation) *
        residualCap ≤ 1 / 16)
    (hbiasCorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16)
    (huncaptured : epsilon <
      populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion)) target.eval)
    (hledgerBudget :
      16 * (2 * target.coefficientSum ^ 2) + 8 * (mu * threshold) +
        16 * ((fullRadius + complementRadius) / tau) ^ 2 +
        16 * (((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius))))) ^ 2 +
        32 * B ^ 2 +
        8 * (|etaKick n r expansion| *
          (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
        8 * (|etaKick n r expansion| *
          ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 ≤ zeta ^ 2 / 2)
    (hzeta : 0 ≤ zeta) (heps : 0 < epsilon) (hdelta : 0 ≤ delta)
    (hdeltaScale : delta ≤ Real.sqrt epsilon / 128)
    (hreconstructionBudget :
      2 * zeta * 2 + 2 * zeta ^ 2 ≤ 2 * delta ^ 2 * epsilon)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi) :
    ‖normalizedTangentSmoothSpectralLowFilter
      (initializedPopulationGradientRun target (etaKick n r expansion)
        etaInfinity z).fixed
      ((initializedPopulationGradientRun target (etaKick n r expansion)
        etaInfinity z).postEntryTrajectory 0)
      chi mu
      (simultaneousGDResidualL2
        (initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).fixed
        (initializedPopulationGradientRun target (etaKick n r expansion)
          etaInfinity z).target
        (initializedPopulationGradientRun target (etaKick n r expansion)
          etaInfinity z).postEntryTrajectory 0)‖ ≤ Real.sqrt epsilon / 32 := by
  have hamp := norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixed_deviation
    hn target expansion z hpopulationBound hkernelDeviation hpopulation hdeviation
  have hamp' :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16 := by
    calc
      _ ≤ |etaKick n r expansion| * (n : ℝ) *
          (populationBound + kernelDeviation) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := hamp
      _ ≤ |etaKick n r expansion| * (n : ℝ) *
          (populationBound + kernelDeviation) * residualCap := by
        exact mul_le_mul_of_nonneg_left hresidualCap (by positivity)
      _ ≤ 1 / 16 := hamplitudeScale
  exact condition.run_smoothEntryFilter_le_of_halfRidge_and_amplitudeCorrectionCap
    hreference hn hW htau hsmall htargetUnit hB hA hBcap hzRidge hzEntry hamp'
    hbiasCorrection huncaptured hledgerBudget hzeta heps hdelta hdeltaScale
    hreconstructionBudget chi hcut

/-- The joint mixed-net/point-score event directly supplies the correction
cap used by strict-reference reconstruction. Together with the half-ridge and
sharp-entry events, it gives the capture record's smooth-filter field. -/
theorem InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le_of_halfRidge_and_mixedAnalyticCurveNetSchedule
    {n r Mref K Mnet N₀ Dnet : ℕ} {target : RealTrigPolynomial}
    {expansion tau mu covarianceError etaInfinity epsilon delta zeta residualCap
      epsilonNet q Lambda s : ℝ} {hmu : 0 < mu}
    {B A W H fullRadius complementRadius threshold : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) Mref tau mu hmu
        (initializationPostKickStrictReferenceHilbertGoodEvent n r Mref B A W H tau
          fullRadius complementRadius) mu⁻¹ covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hnlarge : 2 ≤ n) (hr : r ≠ 0)
    (hW : 0 ≤ W) (htau : 0 < tau)
    (hsmall : covarianceError ≤ mu / 2)
    (htargetUnit : populationNormSq target.eval = 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hH : 0 ≤ H) (hBcap : B ≤ 1 / 8)
    {z : InitializationCoordinate n r → ℝ}
    (hzMixedScore : z ∈ initializationPostKickMixedNetScoreGoodEvent target n r
      (analyticCurveNetTaylorDegree (K + Mnet + N₀ + Dnet + 2) n)
      (analyticCurveNetPolynomialGridParameter (K + Mnet + 2) n)
      (n - 1) B A W H
      (postKickMixedAnalyticCurveCanonicalStep target n r
        (analyticCurveNetPolynomialGridParameter (K + Mnet + 2) n)
        B A W H expansion)
      epsilonNet expansion q)
    (hq : 0 ≤ q) (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hepsilonNet : 0 ≤ epsilonNet)
    (hresidualCap :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualCap)
    (hamplitudeScale :
      |etaKick n r expansion| * (n : ℝ) *
        postKickMixedAnalyticCurveNetScheduleCorrectionFactor target K Mnet N₀ Dnet n r
          B A W H epsilonNet expansion q Lambda s * residualCap ≤ 1 / 16)
    (hzRidge : z ∈ initializationPostKickStrictReferenceHalfRidgeGoodEvent
      condition B A W H fullRadius complementRadius threshold)
    (hzEntry : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B B W B (etaKick n r expansion))
    (hbiasCorrection :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16)
    (huncaptured : epsilon <
      populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion)) target.eval)
    (hledgerBudget :
      16 * (2 * target.coefficientSum ^ 2) + 8 * (mu * threshold) +
        16 * ((fullRadius + complementRadius) / tau) ^ 2 +
        16 * (((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius))))) ^ 2 +
        32 * B ^ 2 +
        8 * (|etaKick n r expansion| *
          (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
        8 * (|etaKick n r expansion| *
          ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 ≤ zeta ^ 2 / 2)
    (hzeta : 0 ≤ zeta) (heps : 0 < epsilon) (hdelta : 0 ≤ delta)
    (hdeltaScale : delta ≤ Real.sqrt epsilon / 128)
    (hreconstructionBudget :
      2 * zeta * 2 + 2 * zeta ^ 2 ≤ 2 * delta ^ 2 * epsilon)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi) :
    ‖normalizedTangentSmoothSpectralLowFilter
      (initializedPopulationGradientRun target (etaKick n r expansion)
        etaInfinity z).fixed
      ((initializedPopulationGradientRun target (etaKick n r expansion)
        etaInfinity z).postEntryTrajectory 0)
      chi mu
      (simultaneousGDResidualL2
        (initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).fixed
        (initializedPopulationGradientRun target (etaKick n r expansion)
          etaInfinity z).target
        (initializedPopulationGradientRun target (etaKick n r expansion)
          etaInfinity z).postEntryTrajectory 0)‖ ≤ Real.sqrt epsilon / 32 := by
  have hn : n ≠ 0 := by omega
  have hamp := norm_postKickAmplitudeCorrection_le_of_mixedAnalyticCurveNetSchedule
    target K Mnet N₀ Dnet hnlarge hr hB hA hW hH hepsilonNet hq hzMixedScore hs hLambda
      hkick hold hresidualCap hamplitudeScale
  exact condition.run_smoothEntryFilter_le_of_halfRidge_and_amplitudeCorrectionCap
    hreference hn hW htau hsmall htargetUnit hB hA hBcap hzRidge hzEntry hamp
    hbiasCorrection huncaptured hledgerBudget hzeta heps hdelta hdeltaScale
    hreconstructionBudget chi hcut

#print axioms InitializationPostFirstKickStrictReferenceCondition.run_entryFilter_le
#print axioms norm_postKickAmplitudeCorrection_le_of_mixedAnalyticCurveNetSchedule
#print axioms initializedMMNNPostEntryLoss_zero_le_two_of_sharpEntry_and_mixedKernelDeviation
#print axioms initializedMMNNPostEntryLoss_zero_le_two_of_mixedAnalyticCurveNetSchedule
#print axioms InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le
#print axioms InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le_of_entry_components
#print axioms InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le_of_halfRidge_and_amplitudeCorrectionCap
#print axioms InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le_of_halfRidge_and_mixedKernelDeviation
#print axioms InitializationPostFirstKickStrictReferenceCondition.run_smoothEntryFilter_le_of_halfRidge_and_mixedAnalyticCurveNetSchedule

end

end MMNNTrain
