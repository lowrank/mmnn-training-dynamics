import MMNNTrain.PositiveRidgeLowFilterWidthOrder
import MMNNTrain.InitializationPostKickStrictReferenceRationalFilterEntry
import MMNNTrain.InitializationPostKickSharpEntryEnergyAssembly

/-!
# Numerical entry low-filter bound for the full actual tangent operator

The strict-reference reconstruction budget and a residual upper cap supply
the absolute fixed-filter threshold used by actual moving-kernel PL.  The
scalar inequality converting a relative budget to `sqrt(eps)/32` remains
explicit.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The fixed rational low filter of the literal post-kick, four-block
population tangent operator, with its ridge scaled by the width. -/
noncomputable def initializationPostFirstKickFullActualLowFilter
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  positiveRidgeLowFilter
    (populationL2TangentOperator (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) eta))
    (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) eta))
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)

/-- A strict-reference reconstruction budget and a concrete residual upper
cap yield the absolute `sqrt(eps)/32` entry low-filter threshold for the
full actual tangent operator. -/
theorem InitializationPostFirstKickStrictReferenceCondition.norm_fullActualEntryLowFilter_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) {delta eps residualUpper : ℝ}
    (hdelta : 0 ≤ delta)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤
      residualUpper)
    (hscalar : delta * residualUpper ≤ Real.sqrt eps / 32) :
    ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu
      (initializationPostFirstKickOutputResidual target eta z)‖ ≤
      Real.sqrt eps / 32 := by
  obtain ⟨h, remainder, hreconstruct, hbudget⟩ := hparametrix
  let v := initializationPostFirstKickOutputResidual target eta z
  have hfilterSq :
      ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu v‖ ^ 2 ≤
        delta ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
        simpa only [initializationPostFirstKickFullActualLowFilter, v] using
          condition.sq_norm_fullActualLowFilter_le_of_reference_reconstruction
            hn hz hsmall v h remainder hreconstruct
      _ ≤ delta ^ 2 * ‖v‖ ^ 2 := hbudget
  have hfilter :
      ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu v‖ ≤
        delta * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hdelta (norm_nonneg _))).mp
    simpa only [mul_pow] using hfilterSq
  calc
    ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu v‖ ≤
        delta * ‖v‖ := hfilter
    _ ≤ delta * residualUpper := mul_le_mul_of_nonneg_left hresidualUpper hdelta
    _ ≤ Real.sqrt eps / 32 := hscalar

/-- The same strict-reference entry reconstruction directly controls the
manuscript's compactly supported smooth low filter.  Resolvent order transfers
the output-covariance estimate to the full tangent operator; the cutoff
resolvent lemma costs a factor `3`, absorbed by the paper's `1/32` entry
margin. -/
theorem InitializationPostFirstKickStrictReferenceCondition.norm_fullActualSmoothEntryLowFilter_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) {delta eps residualUpper : ℝ}
    (hdelta : 0 ≤ delta)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤
      residualUpper)
    (hscalar : delta * residualUpper ≤ Real.sqrt eps / 32)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi) :
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta)
        chi mu (initializationPostFirstKickOutputResidual target eta z)‖ ≤
      Real.sqrt eps / 16 := by
  obtain ⟨h, remainder, hreconstruct, hbudget⟩ := hparametrix
  let fixed := (decodeInitialization z).1
  let entry := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval) eta
  let v := initializationPostFirstKickOutputResidual target eta z
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  have hresolvent := condition.outputRidgeResolvent_quadratic_le_of_reference_reconstruction
    hn hz hsmall v h remainder hreconstruct
  have hresolventEq :
      positiveRidgeResolvent
        (initializationPostFirstKickOutputFeatureCovariance target eta z)
        (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg
          target eta z) hmu =
        initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
          target eta z mu hmu := by
    simpa only [← finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
      target hn, initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent, T] using
      positiveRidgeResolvent_finiteSourceFeatureCovariance_eq_finiteRankCovarianceResolvent
        T (finiteSourceFeatureCovariance_quadratic_nonneg T) hmu
  have horder := positiveRidgeResolvent_quadratic_antitone
    (initializationPostFirstKickOutputFeatureCovariance target eta z)
    (normalizedL2TangentOperator fixed entry)
    (normalizedOutputFeatureCovariance_isSelfAdjoint fixed entry)
    (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg target eta z)
    (normalizedL2TangentOperator_quadratic_nonneg fixed entry)
    (normalizedOutputFeatureCovariance_quadratic_le_normalizedL2TangentOperator
      fixed entry) hmu v
  have horderOutput :
      inner ℝ
          (positiveRidgeResolvent (normalizedL2TangentOperator fixed entry)
            (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu v) v ≤
        inner ℝ
          (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
            target eta z mu hmu v) v := by
    simpa only [hresolventEq] using horder
  have hfilterSq :
      ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu v‖ ^ 2 ≤
        3 * (delta ^ 2 * ‖v‖ ^ 2) := by
    calc
      _ ≤ 3 * mu * inner ℝ
          (positiveRidgeResolvent (normalizedL2TangentOperator fixed entry)
            (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu v) v :=
        normalizedTangentSmoothSpectralLowFilter_sq_norm_le_resolvent_quadratic
          fixed entry chi hcut hmu v
      _ ≤ 3 * (2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) +
            4 * ‖remainder‖ ^ 2) := by
        have hresolventOrder :
            mu * inner ℝ
              (positiveRidgeResolvent (normalizedL2TangentOperator fixed entry)
                (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu v) v ≤
              mu * inner ℝ
                (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
                  target eta z mu hmu v) v := by
          exact mul_le_mul_of_nonneg_left horderOutput hmu.le
        nlinarith [hresolvent, hresolventOrder]
      _ ≤ 3 * (delta ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbudget (by norm_num)
  have hboundSq :
      ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu v‖ ^ 2 ≤
        (2 * (delta * ‖v‖)) ^ 2 := by
    nlinarith [hfilterSq, sq_nonneg (delta * ‖v‖)]
  have hbound :
      ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu v‖ ≤
      2 * delta * ‖v‖ := by
    have hbound' :
        ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu v‖ ≤
          2 * (delta * ‖v‖) :=
      (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg hdelta (norm_nonneg _)))).mp
        hboundSq
    calc
      _ ≤ 2 * (delta * ‖v‖) := hbound'
      _ = 2 * delta * ‖v‖ := by ring
  calc
    _ ≤ 2 * delta * ‖v‖ := hbound
    _ ≤ 2 * delta * residualUpper :=
      mul_le_mul_of_nonneg_left hresidualUpper (mul_nonneg (by norm_num) hdelta)
    _ ≤ Real.sqrt eps / 16 := by nlinarith [hscalar]

/-- The concrete target parametrix controls the target/bias component after
it is passed through the fixed low filter of the full four-block tangent
operator.  The initialized-field and update components are deliberately not
included here: they require their own entry-tail estimates. -/
theorem InitializationPostFirstKickStrictReferenceCondition.sq_norm_fullActualTargetBiasLowFilter_le_targetParametrix
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hr : r ≠ 0) (expansion : ℝ)
    {lower upper scale cutoff : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (populationError : ℝ)
    (hpopulationError : ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
          populationError)
    (hsmall : covarianceError ≤ mu / 2) :
    ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu
        (initializationPostFirstKickTargetBiasResidual target z)‖ ^ 2 ≤
      2 * mu *
          (target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
            hr expansion hlower hupper hscale hcutoff hzLower hzUpper *
            ‖initializationPostFirstKickTargetBiasResidual target z‖) *
          ((1 + (target.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr expansion hlower hupper hscale hcutoff hzLower hzUpper +
            (populationError + covarianceError) *
              target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
                hr expansion hlower hupper hscale hcutoff hzLower hzUpper)) *
            ‖initializationPostFirstKickTargetBiasResidual target z‖) +
        4 * ((target.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr expansion hlower hupper hscale hcutoff hzLower hzUpper +
            (populationError + covarianceError) *
              target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
                hr expansion hlower hupper hscale hcutoff hzLower hzUpper) *
            ‖initializationPostFirstKickTargetBiasResidual target z‖) ^ 2 := by
  have htarget :
      initializationPostFirstKickTargetBiasResidual target z ∈ target.targetL2Subspace := by
    change (decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2 -
      target.evalL2 ∈ target.targetL2Subspace
    simpa only [one_smul] using
      target.smul_oneL2_sub_smul_evalL2_mem_targetL2Subspace
        (decodeInitialization z).2.outputBias 1
  have hquadratic := condition.outputRidgeQuadratic_le_targetParametrix
    hn hr expansion hlower hupper hscale hcutoff hz hzLower hzUpper hcenteredEnergy
    populationError hpopulationError hsmall
    (initializationPostFirstKickTargetBiasResidual target z) htarget
  calc
    ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu
        (initializationPostFirstKickTargetBiasResidual target z)‖ ^ 2 ≤
      mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
          target eta z mu hmu (initializationPostFirstKickTargetBiasResidual target z))
        (initializationPostFirstKickTargetBiasResidual target z) := by
          exact sq_norm_postFirstKickFullActualLowFilter_le_outputRidgeQuadratic
            target hn eta z hmu (initializationPostFirstKickTargetBiasResidual target z)
    _ ≤ _ := hquadratic

/-- Exact four-term residual assembly for the full-tangent low filter.  The
target term can be discharged by
`sq_norm_fullActualTargetBiasLowFilter_le_targetParametrix`; the filtered
initialized-field tail and the small-update scalar bound remain explicit. -/
theorem initializationPostFirstKickFullActualLowFilter_le_of_energySplit_component_bounds
    {n r : ℕ} {target : RealTrigPolynomial} {eta mu eps : ℝ} {hmu : 0 < mu}
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ}
    (htarget :
      ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu
        (initializationPostFirstKickTargetBiasResidual target z)‖ ≤ Real.sqrt eps / 96)
    (hfield :
      ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu
        (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖ ≤
          Real.sqrt eps / 96)
    (hcorrections :
      ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ +
        ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ≤
          Real.sqrt eps / 96) :
    ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu
        (initializationPostFirstKickOutputResidual target eta z)‖ ≤ Real.sqrt eps / 32 := by
  let P := initializationPostFirstKickFullActualLowFilter target hn eta z hmu
  have hP : ‖P‖ ≤ 1 := by
    dsimp only [P, initializationPostFirstKickFullActualLowFilter]
    exact positiveRidgeLowFilter_opNorm_le_one
      (populationL2TangentOperator (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta))
      (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta))
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
  have hsplit := initializationPostFirstKickOutputResidual_eq_energySplit
    target hn eta z
  have hlinear :
      P (initializationPostFirstKickOutputResidual target eta z) =
        P (initializationPostFirstKickTargetBiasResidual target z) +
          P (initializationPostFirstKickOutputInitialAmplitudeField target eta z) -
            P (initializationPostFirstKickOutputBiasCorrection target eta z) -
              P (initializationPostFirstKickOutputAmplitudeCorrection target eta z) := by
    rw [hsplit]
    simp only [map_add, map_sub]
  have hcontract (f : Lp ℝ 2 normalizedIntervalMeasure) : ‖P f‖ ≤ ‖f‖ := by
    calc
      ‖P f‖ ≤ ‖P‖ * ‖f‖ := P.le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  have hbias := hcontract (initializationPostFirstKickOutputBiasCorrection target eta z)
  have hamplitude := hcontract (initializationPostFirstKickOutputAmplitudeCorrection target eta z)
  rw [hlinear]
  calc
    ‖P (initializationPostFirstKickTargetBiasResidual target z) +
        P (initializationPostFirstKickOutputInitialAmplitudeField target eta z) -
          P (initializationPostFirstKickOutputBiasCorrection target eta z) -
            P (initializationPostFirstKickOutputAmplitudeCorrection target eta z)‖ ≤
      ‖P (initializationPostFirstKickTargetBiasResidual target z)‖ +
        ‖P (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖ +
          ‖P (initializationPostFirstKickOutputBiasCorrection target eta z)‖ +
            ‖P (initializationPostFirstKickOutputAmplitudeCorrection target eta z)‖ := by
      calc
        _ ≤
          ‖P (initializationPostFirstKickTargetBiasResidual target z) +
            P (initializationPostFirstKickOutputInitialAmplitudeField target eta z) -
              P (initializationPostFirstKickOutputBiasCorrection target eta z)‖ +
                ‖P (initializationPostFirstKickOutputAmplitudeCorrection target eta z)‖ :=
          norm_sub_le _ _
        _ ≤
          (‖P (initializationPostFirstKickTargetBiasResidual target z) +
              P (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖ +
            ‖P (initializationPostFirstKickOutputBiasCorrection target eta z)‖) +
              ‖P (initializationPostFirstKickOutputAmplitudeCorrection target eta z)‖ := by
          gcongr
          exact norm_sub_le _ _
        _ ≤ _ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (Real.sqrt eps / 96 + Real.sqrt eps / 96) +
        (‖initializationPostFirstKickOutputBiasCorrection target eta z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖) := by
      have hfirst := add_le_add htarget hfield
      have hsecond := add_le_add hbias hamplitude
      linarith
    _ ≤ Real.sqrt eps / 96 + Real.sqrt eps / 96 + Real.sqrt eps / 96 := by
      gcongr
    _ = Real.sqrt eps / 32 := by ring

#print axioms InitializationPostFirstKickStrictReferenceCondition.norm_fullActualEntryLowFilter_le
#print axioms InitializationPostFirstKickStrictReferenceCondition.norm_fullActualSmoothEntryLowFilter_le

end

end MMNNTrain
