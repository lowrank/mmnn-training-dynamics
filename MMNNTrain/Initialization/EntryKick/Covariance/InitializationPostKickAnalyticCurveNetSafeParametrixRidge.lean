import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickAnalyticCurveNetParametrixRidge
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickNormalizedOutputCovarianceParametrixRidge
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceExact
import MMNNTrain.Initialization.Trajectory.InitializationTargetRidgeStoppedBallRelativeTransport
import MMNNTrain.Model.Target.TargetConstantModeProjection

/-!
# Analytic-net ridge with an automatically positive parametrix bound

Adding one to the calibrated hard-cutoff parametrix norm gives a strictly
positive majorant.  This removes the separate positivity premise from the
normalized covariance ridge and its stopped-ball consequence, at the cost of
the stronger smallness budget using the safe majorant.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The safe hard-cutoff parametrix norm bound. -/
def initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) : ℝ :=
  1 + initializationPostFirstKickTargetHardCutoffParametrixNormConstant
    hr target expansion hlower hupper hscale hd hzLower hzUpper

theorem initializationPostFirstKickTargetHardCutoffParametrixNormConstant_nonneg
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    0 ≤ initializationPostFirstKickTargetHardCutoffParametrixNormConstant
      hr target expansion hlower hupper hscale hd hzLower hzUpper := by
  unfold initializationPostFirstKickTargetHardCutoffParametrixNormConstant
  positivity

theorem initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant_pos
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    0 < initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
      hr target expansion hlower hupper hscale hd hzLower hzUpper := by
  unfold initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
  have hnonneg := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant_nonneg
    hr expansion hlower hupper hscale hd hzLower hzUpper
  linarith

/-- The calibrated population parametrix gives the normalized empirical
covariance ridge with safe denominator `1 + B`, requiring no positivity
premise for the original norm constant. -/
theorem quadratic_lower_on_targetL2Subspace_of_calibratedSafeHardCutoffParametrix_normalizedOutputCovariance
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d η : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (hη : 0 ≤ η)
    (hbudget :
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper +
        η * initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper < 1)
    (hoperatorError :
      ‖normalizedOutputFeatureCovariance fixed parameters -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ η)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper +
        η * initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper)) ^ 2 /
      (initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper) ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f := by
  let population := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
  let Q := initializationPostFirstKickTargetHardCutoffParametrixOperator
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let ε := initializationPostFirstKickTargetHardCutoffDefectConstant
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let B := initializationPostFirstKickTargetHardCutoffParametrixNormConstant
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let safeB := initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  have hB : 0 ≤ B := by
    exact target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant_nonneg
      hr expansion hlower hupper hscale hd hzLower hzUpper
  have hsafeB : 0 < safeB := by
    exact target.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant_pos
      hr expansion hlower hupper hscale hd hzLower hzUpper
  apply target.quadratic_lower_on_targetL2Subspace_of_populationParametrix_normalizedOutputCovariance
    hn fixed parameters population Q (ε := ε) (η := η) (B := safeB) (by
      dsimp only [ε, initializationPostFirstKickTargetHardCutoffDefectConstant]
      positivity) hη hsafeB (by simpa only [ε, safeB] using hbudget) _ (by
        simpa only [population] using hoperatorError) _ f hf
  · intro v hv
    rcases target.exists_centeredTargetL2Synthesis_eq_of_mem hv with ⟨a, b, rfl⟩
    dsimp only [Q, population]
    rw [target.initializationPostFirstKickTargetHardCutoffParametrixOperator_synthesis
      hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy.ne']
    rw [← target.affineTargetL2_sub_cosine_synthesis]
    rw [← initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
      hr target expansion hlower hupper hscale hd hzLower hzUpper]
    simpa only [ε, target.affineTargetL2_sub_cosine_synthesis] using
      target.norm_initializationPostFirstKick_targetHardCutoffDefect_le
        hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy (a := a) (b := b)
  · intro v hv
    have hraw : ‖Q v‖ ≤ B * ‖v‖ := by
      simpa only [Q, B] using
        target.norm_initializationPostFirstKick_targetHardCutoffParametrix_le
          hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy v hv
    apply hraw.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    dsimp only [safeB, initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant]
    dsimp only [B]
    linarith

/-- The same literal hard-cutoff reconstruction supplies norm and defect
bounds for every target, including the constant-target degeneration. -/
theorem norm_and_defect_safeHardCutoffParametrix_le_allTargets
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    let Q := initializationPostFirstKickTargetHardCutoffParametrixOperator
      hr target expansion hlower hupper hscale hd hzLower hzUpper
    ‖Q f‖ ≤ initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖ ∧
      ‖f - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) (Q f)‖ ≤
        initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖ := by
  let population := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
  let Q := initializationPostFirstKickTargetHardCutoffParametrixOperator
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let ε := initializationPostFirstKickTargetHardCutoffDefectConstant
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let safeB := initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  change ‖Q f‖ ≤ safeB * ‖f‖ ∧ ‖f - population (Q f)‖ ≤ ε * ‖f‖
  by_cases henergy : target.centeredTargetL2Energy = 0
  · let q0 := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
      (a := 1) (b := 0) hr target expansion hlower hupper hscale hd hzLower hzUpper
    let defect0 := initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := 1) (b := 0) hr target expansion hlower hupper hscale hd hzLower hzUpper
    have hε : ε = ‖defect0‖ := by
      simp [ε, initializationPostFirstKickTargetHardCutoffDefectConstant, henergy, defect0]
    have hsafe : safeB = 1 + ‖q0‖ := by
      simp [safeB, initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant,
        initializationPostFirstKickTargetHardCutoffParametrixNormConstant, henergy, q0]
    have hone : ‖oneL2‖ = 1 := by
      have hs : ‖oneL2‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_oneL2_self_eq_one]
      nlinarith [norm_nonneg oneL2]
    have hQ (a : ℝ) : Q (a • oneL2) = a • q0 := by
      simp [Q, initializationPostFirstKickTargetHardCutoffParametrixOperator,
        centeredTargetL2Coordinate, henergy, hone, q0]
    have hconstant : affineTargetL2 target 1 0 = oneL2 := by
      simpa [centeredTargetL2Synthesis] using target.affineTargetL2_sub_cosine_synthesis 1 0
    have hdefect : oneL2 - population q0 = defect0 := by
      dsimp only [defect0]
      rw [initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
        hr target expansion hlower hupper hscale hd hzLower hzUpper, hconstant]
    rw [target.targetL2Subspace_eq_span_oneL2_of_centeredTargetL2Energy_eq_zero henergy] at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    constructor
    · rw [hQ, norm_smul, norm_smul, hone, hsafe]
      simp only [Real.norm_eq_abs, mul_one]
      nlinarith [abs_nonneg a]
    · rw [hQ, map_smul, ← smul_sub, hdefect, norm_smul, norm_smul, hone, hε]
      simp only [Real.norm_eq_abs]
      nlinarith
  · have hpositive := lt_of_le_of_ne target.centeredTargetL2Energy_nonneg (Ne.symm henergy)
    constructor
    · have hraw := target.norm_initializationPostFirstKick_targetHardCutoffParametrix_le
        hr expansion hlower hupper hscale hd hzLower hzUpper hpositive f hf
      apply hraw.trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
      dsimp only [safeB, initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant]
      linarith
    · rcases target.exists_centeredTargetL2Synthesis_eq_of_mem hf with ⟨a, b, rfl⟩
      dsimp only [Q, population]
      rw [target.initializationPostFirstKickTargetHardCutoffParametrixOperator_synthesis
        hr expansion hlower hupper hscale hd hzLower hzUpper hpositive.ne']
      rw [← target.affineTargetL2_sub_cosine_synthesis]
      rw [← initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
        hr target expansion hlower hupper hscale hd hzLower hzUpper]
      simpa only [ε, target.affineTargetL2_sub_cosine_synthesis] using
        target.norm_initializationPostFirstKick_targetHardCutoffDefect_le
          hr expansion hlower hupper hscale hd hzLower hzUpper hpositive (a := a) (b := b)

#print axioms norm_and_defect_safeHardCutoffParametrix_le_allTargets

/-- The same calibrated safe ridge covers all targets. In the degenerate
centered-energy case, the existing target-space theorem reduces the
parametrix to its constant Riesz coordinate; otherwise reuse the rank-two
ridge without changing its public contract. -/
theorem quadratic_lower_on_targetL2Subspace_of_calibratedSafeHardCutoffParametrix_normalizedOutputCovariance_allTargets
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d η : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (hη : 0 ≤ η)
    (hbudget : initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper +
      η * initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper < 1)
    (hoperatorError : ‖normalizedOutputFeatureCovariance fixed parameters -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ η)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper +
      η * initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper)) ^ 2 /
      (initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper) ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f := by
  let population := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
  let Q := initializationPostFirstKickTargetHardCutoffParametrixOperator
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  apply target.quadratic_lower_on_targetL2Subspace_of_populationParametrix_normalizedOutputCovariance
    hn fixed parameters population Q (by
      unfold initializationPostFirstKickTargetHardCutoffDefectConstant
      positivity) hη
    (target.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant_pos
      hr expansion hlower hupper hscale hd hzLower hzUpper)
    hbudget ?_ hoperatorError ?_ f hf
  · intro v hv
    exact (target.norm_and_defect_safeHardCutoffParametrix_le_allTargets
      hr expansion hlower hupper hscale hd hzLower hzUpper v hv).2
  · intro v hv
    exact (target.norm_and_defect_safeHardCutoffParametrix_le_allTargets
      hr expansion hlower hupper hscale hd hzLower hzUpper v hv).1

#print axioms quadratic_lower_on_targetL2Subspace_of_calibratedSafeHardCutoffParametrix_normalizedOutputCovariance_allTargets

/-- The literal analytic-net comparison supplies the same safe ridge for
constant as well as nonconstant targets. -/
theorem quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix_allTargets
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hbudget :
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzLower hzUpper < 1)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzLower hzUpper)) ^ 2 /
      (initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper) ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) f) f := by
  apply target.quadratic_lower_on_targetL2Subspace_of_calibratedSafeHardCutoffParametrix_normalizedOutputCovariance_allTargets
    hn hr expansion hlower hupper hscale hcutoff hzLower hzUpper
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion))
      (initializationPostKickAnalyticCurveNetOperatorError_nonneg
        hB hA hW hH hstep.le hepsilon target expansion) hbudget _ f hf
  simpa only [initializationPostFirstKickOutputFeatureCovariance,
    initializationPostKickAnalyticCurveNetOperatorError] using
    norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet
      hn hr hN hB hA hW hH hstep hepsilon target expansion hreach hz

/-- Safe analytic-net target ridge. -/
theorem quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hbudget : initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion *
        initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper < 1)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion *
        initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper)) ^ 2 /
      (initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper) ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) (etaKick n r expansion)) f) f := by
  clear hcenteredEnergy
  exact target.quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix_allTargets
    hn hr hN expansion hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff hreach
    hz hzLower hzUpper hbudget f hf

#print axioms quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix_allTargets

/-- The safe analytic-net ridge constant. -/
def initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant
    {n r d L N : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilon lower upper scale cutoff : ℝ)
    (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) : ℝ :=
  ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion *
        initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper)) ^ 2 /
    (initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper) ^ 2)

/-- The safe ridge and exact source-alignment event give stopped-ball product
energy without an original-parametrix-positivity premise. -/
theorem initializationPostKickAnalyticCurveNet_safeProductTangentKernelEnergyLowerOnTrainableBall
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (hexpansion : 0 < expansion)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (etaInfinity residualFloor postRadius alpha beta : ℝ)
    (hpostRadius : 0 ≤ postRadius) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    {z : InitializationCoordinate n r → ℝ}
    (hzShell : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor)
    (hzSource : z ∈ initialSourceOutputTargetProjectionRelativeEvent
      target (n := n) (r := r) alpha)
    (hzNet : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hbudget :
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzLower hzUpper < 1)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + postRadius))) :
    ProductTangentKernelEnergyLowerOnTrainableBall
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion))
      target.eval postRadius
      ((n : ℝ) * (2 *
        ((initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant
            (d := d) (L := L) (N := N) target expansion
              B A W H step epsilon lower upper scale cutoff
              hr hlower hupper hscale hcutoff hzLower hzUpper * (1 - beta) ^ 2 - 2 * beta) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * postRadius)))) := by
  let kappa := initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant
    (d := d) (L := L) (N := N) target expansion
      B A W H step epsilon lower upper scale cutoff
      hr hlower hupper hscale hcutoff hzLower hzUpper
  have hkappa : 0 ≤ kappa := by
    dsimp only [kappa, initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant]
    positivity
  have htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        kappa * ‖f‖ ^ 2 ≤ inner ℝ
          (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval) (etaKick n r expansion)) f) f := by
    intro f hf
    simpa only [kappa, initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant] using
      target.quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix
        hn hr hN expansion hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff
          hreach hzNet hzLower hzUpper hcenteredEnergy hbudget f hf
  have hinitial :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
        alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
    have hzRelative : z ∈ initialTargetProjectionRelativeResidualEvent
        target (n := n) (r := r) alpha := by
      rw [target.initialTargetProjectionRelativeResidualEvent_eq_sourceOutputTargetProjectionRelativeEvent
        hn alpha]
      exact hzSource
    exact hzRelative
  simpa only [kappa] using
    target.initializationLowerShell_productTangentKernelEnergyLowerOnTrainableBall_of_targetRidge
      B A W H (etaKick n r expansion) etaInfinity residualFloor postRadius kappa alpha beta
      hB hA hW (etaKick_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hr) hexpansion).le
      hpostRadius hkappa halpha hbeta hbeta_lt_one hn z hzShell htarget hinitial htransport

end RealTrigPolynomial

end

end MMNNTrain
