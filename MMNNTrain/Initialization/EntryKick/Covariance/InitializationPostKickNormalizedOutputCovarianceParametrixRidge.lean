import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteTargetParametrixCalibration
import MMNNTrain.Model.Operators.NormalizedOutputCovarianceParametrixRidge

/-!
# Population-parametrix ridge for the empirical output covariance

This file combines a population right-inverse estimate with an
empirical--population operator comparison.  Because the empirical operator is
the literal normalized output-feature covariance, its finite-rank covariance
Cauchy--Schwarz inequality removes the former dual-energy hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A population defect, a parametrix norm bound, and an operator-norm
empirical--population comparison yield a ridge for the literal normalized
output-feature covariance, without a separate energy-domination premise. -/
theorem quadratic_lower_on_targetL2Subspace_of_populationParametrix_normalizedOutputCovariance
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (population Q : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {ε η B : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hB : 0 < B)
    (hbudget : ε + η * B < 1)
    (hpopulationDefect : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace → ‖f - population (Q f)‖ ≤ ε * ‖f‖)
    (hoperatorError :
      ‖normalizedOutputFeatureCovariance fixed parameters - population‖ ≤ η)
    (hparametrixNorm : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace → ‖Q f‖ ≤ B * ‖f‖)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (ε + η * B)) ^ 2 / B ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f := by
  apply target.quadratic_lower_on_targetL2Subspace_of_normalizedOutputFeatureCovariance_parametrix
    hn fixed parameters Q (add_nonneg hε (mul_nonneg hη hB.le)) hbudget hB _
      hparametrixNorm f hf
  intro v hv
  calc
    ‖v - normalizedOutputFeatureCovariance fixed parameters (Q v)‖ =
        ‖(v - population (Q v)) -
          ((normalizedOutputFeatureCovariance fixed parameters - population) (Q v))‖ := by
      congr 1
      simp only [sub_apply]
      module
    _ ≤ ‖v - population (Q v)‖ +
        ‖(normalizedOutputFeatureCovariance fixed parameters - population) (Q v)‖ :=
      norm_sub_le _ _
    _ ≤ ε * ‖v‖ + η * (B * ‖v‖) := by
      apply add_le_add (hpopulationDefect v hv)
      calc
        ‖(normalizedOutputFeatureCovariance fixed parameters - population) (Q v)‖ ≤
            ‖normalizedOutputFeatureCovariance fixed parameters - population‖ * ‖Q v‖ :=
          (normalizedOutputFeatureCovariance fixed parameters - population).le_opNorm _
        _ ≤ η * (B * ‖v‖) :=
          mul_le_mul hoperatorError (hparametrixNorm v hv) (norm_nonneg _) hη
    _ = (ε + η * B) * ‖v‖ := by ring

/-- The preceding transfer specialized to the calibrated hard-cutoff
parametrix and literal normalized output-feature covariance.  All population
defect and parametrix norm estimates are discharged by the concrete
calibration; only the empirical--population operator comparison and the
explicit positivity/smallness budget remain. -/
theorem quadratic_lower_on_targetL2Subspace_of_calibratedConcreteHardCutoffParametrix_normalizedOutputCovariance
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
    (hparametrixPositive :
      0 < initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper)
    (hbudget :
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper +
        η * initializationPostFirstKickTargetHardCutoffParametrixNormConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper < 1)
    (hoperatorError :
      ‖normalizedOutputFeatureCovariance fixed parameters -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ η)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper +
        η * initializationPostFirstKickTargetHardCutoffParametrixNormConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper)) ^ 2 /
      (initializationPostFirstKickTargetHardCutoffParametrixNormConstant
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
  apply target.quadratic_lower_on_targetL2Subspace_of_populationParametrix_normalizedOutputCovariance
    hn fixed parameters population Q (ε := ε) (η := η) (B := B) (by
      dsimp only [ε, initializationPostFirstKickTargetHardCutoffDefectConstant]
      positivity) hη (by simpa only [B] using hparametrixPositive) (by
        simpa only [ε, B] using hbudget) _ (by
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
    simpa only [Q, B] using
      target.norm_initializationPostFirstKick_targetHardCutoffParametrix_le
        hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy v hv

end RealTrigPolynomial

end

end MMNNTrain
