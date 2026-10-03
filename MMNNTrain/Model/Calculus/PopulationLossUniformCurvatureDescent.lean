import MMNNTrain.Model.Calculus.PopulationLossSimultaneousStepTaylor
import MMNNTrain.Model.Calculus.SecondVariationUniformEnvelope
import MMNNTrain.Model.Calculus.NegativeTimeOutputAmplitudeCap

/-!
Actual population-gradient descent from a uniform affine-line curvature
envelope.  The hypotheses retain the residual and output-amplitude caps on
the true negative-time candidate interval.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Residual and output-amplitude caps on the true candidate interval give
the population-gradient step its explicit uniform-curvature Taylor bound. -/
theorem populationLoss_populationGradientStep_le_of_uniformCurvatureEnvelope_on
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta residualCap : ℝ)
    (outputAmplitudeCap : Fin n → ℝ) (heta : 0 ≤ eta) (hresidualCap : 0 ≤ residualCap)
    (hresidual : ∀ t ∈ Icc (-eta) 0, ∀ x,
      |residual fixed
        (parameterPerturb parameters (populationGradient fixed parameters target) t) target x| ≤
        residualCap)
    (houtputAmplitude : ∀ t ∈ Icc (-eta) 0, ∀ k,
      |(parameterPerturb parameters
        (populationGradient fixed parameters target) t).outputAmplitude k| ≤ outputAmplitudeCap k) :
    populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target -
        eta * trainableNormSq (populationGradient fixed parameters target) +
          eta ^ 2 *
            populationLossLineUniformCurvatureEnvelope fixed
              (populationGradient fixed parameters target) residualCap outputAmplitudeCap / 2 := by
  apply populationLoss_populationGradientStep_le_of_lineSecondVariation_le
    fixed parameters htarget eta
    (populationLossLineUniformCurvatureEnvelope fixed
      (populationGradient fixed parameters target) residualCap outputAmplitudeCap) heta
  exact populationLossLineSecondVariationAlong_le_uniformCurvatureEnvelope_on
    fixed parameters (populationGradient fixed parameters target) htarget (Icc (-eta) 0)
      residualCap outputAmplitudeCap hresidualCap hresidual houtputAmplitude

/-- Base and gradient-coordinate amplitude bounds discharge the moving-output
cap in the actual negative-time Taylor estimate. -/
theorem
    populationLoss_populationGradientStep_le_of_uniformCurvatureEnvelope_of_outputAmplitude_bounds
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta residualCap A D : ℝ)
    (heta : 0 ≤ eta) (hresidualCap : 0 ≤ residualCap)
    (hbase : ∀ k, |parameters.outputAmplitude k| ≤ A)
    (hgradient : ∀ k, |(populationGradient fixed parameters target).outputAmplitude k| ≤ D)
    (hresidual : ∀ t ∈ Icc (-eta) 0, ∀ x,
      |residual fixed
        (parameterPerturb parameters (populationGradient fixed parameters target) t) target x| ≤
        residualCap) :
    populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target -
        eta * trainableNormSq (populationGradient fixed parameters target) +
          eta ^ 2 *
            populationLossLineUniformCurvatureEnvelope fixed
              (populationGradient fixed parameters target) residualCap
                (fun _ ↦ A + eta * D) / 2 := by
  apply populationLoss_populationGradientStep_le_of_uniformCurvatureEnvelope_on
    fixed parameters htarget eta residualCap (fun _ ↦ A + eta * D) heta hresidualCap hresidual
  intro t ht k
  exact abs_parameterPerturb_outputAmplitude_le_on_negTimeSegment_of_bounds
    parameters (populationGradient fixed parameters target) A D eta t hbase hgradient heta ht k

/-- If the actual-step curvature budget is at most one gradient-norm unit,
the uniform-curvature Taylor bound gives one-half population-gradient descent. -/
theorem populationLoss_populationGradientStep_le_half_of_uniformCurvatureEnvelope_on
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta residualCap : ℝ)
    (outputAmplitudeCap : Fin n → ℝ) (heta : 0 ≤ eta) (hresidualCap : 0 ≤ residualCap)
    (hresidual : ∀ t ∈ Icc (-eta) 0, ∀ x,
      |residual fixed
        (parameterPerturb parameters (populationGradient fixed parameters target) t) target x| ≤
        residualCap)
    (houtputAmplitude : ∀ t ∈ Icc (-eta) 0, ∀ k,
      |(parameterPerturb parameters
        (populationGradient fixed parameters target) t).outputAmplitude k| ≤ outputAmplitudeCap k)
    (hcurvature : eta *
      populationLossLineUniformCurvatureEnvelope fixed
        (populationGradient fixed parameters target) residualCap outputAmplitudeCap ≤
        trainableNormSq (populationGradient fixed parameters target)) :
    populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target - eta / 2 *
        trainableNormSq (populationGradient fixed parameters target) := by
  have hstep := populationLoss_populationGradientStep_le_of_uniformCurvatureEnvelope_on
    fixed parameters htarget eta residualCap outputAmplitudeCap heta hresidualCap hresidual
      houtputAmplitude
  have hscaled := mul_le_mul_of_nonneg_left hcurvature heta
  have hquadratic : eta ^ 2 *
      populationLossLineUniformCurvatureEnvelope fixed
        (populationGradient fixed parameters target) residualCap outputAmplitudeCap ≤
      eta * trainableNormSq (populationGradient fixed parameters target) := by
    simpa only [pow_two, mul_assoc] using hscaled
  nlinarith

end

end MMNNTrain
