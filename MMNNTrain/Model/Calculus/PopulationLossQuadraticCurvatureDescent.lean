import MMNNTrain.Model.Calculus.PopulationLossCurvatureMargin
import MMNNTrain.Model.Calculus.PopulationLossUniformCurvatureQuadratic

/-!
Actual one-step population descent from scalar candidate-segment caps, a
fixed outer-row energy bound, and the resulting explicit quadratic schedule.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Scalar candidate-segment residual and output caps, together with an outer-row energy cap,
give exact half descent from the explicit quadratic curvature schedule. -/
theorem populationLoss_populationGradientStep_le_half_of_uniformQuadraticCurvatureEnvelope_on
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (eta residualCap outputAmplitudeCap rowEnergy : ℝ)
    (heta : 0 ≤ eta) (hresidualCap : 0 ≤ residualCap)
    (houtputAmplitudeCap : 0 ≤ outputAmplitudeCap)
    (hrowEnergy : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hresidual : ∀ t ∈ Icc (-eta) 0, ∀ x,
      |residual fixed (parameterPerturb parameters
        (populationGradient fixed parameters target) t) target x| ≤
        residualCap)
    (houtputAmplitude : ∀ t ∈ Icc (-eta) 0, ∀ k,
      |(parameterPerturb parameters
        (populationGradient fixed parameters target) t).outputAmplitude k| ≤
        outputAmplitudeCap)
    (hstable : eta * populationLossLineUniformCurvatureQuadraticConstant n residualCap
      outputAmplitudeCap rowEnergy ≤ 1) :
    populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target - eta / 2 *
        trainableNormSq (populationGradient fixed parameters target) := by
  have hquadratic : populationLossLineUniformCurvatureEnvelope fixed
      (populationGradient fixed parameters target) residualCap (fun _ ↦ outputAmplitudeCap) ≤
      populationLossLineUniformCurvatureQuadraticConstant n residualCap outputAmplitudeCap
        rowEnergy *
        trainableNormSq (populationGradient fixed parameters target) :=
    populationLossLineUniformCurvatureEnvelope_le_quadratic_trainableNormSq
      fixed (populationGradient fixed parameters target) residualCap outputAmplitudeCap rowEnergy
      hresidualCap houtputAmplitudeCap hrowEnergy
  have hmargin : eta * populationLossLineUniformCurvatureEnvelope fixed
      (populationGradient fixed parameters target) residualCap (fun _ ↦ outputAmplitudeCap) ≤
      trainableNormSq (populationGradient fixed parameters target) :=
    eta_mul_uniformCurvatureEnvelope_le_trainableNormSq_of_quadratic_bound fixed parameters eta
      residualCap
      (populationLossLineUniformCurvatureQuadraticConstant n residualCap outputAmplitudeCap
        rowEnergy)
      (fun _ ↦ outputAmplitudeCap) heta hquadratic hstable
  exact populationLoss_populationGradientStep_le_half_of_uniformCurvatureEnvelope_on
    fixed parameters htarget eta residualCap (fun _ ↦ outputAmplitudeCap) heta hresidualCap
    hresidual houtputAmplitude hmargin

end

end MMNNTrain
