import MMNNTrain.Model.Calculus.NegativeTimeOutputAmplitudeCap
import MMNNTrain.Model.Calculus.NegativeTimeResidualCap
import MMNNTrain.Model.Calculus.SecondVariationUniformEnvelope
import MMNNTrain.Model.Calculus.PopulationLossUniformCurvatureDescent

/-!
Candidate-segment curvature closure from explicit coordinate and first-variation
caps.  The final curvature-versus-gradient scalar inequality remains explicit.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Base residual and output-amplitude coordinate caps, together with the
uniform first-variation envelope, control both moving quantities on a negative
affine parameter segment. -/
theorem candidateSegment_caps_of_baseCaps_and_uniformFirstVariationEnvelope
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (eta R A D : ℝ) (heta : 0 ≤ eta)
    (hbaseResidual : ∀ x, |residual fixed parameters target x| ≤ R)
    (hbaseAmplitude : ∀ k, |parameters.outputAmplitude k| ≤ A)
    (hdirectionAmplitude : ∀ k, |direction.outputAmplitude k| ≤ D) :
    (∀ t ∈ Icc (-eta) 0, ∀ x,
      |residual fixed (parameterPerturb parameters direction t) target x| ≤
        R + eta * networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ A + eta * D)) ∧
      ∀ t ∈ Icc (-eta) 0, ∀ k,
        |(parameterPerturb parameters direction t).outputAmplitude k| ≤ A + eta * D := by
  have houtput : ∀ t ∈ Icc (-eta) 0, ∀ k,
      |(parameterPerturb parameters direction t).outputAmplitude k| ≤ A + eta * D := by
    intro t ht k
    exact abs_parameterPerturb_outputAmplitude_le_on_negTimeSegment_of_bounds
      parameters direction A D eta t hbaseAmplitude hdirectionAmplitude heta ht k
  have hvariation : ∀ u ∈ Icc (-eta) 0, ∀ x,
      |networkFirstVariationAlong fixed parameters direction u x| ≤
        networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ A + eta * D) := by
    intro u hu x
    calc
      |networkFirstVariationAlong fixed parameters direction u x| ≤
          networkFirstVariationAlongEnvelope fixed parameters direction u :=
        abs_networkFirstVariationAlong_le_networkFirstVariationAlongEnvelope
          fixed parameters direction u x
      _ ≤ networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ A + eta * D) :=
        networkFirstVariationAlongEnvelope_le_uniformEnvelope fixed parameters direction u
          (fun _ ↦ A + eta * D) (houtput u hu)
  constructor
  · exact abs_residual_parameterPerturb_le_of_abs_residual_le_and_abs_networkFirstVariationAlong_le
      fixed parameters direction target eta R
      (networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ A + eta * D)) heta
      hbaseResidual hvariation
  · exact houtput

/-- The explicit base caps give the actual negative-time Taylor estimate with
its fully displayed uniform curvature constant. -/
theorem populationLoss_populationGradientStep_le_of_candidateSegment_caps
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta R A D : ℝ) (heta : 0 ≤ eta)
    (hbaseResidual : ∀ x, |residual fixed parameters target x| ≤ R)
    (hbaseAmplitude : ∀ k, |parameters.outputAmplitude k| ≤ A)
    (hgradientAmplitude : ∀ k,
      |(populationGradient fixed parameters target).outputAmplitude k| ≤ D) :
    populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target -
        eta * trainableNormSq (populationGradient fixed parameters target) + eta ^ 2 *
          populationLossLineUniformCurvatureEnvelope fixed
            (populationGradient fixed parameters target)
            (R + eta * networkFirstVariationUniformEnvelope fixed
              (populationGradient fixed parameters target) (fun _ ↦ A + eta * D))
            (fun _ ↦ A + eta * D) / 2 := by
  obtain ⟨hresidual, houtput⟩ :=
    candidateSegment_caps_of_baseCaps_and_uniformFirstVariationEnvelope fixed parameters
      (populationGradient fixed parameters target) target eta R A D heta hbaseResidual
      hbaseAmplitude hgradientAmplitude
  have hzero : (0 : ℝ) ∈ Icc (-eta) 0 := by
    constructor <;> linarith
  have hresidualCap : 0 ≤ R + eta * networkFirstVariationUniformEnvelope fixed
      (populationGradient fixed parameters target) (fun _ ↦ A + eta * D) :=
    (abs_nonneg _).trans (hresidual 0 hzero 0)
  exact populationLoss_populationGradientStep_le_of_uniformCurvatureEnvelope_on
    fixed parameters htarget eta
    (R + eta * networkFirstVariationUniformEnvelope fixed
      (populationGradient fixed parameters target) (fun _ ↦ A + eta * D))
    (fun _ ↦ A + eta * D) heta hresidualCap hresidual houtput

/-- Under the displayed scalar curvature-versus-gradient condition, the
candidate-segment estimate gives one-half population-gradient descent. -/
theorem populationLoss_populationGradientStep_le_half_of_candidateSegment_caps
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta R A D : ℝ) (heta : 0 ≤ eta)
    (hbaseResidual : ∀ x, |residual fixed parameters target x| ≤ R)
    (hbaseAmplitude : ∀ k, |parameters.outputAmplitude k| ≤ A)
    (hgradientAmplitude : ∀ k,
      |(populationGradient fixed parameters target).outputAmplitude k| ≤ D)
    (hcurvature : eta * populationLossLineUniformCurvatureEnvelope fixed
      (populationGradient fixed parameters target)
      (R + eta * networkFirstVariationUniformEnvelope fixed
        (populationGradient fixed parameters target) (fun _ ↦ A + eta * D))
      (fun _ ↦ A + eta * D) ≤ trainableNormSq (populationGradient fixed parameters target)) :
    populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target - eta / 2 *
        trainableNormSq (populationGradient fixed parameters target) := by
  obtain ⟨hresidual, houtput⟩ :=
    candidateSegment_caps_of_baseCaps_and_uniformFirstVariationEnvelope fixed parameters
      (populationGradient fixed parameters target) target eta R A D heta hbaseResidual
      hbaseAmplitude hgradientAmplitude
  have hzero : (0 : ℝ) ∈ Icc (-eta) 0 := by
    constructor <;> linarith
  have hresidualCap : 0 ≤ R + eta * networkFirstVariationUniformEnvelope fixed
      (populationGradient fixed parameters target) (fun _ ↦ A + eta * D) :=
    (abs_nonneg _).trans (hresidual 0 hzero 0)
  exact populationLoss_populationGradientStep_le_half_of_uniformCurvatureEnvelope_on
    fixed parameters htarget eta
    (R + eta * networkFirstVariationUniformEnvelope fixed
      (populationGradient fixed parameters target) (fun _ ↦ A + eta * D))
    (fun _ ↦ A + eta * D) heta hresidualCap hresidual houtput hcurvature

end

end MMNNTrain
