import MMNNTrain.Dynamics.Descent.FirstStepAlgebra
import Mathlib.Tactic

/-!
The exact output-block part of the first population-gradient update.

The initialized output bias and amplitudes are retained, but their outer
features are evaluated at the updated hidden parameters.  The remaining two
terms are precisely the output-bias and output-amplitude gradient
corrections.  No estimate or probabilistic hypothesis is used here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At an arbitrary first population-gradient step, the residual splits into
the old output block evaluated on the new hidden features, followed by the
exact output-bias and output-amplitude corrections. -/
theorem residual_populationGradientStep_outputBlock_split {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta x : ℝ) :
    residual fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta)
        target x =
      (parameters.outputBias - target x) +
        ∑ k, parameters.outputAmplitude k *
          outerFeature fixed
            (simultaneousStep parameters (populationGradient fixed parameters target) eta) k x -
      eta * ∫ y, residual fixed parameters target y *
        (networkTangentFeature fixed parameters y).outputBias
          ∂normalizedIntervalMeasure -
      eta * ∑ k, (∫ y, residual fixed parameters target y *
        (networkTangentFeature fixed parameters y).outputAmplitude k
          ∂normalizedIntervalMeasure) *
        outerFeature fixed
          (simultaneousStep parameters (populationGradient fixed parameters target) eta) k x := by
  let updated := simultaneousStep parameters (populationGradient fixed parameters target) eta
  let biasGradient := ∫ y, residual fixed parameters target y *
    (networkTangentFeature fixed parameters y).outputBias ∂normalizedIntervalMeasure
  let amplitudeGradient : Fin n → ℝ := fun k => ∫ y,
    residual fixed parameters target y *
      (networkTangentFeature fixed parameters y).outputAmplitude k
      ∂normalizedIntervalMeasure
  change
    (parameters.outputBias - eta * biasGradient) +
        ∑ k, (parameters.outputAmplitude k - eta * amplitudeGradient k) *
          outerFeature fixed updated k x - target x =
      (parameters.outputBias - target x) +
        ∑ k, parameters.outputAmplitude k * outerFeature fixed updated k x -
      eta * biasGradient - eta * ∑ k, amplitudeGradient k * outerFeature fixed updated k x
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have hfactor :
      (∑ k, (eta * amplitudeGradient k) * outerFeature fixed updated k x) =
        eta * ∑ k, amplitudeGradient k * outerFeature fixed updated k x := by
    calc
      (∑ k, (eta * amplitudeGradient k) * outerFeature fixed updated k x) =
          ∑ k, eta * (amplitudeGradient k * outerFeature fixed updated k x) := by
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = eta * ∑ k, amplitudeGradient k * outerFeature fixed updated k x := by
            rw [Finset.mul_sum]
  rw [hfactor]
  ring

/-- The preceding split with its output tangent coordinates expanded.  This
is the direct finite-width counterpart of the manuscript's displayed
four-term `e₁` identity. -/
theorem residual_populationGradientStep_outputBlock_split_expanded {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta x : ℝ) :
    residual fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta)
        target x =
      (parameters.outputBias - target x) +
        ∑ k, parameters.outputAmplitude k *
          outerFeature fixed
            (simultaneousStep parameters (populationGradient fixed parameters target) eta) k x -
      eta * ∫ y, residual fixed parameters target y ∂normalizedIntervalMeasure -
      eta * ∑ k, (∫ y, residual fixed parameters target y *
        outerFeature fixed parameters k y ∂normalizedIntervalMeasure) *
        outerFeature fixed
          (simultaneousStep parameters (populationGradient fixed parameters target) eta) k x := by
  simpa only [networkTangentFeature, mul_one] using
    residual_populationGradientStep_outputBlock_split fixed parameters target eta x

end

end MMNNTrain
