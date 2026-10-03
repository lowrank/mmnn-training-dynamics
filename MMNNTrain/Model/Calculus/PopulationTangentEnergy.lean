import MMNNTrain.Model.Calculus.PopulationGradient
import MMNNTrain.Model.Operators.TangentKernel

/-!
Exact tangent-energy formulas for the concrete MMNN population gradient.

The first formula is the four-block Euclidean/Frobenius expansion.  The
second rewrites the same quantity as the iterated tangent-kernel quadratic
form.  It deliberately remains an iterated integral: converting it to a
product-measure integral is a separate Fubini step with its own integrability
certificate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The squared population-gradient norm is the sum of squares of the four
coordinate families of residual--tangent-feature integrals. -/
theorem trainableNormSq_populationGradient_eq_coordinate_integral_squares
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) :
    trainableNormSq (populationGradient fixed parameters target) =
      (∫ x, residual fixed parameters target x *
        (networkTangentFeature fixed parameters x).outputBias
          ∂normalizedIntervalMeasure) ^ 2 +
        ∑ k, (∫ x, residual fixed parameters target x *
          (networkTangentFeature fixed parameters x).outputAmplitude k
            ∂normalizedIntervalMeasure) ^ 2 +
        ∑ i, (∫ x, residual fixed parameters target x *
          (networkTangentFeature fixed parameters x).hiddenBias i
            ∂normalizedIntervalMeasure) ^ 2 +
        ∑ i, ∑ j, (∫ x, residual fixed parameters target x *
          (networkTangentFeature fixed parameters x).hiddenWeight i j
            ∂normalizedIntervalMeasure) ^ 2 := by
  rw [trainableNormSq_eq_sum_squares]
  rfl

/-- For a continuous target, evaluating the population gradient against one
tangent feature is exactly the residual paired with the corresponding kernel
section. -/
theorem tangentFeatureInner_populationGradient_eq_integral_tangentKernel
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (x : ℝ) :
    trainableInner (networkTangentFeature fixed parameters x)
      (populationGradient fixed parameters target) =
      ∫ y, residual fixed parameters target y * tangentKernel fixed parameters x y
        ∂normalizedIntervalMeasure := by
  calc
    trainableInner (networkTangentFeature fixed parameters x)
        (populationGradient fixed parameters target) =
        trainableInner (populationGradient fixed parameters target)
          (networkTangentFeature fixed parameters x) :=
      trainableInner_comm _ _
    _ = ∫ y, residual fixed parameters target y *
        networkFirstVariation fixed parameters
          (networkTangentFeature fixed parameters x) y ∂normalizedIntervalMeasure :=
      trainableInner_populationGradient fixed parameters
        (networkTangentFeature fixed parameters x) htarget
    _ = ∫ y, residual fixed parameters target y * tangentKernel fixed parameters x y
        ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change residual fixed parameters target y *
            networkFirstVariation fixed parameters
              (networkTangentFeature fixed parameters x) y =
          residual fixed parameters target y * tangentKernel fixed parameters x y
        rw [networkFirstVariation_eq_trainableInner]
        change residual fixed parameters target y *
            trainableInner (networkTangentFeature fixed parameters y)
              (networkTangentFeature fixed parameters x) =
          residual fixed parameters target y *
            trainableInner (networkTangentFeature fixed parameters x)
              (networkTangentFeature fixed parameters y)
        rw [trainableInner_comm]

/-- The squared population-gradient norm is the residual tangent-kernel
quadratic energy, written as an iterated normalized interval integral. -/
theorem trainableNormSq_populationGradient_eq_iterated_tangentKernel_energy
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    trainableNormSq (populationGradient fixed parameters target) =
      ∫ x, residual fixed parameters target x *
        (∫ y, residual fixed parameters target y * tangentKernel fixed parameters x y
          ∂normalizedIntervalMeasure) ∂normalizedIntervalMeasure := by
  calc
    trainableNormSq (populationGradient fixed parameters target) =
        trainableInner (populationGradient fixed parameters target)
          (populationGradient fixed parameters target) := rfl
    _ = ∫ x, residual fixed parameters target x *
        networkFirstVariation fixed parameters
          (populationGradient fixed parameters target) x ∂normalizedIntervalMeasure :=
      trainableInner_populationGradient fixed parameters
        (populationGradient fixed parameters target) htarget
    _ = ∫ x, residual fixed parameters target x *
        trainableInner (networkTangentFeature fixed parameters x)
          (populationGradient fixed parameters target) ∂normalizedIntervalMeasure := by
      simp_rw [networkFirstVariation_eq_trainableInner]
    _ = ∫ x, residual fixed parameters target x *
        (∫ y, residual fixed parameters target y * tangentKernel fixed parameters x y
          ∂normalizedIntervalMeasure) ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg (residual fixed parameters target x * ·)
          (tangentFeatureInner_populationGradient_eq_integral_tangentKernel
            fixed parameters htarget x)

end

end MMNNTrain
