import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexCauchyEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterResponseExtension

/-!
Specialization of the deterministic complex Cauchy bridge to the initialized
outer sine output and cosine--outer-weight response columns.

The uniform circle estimates remain explicit hypotheses.  In particular this
file supplies neither a random good event nor a probability bound; it only
turns any such estimate into the geometric Taylor-envelope interface used by
the direct-compression route.
-/

namespace MMNNTrain

open Metric Set

noncomputable section

/-- A uniform complex-circle bound for a source-rescaled initialized outer
sine feature gives its geometric direct-Taylor coefficient envelope. -/
theorem hasRescaledCauchyTaylorCoefficientEnvelope_outerFeature_of_complex
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) {A R : ℝ} (hR : 0 < R)
    (hbound : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ∀ z ∈ sphere (y : ℂ) R,
        ‖sourceTaylorRescaledComplexOuterFeature fixed trainable k z‖ ≤ A) :
    HasRescaledCauchyTaylorCoefficientEnvelope
      (outerFeature fixed trainable k) A R⁻¹ := by
  exact hasRescaledCauchyTaylorCoefficientEnvelope_of_complex
    (differentiable_sourceTaylorRescaledComplexOuterFeature fixed trainable k)
    (sourceTaylorRescaledComplexOuterFeature_restricts fixed trainable k) hR hbound

/-- A uniform complex-circle bound for a source-rescaled initialized
cosine--outer-weight response column gives its geometric direct-Taylor
coefficient envelope. -/
theorem hasRescaledCauchyTaylorCoefficientEnvelope_outerWeightCosineFeature_of_complex
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) {A R : ℝ} (hR : 0 < R)
    (hbound : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ∀ z ∈ sphere (y : ℂ) R,
        ‖sourceTaylorRescaledComplexOuterWeightCosineFeature fixed trainable k i z‖ ≤ A) :
    HasRescaledCauchyTaylorCoefficientEnvelope
      (outerWeightCosineFeature fixed trainable k i) A R⁻¹ := by
  exact hasRescaledCauchyTaylorCoefficientEnvelope_of_complex
    (differentiable_sourceTaylorRescaledComplexOuterWeightCosineFeature fixed trainable k i)
    (sourceTaylorRescaledComplexOuterWeightCosineFeature_restricts fixed trainable k i)
    hR hbound

end

end MMNNTrain
