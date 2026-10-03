import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryOutputGradientBounds
import MMNNTrain.Model.Calculus.PopulationLossCandidateSegmentCurvature

/-!
The full initialization entry event supplies the base caps required by the
candidate-segment curvature descent theorem.  The scalar curvature margin is
left as an explicit analytic hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- On full entry, the exact output and population-gradient coordinate bounds
specialize candidate-segment curvature descent.  The displayed curvature
condition is intentionally retained as the remaining analytic input. -/
theorem fullEntryEvent_populationGradientStep_le_half_of_candidateSegment_caps
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (heta : 0 ≤ eta)
    (hcurvature : eta * populationLossLineUniformCurvatureEnvelope (decodeInitialization z).1
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (B + (n : ℝ) * A + target.coefficientSum + eta *
        networkFirstVariationUniformEnvelope (decodeInitialization z).1
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (fun _ ↦ A + eta * (B + (n : ℝ) * A + target.coefficientSum)))
      (fun _ ↦ A + eta * (B + (n : ℝ) * A + target.coefficientSum)) ≤
        trainableNormSq
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.eval ≤
      populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval - eta / 2 *
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) := by
  apply populationLoss_populationGradientStep_le_half_of_candidateSegment_caps
    (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval eta
    (B + (n : ℝ) * A + target.coefficientSum) A
    (B + (n : ℝ) * A + target.coefficientSum) heta
  · intro x
    exact fullEntryEvent_abs_decodedInitialization_residual_le B A W H hB hA z hz target x
  · exact (fullEntryEvent_decoded_outputBlock_bounds B A W H z hz).2
  · intro k
    exact fullEntryEvent_abs_decodedPopulationGradient_outputAmplitude_le
      B A W H hB hA z hz target k
  · exact hcurvature

end

end MMNNTrain
