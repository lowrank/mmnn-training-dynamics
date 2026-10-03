import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualNormalTensorBridge
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalFlatGaussianLaw

/-!
# Actual normal tensor jet as a flat Gaussian image

The phase-exposed conditional tensor law is the pushforward of the literal
independent outer-weight entry product law by the fixed normal projection
followed by the row tensor synthesis.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Exact source-law form of the actual finite normal-jet conditional kernel. -/
theorem actualNormalTensorJetConditionalKernel_eq_flatGaussian_map
    (n r M J : ℕ) (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    actualNormalTensorJetConditionalKernel n r M J d ep =
      ((Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).map
        (fun x ↦ outerWeightTensorSynthesis (r := r) d
          (outerWeightMatrixEuclideanCoordinates n r
            (outerWeightNormalFlatMap n r M ep.1 x))) := by
  let S := (outerWeightTensorSynthesis (r := r) d).comp
    (outerWeightMatrixEuclideanCoordinates n r)
  change ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M).map S) ep = _
  rw [Kernel.map_apply _ S.measurable,
    initialization_hiddenTaylorNormalConditionalKernel_eq_flatGaussian_map]
  rw [Measure.map_map S.measurable (measurable_outerWeightNormalFlatMap n r M ep.1)]
  rfl

#print axioms actualNormalTensorJetConditionalKernel_eq_flatGaussian_map

end

end MMNNTrain
