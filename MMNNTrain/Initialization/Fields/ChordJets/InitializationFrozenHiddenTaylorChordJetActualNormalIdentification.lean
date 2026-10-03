import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSampledRectangle
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetMeasurability

/-!
# Identification of the sampled chart jet with the literal normal family

The smooth sampled chart field is the same finite normal-response family
whose actual conditional law was established at each endpoint pair.
-/

namespace MMNNTrain

noncomputable section

/-- The sampled smooth jet is the corresponding coordinate of the literal
environment-dependent frozen normal-response family. -/
theorem frozenChordSampledNormalJet_eq_environmentDependentNormalFamily
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    (i : Fin r) (j : Fin 10) (u v : ℝ) :
    frozenChordSampledNormalJet (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
      e A target x i j (u, v) =
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
      n r M (r * 10) target
      (outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection n r u v)
      (outerWeightNormalJetCoordinateCovectors r 10)
      ((e, A), outerWeightNormalFlatMap n r M e x)
      (finProdFinEquiv (i, j)) := by
  rw [frozenChordSampledNormalJet]
  simp only [weightedChordJet,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily,
    outerWeightMatrixNormalResponseAction_apply,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient_eq,
    outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection,
    outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
    outerWeightNormalJetCoordinateCovectors,
    Equiv.symm_apply_apply]
  simp [frozenHiddenTaylorChordCoefficientField, mul_comm]

#print axioms frozenChordSampledNormalJet_eq_environmentDependentNormalFamily

end

end MMNNTrain
