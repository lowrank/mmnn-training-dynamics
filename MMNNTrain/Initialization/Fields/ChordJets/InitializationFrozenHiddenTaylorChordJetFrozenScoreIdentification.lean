import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualNormalIdentification
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorNormalScoreIntegrable

/-!
# Zeroth sampled chord jet as the frozen projected normal score

At each pair of compactified endpoints, the smooth normal chart field is
the actual normal summand of the frozen candidate score, tested against a
coordinate covector.
-/

namespace MMNNTrain

noncomputable section

/-- The zeroth sampled chart field is the frozen normal score evaluated on
the environment's compactified chord section and the selected normal rows. -/
theorem frozenChordSampledNormalJet_zero_eq_frozenNormalScore
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    (i : Fin r) (u v : ℝ) :
    frozenChordSampledNormalJet (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
      e A target x i 0 (u, v) =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A
      (outerWeightNormalFlatMap n r M e x) target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e)
      ((EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ i)) := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply_of_continuous
    n r M e A (outerWeightNormalFlatMap n r M e x) htarget
    (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e)]
  simp only [frozenChordSampledNormalJet, weightedChordJet,
    outerWeightMatrixNormalResponseAction_apply]
  rw [← outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest_zero]
  simp [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
    frozenHiddenTaylorChordCoefficientField, mul_comm]

#print axioms frozenChordSampledNormalJet_zero_eq_frozenNormalScore

end

end MMNNTrain
