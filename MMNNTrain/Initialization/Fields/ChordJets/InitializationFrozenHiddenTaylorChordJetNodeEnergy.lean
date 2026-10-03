import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSharedCapsUniformEvent
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionEnergyEvent

/-!
# Scalar energy of the zeroth sampled chord coefficient

The coefficient energy in the shared initialization event is exactly the
squared source-vector norm feeding the projected Gaussian normal field at
each chart node. This keeps the lower-energy hypothesis attached to the
same field used by the chart Sobolev estimate.
-/

namespace MMNNTrain

noncomputable section

/-- The zeroth chart coefficient has exactly the existing common-section
energy, with the environment-selected kernel and phase matrix. -/
theorem frozenChordCoefficient_zero_energy_eq_commonSectionEnergy
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (u v : ℝ) :
    (∑ k : Fin n,
      frozenHiddenTaylorChordCoefficientField (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
        e A target k 0 (u, v) ^ 2) =
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 u v)
          (e, A) := by
  have hsection :
      innerKernelCompactifiedChordEndpointJetTest
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) u v 0 =
        outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e := by
    simpa only [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest] using
      outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest_zero n r u v e
  simp only [frozenHiddenTaylorChordCoefficientField,
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient,
    outerWeightMatrixEnvironmentCompactifiedChordSectionFamily, hsection]

/-- The shared initialization event gives the scalar coefficient-energy
floor at every compactified chord node for the very same frozen chart field. -/
theorem frozenChordCoefficient_zero_energy_ge_on_sharedEvent
    {n r M : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (p : CompactifiedChordEndpoint) :
    energyFloor ≤
      ∑ k : Fin n,
        frozenHiddenTaylorChordCoefficientField (M := M)
          (fixedParametersOfUniformFixedBlock (r := r)
            (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
              (outerWeightMatrixEnvironmentTuple n r z)))
          (outerWeightMatrixEnvironmentTuple n r z)
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst target.eval k 0 (p.1.1, p.1.2) ^ 2 := by
  rw [frozenChordCoefficient_zero_energy_eq_commonSectionEnergy]
  exact hz.1 p

#print axioms frozenChordCoefficient_zero_energy_eq_commonSectionEnergy
#print axioms frozenChordCoefficient_zero_energy_ge_on_sharedEvent

end

end MMNNTrain
