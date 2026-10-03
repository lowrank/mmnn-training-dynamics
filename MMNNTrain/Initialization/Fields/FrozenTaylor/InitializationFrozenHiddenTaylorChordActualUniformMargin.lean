import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUniformGridLowerEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorChordActualNormalControl

/-!
# Uniform literal chord-score margin from the sampled normal chart

This is a deterministic eventwise splice: a finite-grid Gaussian normal
margin first extends across the chord square, then the scaled-factorial
Taylor error transfers it to the literal score.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On simultaneous chart and scaled-factorial good events, every literal
compactified chord score has the sampled-normal margin minus the Taylor
comparison envelope. -/
theorem norm_actualCompactifiedChordScore_uniformLower_of_sampledNormalGrid
    {n r M N : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    {L K chartBound lower margin : ℝ}
    (z : InitializationCoordinate n r → ℝ)
    (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1)
    (hchart : outerWeightMatrixEuclideanCoordinates n r
      (initializationOuterWeightMatrix n r z) ∈
        frozenChordJetUniformC1GoodSourceEvent (M := M)
          (fixedParametersOfUniformFixedBlock (r := r)
            (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
              (outerWeightMatrixEnvironmentTuple n r z))) hn hfrequency
          (outerWeightMatrixEnvironmentTuple n r z)
          (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
            (outerWeightMatrixEnvironmentTuple n r z)).mulVec
              (initializationOuterWeightMatrix n r z k))
          target.eval target.continuous_eval K)
    (hthreshold : 9 * Real.sqrt (6 * K) ≤ chartBound)
    (hgrid : ∀ q ∈ compactifiedChordEndpointGrid N,
      lower ≤ ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M)
          (fixedParametersOfUniformFixedBlock (r := r)
            (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
              (outerWeightMatrixEnvironmentTuple n r z)))
          (outerWeightMatrixEnvironmentTuple n r z)
          (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
            (outerWeightMatrixEnvironmentTuple n r z)).mulVec
              (initializationOuterWeightMatrix n r z k)) target.eval
          (outerWeightMatrixEuclideanCoordinates n r
            (initializationOuterWeightMatrix n r z)) i 0 q) :
            EuclideanSpace ℝ (Fin r))‖)
    (hmesh : chartBound * (4 / N) ≤ lower - margin)
    (hscaled : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
      n r B A W H L) :
    ∀ p : CompactifiedChordEndpoint,
      margin - Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1 ≤
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2‖ := by
  have hfrequencyRaw : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    intro j
    simpa only [uniformFixedBlockFromOuterWeightMatrixEnvironment_apply,
      fixedParametersOfUniformFixedBlock, initializationUniformFixedBlock,
      decodeInitialization_innerFrequency] using hfrequency j
  intro p
  have hnormal := frozenChordSampledNormalJet_vector_uniformLower_on_goodEvent
    (M := M) (N := N)
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z))) hn hN hfrequency
    (outerWeightMatrixEnvironmentTuple n r z)
    (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
      (outerWeightMatrixEnvironmentTuple n r z)).mulVec
        (initializationOuterWeightMatrix n r z k))
    target.eval target.continuous_eval
    (outerWeightMatrixEuclideanCoordinates n r (initializationOuterWeightMatrix n r z))
    hK hchart hthreshold hgrid hmesh p.2.1 p.2.2
  have hactual := norm_frozenChordSampledNormalJet_zero_le_actual_add_scaledFactorialEnvelope
    B A W H M target p z (Nat.ne_of_gt hn) hL hcenter hB hA hW hH
    hscaled hfrequencyRaw
  have hnormal' : margin ≤ ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z)))
        (outerWeightMatrixEnvironmentTuple n r z)
        (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
            (initializationOuterWeightMatrix n r z k)) target.eval
        (outerWeightMatrixEuclideanCoordinates n r
          (initializationOuterWeightMatrix n r z)) i 0 (p.1.1, p.1.2))‖ := by
    simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using hnormal
  linarith

#print axioms norm_actualCompactifiedChordScore_uniformLower_of_sampledNormalGrid

end

end MMNNTrain
