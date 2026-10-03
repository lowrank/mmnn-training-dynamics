import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScoreProjection
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorChordActualFrozenNorm

/-!
# Literal-score control of the sampled normal chord field

Projection of the frozen score and the scaled-factorial actual-to-frozen
comparison give a direct, pathwise upper bound for the sampled normal field.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The concrete sampled normal score is bounded by the literal compactified
score plus the Euclidean Taylor envelope on the same good event. -/
theorem norm_frozenChordSampledNormalJet_zero_le_actual_add_scaledFactorialEnvelope
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint) {L : ℝ} (z : InitializationCoordinate n r → ℝ)
    (hn : n ≠ 0) (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1) :
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z)))
        (outerWeightMatrixEnvironmentTuple n r z)
        (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
            (initializationOuterWeightMatrix n r z k))
        target.eval
        (outerWeightMatrixEuclideanCoordinates n r
          (initializationOuterWeightMatrix n r z)) i 0 (p.1.1, p.1.2))‖ ≤
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2‖ +
        Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1 := by
  let e := outerWeightMatrixEnvironmentTuple n r z
  let A₀ := initializationOuterWeightMatrix n r z
  have hprojection := norm_frozenChordSampledNormalJet_zero_le_fullScore
    n r M e A₀ target.eval target.continuous_eval p.1.1 p.1.2
  have hb (i : Fin r) :
      (EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ i) = Pi.single i 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hident :
      (fun i : Fin r ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A₀
        target.eval (outerWeightMatrixEnvironmentCompactifiedChordSection
          n r p.1.1 p.1.2 e)
        ((EuclideanSpace.equiv (Fin r) ℝ)
          (EuclideanSpace.basisFun (Fin r) ℝ i))) =
      initializationCompactifiedFrozenFullScore n r M target.eval p z := by
    funext i
    rw [hb]
    rfl
  have hfull := norm_actualCompactifiedScore_ge_frozen_sub_scaledFactorialEnvelope
    B A W H M target p z hn hL hcenter hB hA hW hH hz hfrequency
  rw [hident] at hprojection
  change _ ≤ ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target.eval
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
      p.1.1 p.1.2‖ + _
  change _ ≤ ‖initializationCompactifiedFrozenFullScoreEuclidean
    n r M target.eval p z‖ at hprojection
  linarith

#print axioms norm_frozenChordSampledNormalJet_zero_le_actual_add_scaledFactorialEnvelope

end

end MMNNTrain
