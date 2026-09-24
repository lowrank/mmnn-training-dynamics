import MMNNTrain.InitializationFrozenHiddenTaylorChordActualScheduledFlatGoodMargin
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetUnconditionalPathwise

/-!
# Scheduled positive actual-score margin from selected chart and grid outcomes

The existing scheduled flat-source theorem and the realized selected-source
bridge give a literal uniform score lower bound without exposing flat-source
membership as a premise.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

/-- At logarithmic rank, selected chart and node-grid good outcomes imply the
same positive uniform literal actual-score margin as the flat-source event. -/
theorem eventually_actualCompactifiedChordScore_lower_on_scheduledSelectedGood
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let M := r / 4
      let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        n r (n : ℝ) 1
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
      let energyFloor := u ^ 2 / 6
      let K := frozenChordJetScheduledEnergyConstant target D *
        Real.log (Real.log (n : ℝ)) + 1
      0 < n ∧ 0 < Real.sqrt (energyFloor / 100) / 8 ∧
      10 * residualCap ^ 2 ≤ 3 * K ∧
      ∀ (hn0 : 0 < n) (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
        (z : InitializationCoordinate n r → ℝ)
        (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
          n r M target energyFloor (Real.log (n : ℝ)) residualCap B B W B L),
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd ∉ frozenChordJetSelectedNormalMatrixChartBadEvent (M := M)
          hn0 (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)
          (mem_frozenChordJetExposedChartBudgetEvent_of_augmentedSharedEvent
            hn0.ne' target (by
              dsimp [residualCap]
              exact add_nonneg
                (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
                (frozenResidualNormLogarithmicRadius_nonneg n (D + 3)))
              hcalibration z hz).1 target K →
        (¬ ∃ q ∈ compactifiedChordEndpointGrid N,
          ‖chordNodeSampledNormalVector n r M
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst) target.eval q.1 q.2
              (initializationOuterWeightMatrix n r z)‖ ^ 2 ≤ energyFloor / 100) →
        ∀ p : CompactifiedChordEndpoint,
          Real.sqrt (energyFloor / 100) / 8 ≤
            ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
              (nonAmplitudeEnvironmentTuple n r z) target.eval
              (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                p.1.1 p.1.2‖ := by
  have hflat := eventually_actualCompactifiedChordScore_lower_on_scheduledFlatGoodEvent
    hR hD target
  have henergy := eventually_frozenChordJet_scheduledEnergyCalibration (R := R) hD target
  filter_upwards [hflat, henergy] with n hflat henergy
  dsimp only at hflat henergy ⊢
  rcases hflat with ⟨hn, hmargin, hflat⟩
  refine ⟨hn, hmargin, henergy, ?_⟩
  intro hn0 hcalibration z hz hchart hgrid p
  have hresidual : 0 ≤ fullEntryGaussianTrainableThreshold n
        (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
      target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3) := by
    exact add_nonneg
      (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hx := mem_frozenChordJetActualScoreFlatGoodSourceEvent_of_selectedGood
    hn0 target hresidual hcalibration z hz hchart hgrid
  exact hflat hn0 z hz hx p

#print axioms eventually_actualCompactifiedChordScore_lower_on_scheduledSelectedGood

end

end MMNNTrain
