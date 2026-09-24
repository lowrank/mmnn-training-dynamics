import MMNNTrain.InitializationFrozenHiddenTaylorChordJetActualFlatGoodEvent
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledSharedTotalAmplitudeUniformLogEvent
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledMeshSlack
import MMNNTrain.InitializationFrozenHiddenTaylorChordActualScoreErrorSchedule
import MMNNTrain.InitializationKernelAdaptedChordGridGaussianQuantileAdmissibility

/-!
# Scheduled positive actual-score margin on the flat-source good event

The width-cutoff chart mesh spends half the normal node margin. The scaled-
factorial Taylor comparison spends at most another eighth, leaving a strictly
positive uniform literal actual-score norm.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

/-- Eventually, every augmented-shared sample whose realized outer matrix
belongs to the concrete flat-source good event has a uniform positive literal score. -/
theorem eventually_actualCompactifiedChordScore_lower_on_scheduledFlatGoodEvent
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
      ∀ (hn0 : 0 < n) (z : InitializationCoordinate n r → ℝ)
        (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
          n r M target energyFloor (Real.log (n : ℝ)) residualCap B B W B L)
        (_hx : outerWeightMatrixEuclideanCoordinates n r
          (initializationOuterWeightMatrix n r z) ∈
            frozenChordJetActualScoreFlatGoodSourceEvent (M := M) z
              hn0
              (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
                hn0.ne' target z hz.1).1 target K energyFloor N),
      ∀ p : CompactifiedChordEndpoint,
        Real.sqrt (energyFloor / 100) / 8 ≤
          ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
              p.1.1 p.1.2‖ := by
  have hRpos : 0 < R := by linarith
  have hshared := eventually_frozenChordJet_scheduledSharedTotalAmplitude_uniformLogEvent
    hRpos hD target
  have hmesh := eventually_scheduledChordJet_widthCutoffMesh_marginSlack hR hD target
  have herror := eventually_scaledFactorialChordActualScoreError_le_scheduledNodeMargin
    hR hD target
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hshared, hmesh, herror, hqSmall,
    hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop (1 : ℕ)]
      with n hshared hmesh herror hqSmall hlog hn
  dsimp only at hshared hmesh herror ⊢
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
  have hn0 : 0 < n := by omega
  refine ⟨hn0, ?_⟩
  have hr0 : 0 < r := hshared.1.2
  have hN : 0 < N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
    n r (n : ℝ) 1
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hqOne : q ≤ 1 := hqSmall.le
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hcenter : 1 ≤ ((n : ℝ) + 1) * B :=
    fullEntryGaussianTrainableThreshold_center (by omega : 1 ≤ n) hq hqOne
  have hL : 1 ≤ L := by
    apply one_le_factorialCauchyAllOrderCalibrationAmplitude (by omega : r ≠ 0)
      (by positivity : 0 < q / 8)
    have hrReal : (1 : ℝ) ≤ r := by exact_mod_cast hr0
    linarith
  have hC := frozenChordJetScheduledEnergyConstant_nonneg target hD
  have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog
  have hK : 0 < K := by dsimp [K]; positivity
  have hresidual : 0 ≤ residualCap := by
    dsimp [residualCap]
    exact add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hu : 0 ≤ u := by
    dsimp [u]
    exact div_nonneg (logarithmicTailTolerance_pos hn (D + 2)).le
      (by positivity)
  have hfloor : 0 ≤ energyFloor := by dsimp [energyFloor]; positivity
  have huPos : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hn (D + 2))
      (by positivity)
  have hmarginPos : 0 < Real.sqrt (energyFloor / 100) / 8 := by
    have hfloorPos : 0 < energyFloor := by
      dsimp [energyFloor]
      positivity
    exact div_pos (Real.sqrt_pos.2 (div_pos hfloorPos (by norm_num))) (by norm_num)
  refine ⟨hmarginPos, ?_⟩
  have hmesh' : Real.log (n : ℝ) * (4 / (N : ℝ)) ≤
      Real.sqrt (energyFloor / 100) / 2 -
        Real.sqrt (energyFloor / 100) / 4 := by
    simpa only [N, energyFloor, u, residualCap, B, q, r] using hmesh
  have hmesh'' : Real.log (n : ℝ) * (4 / (N : ℝ)) ≤
      Real.sqrt (energyFloor / 100) -
        Real.sqrt (energyFloor / 100) / 4 := by
    nlinarith [Real.sqrt_nonneg (energyFloor / 100)]
  intro hnPos z hz hx p
  have hpath := norm_actualCompactifiedChordScore_uniformLower_on_flatGoodSourceEvent
    (margin := Real.sqrt (energyFloor / 100) / 4)
    target hnPos hN hK hL hcenter hB hB hW hB hfloor
    hshared.2.1 hmesh'' z hz hx p
  have herror' : Real.sqrt (r : ℝ) *
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M B L W B (B + target.coefficientSum) 1 ≤
        Real.sqrt (energyFloor / 100) / 8 := by
    simpa only [r, M, B, W, L, residualCap, u, energyFloor, q] using herror
  have hresult : Real.sqrt (energyFloor / 100) / 4 -
      Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M B L W B (B + target.coefficientSum) 1 ≤
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2‖ := by
    simpa only [r, M, B, W, L, energyFloor] using hpath
  linarith

end

end MMNNTrain
