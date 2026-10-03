import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffDiskFullEntryThreshold
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCalibratedHSEventTail

/-!
# Canonical disk-event charge in the zero-cutoff map ledger

The radius-seven event already has a calibrated `2δ` failure bound. At the
canonical quarter-allocation this is one half of the shared tolerance.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The literal radius-seven disk failure in the zero-cutoff map ledger
costs at most `q/2` on the logarithmic-rank schedule. -/
theorem eventually_measureReal_zeroCutoffDiskEvent_compl_le_half_logTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1
      let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
      let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
      let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
        n N Henv delta
      let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
            n r 7 N (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
            energyBound (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
            meshError W)ᶜ ≤ q / 2 := by
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  filter_upwards [hrank, hqSmall, eventually_gt_atTop 1] with n hrank hqSmall hn
  dsimp only at hqSmall ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let nodeBound := complexDiskLatticeNodeThreshold r 7 N (delta / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta
  let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    nodeBound energyBound biasBound
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N Henv delta
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta]; linarith
  have hN : 0 < N := by
    dsimp only [N, initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice]
    exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
      n r _ _ 1
  obtain ⟨hnode, henergy, hbias, houtput, houter⟩ :=
    complexDiskLattice_radiusSeven_unionBudgets_of_le_one n r N hn0 hr0 hN hdeltaOne
  have hraw := measureReal_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_compl_le
    n r N hn0 hr0 hN hdelta hnode henergy hbias houtput houter
  simpa only [r, q, delta, N, energyBound, nodeBound, biasBound, Henv,
    meshError, W, show 2 * (q / 4) = q / 2 by ring] using hraw

#print axioms eventually_measureReal_zeroCutoffDiskEvent_compl_le_half_logTail

end

end MMNNTrain
