import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapChargeAbsorption
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffDiskSourceCubicScheduledTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeNormWidthTail

/-!
# Canonical probability tail for the zero-cutoff actual-map error

The four literal failures in the deterministic map ledger are charged by the
existing full-entry Gaussian, radius-seven disk, cubic source, and physical
amplitude-energy bounds. Their sum fits a stronger inverse-log tolerance.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The correlated actual-map error is below `n⁻⁹` except on an inverse-log
event at the canonical logarithmic-rank, disk-mesh, and Taylor schedule. -/
theorem eventually_measureReal_zeroCutoffActualMapTailEvent_le_logTail
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationZeroCutoffActualMapTailEvent n r M target expansion tau
            (1 / (n : ℝ) ^ 9)) ≤ logarithmicTailTolerance n (D + 4) := by
  have hraw := eventually_measureReal_zeroCutoffActualMapTailEvent_le_rawFailures
    target hR hD lambda
  have hentry := eventually_measureReal_fullEntryEvent_diskOuter_compl_le_logTail hR hD
  have hdisk := eventually_measureReal_zeroCutoffDiskEvent_compl_le_half_logTail hR hD
  have hsource := eventually_measureReal_sourceInitialAmplitudeL2HilbertTail_disk_cubic_le
    hR hD
  have hamp := eventually_measureReal_standardizedOutputAmplitudeNorm_gt_width_logarithmicRank_le R
  have habsorb := eventually_zeroCutoffActualMap_failureCharges_le_logTail hD
  filter_upwards [hraw, hentry, hdisk, hsource, hamp, habsorb] with
    n hraw hentry hdisk hsource hamp habsorb
  dsimp only at hraw hentry hdisk hsource hamp habsorb ⊢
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
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let B := fullEntryGaussianTrainableThreshold n r q
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hcharge :
      μ.real (fullEntryEvent n r B B W B)ᶜ +
        μ.real (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound meshError W)ᶜ +
        μ.real (initializationSourceInitialAmplitudeL2HilbertTailEvent
          n r ((n : ℝ) ^ 3)) +
        μ.real {z | (n : ℝ) <
          ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖} ≤
        (5 / 2 : ℝ) * q + 1 / (n : ℝ) ^ 2 + Real.exp (-(n : ℝ) / 4) := by
    dsimp only [μ, r, q, delta, N, energyBound, nodeBound, biasBound,
      Henv, meshError, W, B] at hentry hdisk hsource hamp ⊢
    linarith
  calc
    μ.real (initializationZeroCutoffActualMapTailEvent n r M target expansion tau
        (1 / (n : ℝ) ^ 9)) ≤
      μ.real (fullEntryEvent n r B B W B)ᶜ +
        μ.real (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound meshError W)ᶜ +
        μ.real (initializationSourceInitialAmplitudeL2HilbertTailEvent
          n r ((n : ℝ) ^ 3)) +
        μ.real {z | (n : ℝ) <
          ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖} := by
          simpa only [μ, r, q, delta, N, energyBound, nodeBound, biasBound,
            Henv, meshError, W, M, tau, expansion, B] using hraw
    _ ≤ (5 / 2 : ℝ) * q + 1 / (n : ℝ) ^ 2 + Real.exp (-(n : ℝ) / 4) := hcharge
    _ ≤ logarithmicTailTolerance n (D + 4) := by simpa only [q] using habsorb

#print axioms eventually_measureReal_zeroCutoffActualMapTailEvent_le_logTail

end

end MMNNTrain
