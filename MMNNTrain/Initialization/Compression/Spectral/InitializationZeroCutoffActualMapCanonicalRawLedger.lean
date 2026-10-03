import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapCanonicalCaps

/-!
# Canonical raw probability ledger for the zero-cutoff map error

The calibrated mesh and Taylor degree discharge the Cauchy hypotheses, and
the canonical scalar caps discharge the only remaining deterministic inputs.
The four literal failure probabilities are kept visible for rate absorption.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- On the canonical schedule, the ninth-power map-error tail is charged to
full entry, the radius-seven disk event, the cubic source tail, and the
standardized amplitude shell. No independent map concentration is needed. -/
theorem eventually_measureReal_zeroCutoffActualMapTailEvent_le_rawFailures
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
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
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let B := fullEntryGaussianTrainableThreshold n r q
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      μ.real (initializationZeroCutoffActualMapTailEvent n r M target expansion tau
        (1 / (n : ℝ) ^ 9)) ≤
        μ.real (fullEntryEvent n r B B W B)ᶜ +
        μ.real (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
          energyBound (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
          meshError W)ᶜ +
        μ.real (initializationSourceInitialAmplitudeL2HilbertTailEvent
          n r ((n : ℝ) ^ 3)) +
        μ.real {z | (n : ℝ) <
          ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖} := by
  have hcaps := eventually_zeroCutoffActualMap_canonical_scalarCaps target hR hD lambda
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  filter_upwards [hcaps, hrank, eventually_ge_atTop 2] with n hcaps hrank hn
  dsimp only at hcaps ⊢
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
  have hn0 : n ≠ 0 := by omega
  have hwidth : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < N := by
    dsimp only [N, initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice]
    exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
      n r _ _ 1
  have hM : 10 ≤ M := by
    dsimp only [M, generalDeltaStrictTailDegree,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree,
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree]
    exact ten_le_invTwoPowElevenLogDegree _ _
  have hW : 0 ≤ W := by
    dsimp only [W, initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold]
    exact Real.sqrt_nonneg _
  have htolerance : 0 < 1 / (n : ℝ) ^ 20 := by positivity
  have henvelope : initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ 1 / (n : ℝ) ^ 20 := by
    simpa only [N, energyBound, nodeBound, biasBound, Henv, meshError, W, M]
      using canonicalDirectTaylorH10CauchyRemainderEnvelope_le
        n r hn0 (delta := delta) htolerance
  have hraw := measureReal_initializationZeroCutoffActualMapTailEvent_le_rawFailures
    target hn0 hwidth hN hM expansion tau B B W B nodeBound energyBound
      biasBound meshError hW henvelope hcaps.1 hcaps.2
  simpa only [r, q, delta, N, energyBound, nodeBound, biasBound, Henv, meshError,
    W, M, tau, expansion, B] using hraw

#print axioms eventually_measureReal_zeroCutoffActualMapTailEvent_le_rawFailures

end

end MMNNTrain
