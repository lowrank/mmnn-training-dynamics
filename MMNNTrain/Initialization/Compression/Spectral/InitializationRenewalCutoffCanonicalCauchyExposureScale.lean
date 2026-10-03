import MMNNTrain.Initialization.Compression.Spectral.InitializationRenewalCutoffFiniteRankRadiusScale
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10CauchyZeroCutoffMeshResolvedLogDegree
import MMNNTrain.Initialization.ProbabilityBounds.InitializationGeneralDeltaStrictComplementGlobalTail

/-!
# Canonical Cauchy exposure at the renewal cutoff

The selected mesh and logarithmic Taylor degree bound the direct-Taylor
Cauchy remainder by its requested tolerance. The dimension-normalized
renewal cutoff cancels the rank-sized lower Gaussian radius, leaving only
the tolerance-radius product and an explicit width-power quantile.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The canonical logarithmic degree controls the precise Cauchy envelope
used by the adaptive cutoff-band Hilbert--Schmidt event. -/
theorem canonicalDirectTaylorH10CauchyRemainderEnvelope_le
    (n r : ℕ) (hn : n ≠ 0) {delta tolerance : ℝ}
    (htolerance : 0 < tolerance) :
    let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r delta 1
    let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N H delta
    let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
      n r delta
    let M := generalDeltaStrictTailDegree n r delta 1 tolerance
    initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ tolerance := by
  dsimp only
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N H delta
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let M := generalDeltaStrictTailDegree n r delta 1 tolerance
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact Real.sqrt_nonneg _
  have hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W 1 := by
    simpa only [N, energyBound, W,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice] using
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution_of_choice
        n r energyBound W 1 hW (by norm_num)
  simpa only [M, generalDeltaStrictTailDegree,
    initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree]
    using initializationDirectTaylorH10CauchyRemainderEnvelope_meshResolvedLogDegree_le
      n r N energyBound meshError W 1 tolerance hn hW htolerance hresolution

/-- The Cauchy exposure factor in the cutoff-band Hilbert--Schmidt radius
has an explicit dimension-free cutoff contribution at the canonical mesh
and Taylor degree. -/
theorem canonicalCauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le
    (n r : ℕ) (hn : n ≠ 0) {delta tolerance : ℝ}
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (htolerance : 0 < tolerance) :
    let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r delta 1
    let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N H delta
    let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
      n r delta
    let M := generalDeltaStrictTailDegree n r delta 1 tolerance
    (initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError W M + renewalScalePositiveStrictCutoff n r M) *
      initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
      tolerance * initializationLowerCutoffFiniteRankGaussianRadius r M delta +
        (n : ℝ) ^ (-(1 : ℝ) / 8) *
          (Real.sqrt ((4 / 3 : ℝ) * (Real.log delta⁻¹ + 1 / 2)) + 1) := by
  dsimp only
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N H delta
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let M := generalDeltaStrictTailDegree n r delta 1 tolerance
  have hC : initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ tolerance := by
    simpa only [N, energyBound, H, meshError, W, M] using
      canonicalDirectTaylorH10CauchyRemainderEnvelope_le n r hn htolerance
  simpa only [N, energyBound, H, meshError, W, M] using
    cauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le
      n r M hn hdelta hdeltaOne
      (initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError W M) tolerance hC

/-- The actual positive-cutoff schedule gives a tenth-power exposure bound
before the remaining row, kick, and residual factors enter the
Hilbert--Schmidt radius. -/
theorem eventually_positiveFineCanonicalCauchyExposure_le_two_tenthPower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      let tolerance := 1 / (n : ℝ) ^ 20
      let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1
      let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
      let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
      let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
        n N H delta
      let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
      let M := generalDeltaStrictTailDegree n r delta 1 tolerance
      (initializationDirectTaylorH10CauchyRemainderEnvelope
          n r N energyBound meshError W M + renewalScalePositiveStrictCutoff n r M) *
        initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
          2 * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
  have hlower := eventually_positiveFineLowerCutoffFiniteRankRadius_le_fortiethPower hR hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  filter_upwards [hlower, hrank, hqOne, eventually_ge_atTop 2] with
    n hlower hrank hqOne hn
  dsimp only at hlower ⊢
  let r := logarithmicHiddenRank R n
  let delta := logarithmicTailTolerance n (D + 5) / 4
  let tolerance : ℝ := 1 / (n : ℝ) ^ 20
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N H delta
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let M := generalDeltaStrictTailDegree n r delta 1 tolerance
  have hdelta : 0 < delta := by
    dsimp only [delta]
    have hq := logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)
    positivity
  have hdeltaOne : delta ≤ 1 := by
    dsimp only [delta]
    linarith
  have htolerance : 0 < tolerance := by
    dsimp only [tolerance]
    positivity
  have hC : initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ tolerance := by
    simpa only [N, energyBound, H, meshError, W, M] using
      canonicalDirectTaylorH10CauchyRemainderEnvelope_le
        n r (by omega) htolerance
  simpa only [r, delta, tolerance, N, energyBound, H, meshError, W, M] using
    cauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le_two_tenthPower
      n r M (by omega) hdelta hdeltaOne hC hlower

#print axioms canonicalDirectTaylorH10CauchyRemainderEnvelope_le
#print axioms canonicalCauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le
#print axioms eventually_positiveFineCanonicalCauchyExposure_le_two_tenthPower

end

end MMNNTrain
