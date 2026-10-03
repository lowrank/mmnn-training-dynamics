import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaLogDegree
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10CauchyEnvironmentTailRate

/-!
The mesh-resolved Cauchy logarithmic degree specialized to the direct-Taylor
`H^10` strict-complement ledger.

At strict cutoff zero, its deterministic Markov scale is precisely the Cauchy
remainder envelope.  The existing mesh-resolved degree certificate therefore
discharges the otherwise separate scale premise of that ledger.  This is a
source-tail statement only: it supplies neither a residual small-ball bound
nor a covariance or dynamics conclusion.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

local notation "meshResolvedDegreeCertificateOfLogDegree" =>
  initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree

/-- The direct-Taylor `H^10` Cauchy remainder at the mesh-resolved logarithmic
degree is at most the selected positive tolerance. -/
theorem initializationDirectTaylorH10CauchyRemainderEnvelope_meshResolvedLogDegree_le
    (n r N : ℕ) (energyBound meshError W meshD tolerance : ℝ)
    (hn : n ≠ 0) (hW : 0 ≤ W) (htolerance : 0 < tolerance)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N energyBound W meshD) :
    initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound meshError W
      (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
        n r N energyBound meshError W meshD tolerance) ≤ tolerance := by
  let M := initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
    n r N energyBound meshError W meshD tolerance
  have hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N energyBound meshError W meshD M tolerance := by
    simpa only [M] using
      meshResolvedDegreeCertificateOfLogDegree
        n r N energyBound meshError W meshD tolerance htolerance
  have henvelope :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit_of_meshResolution
      n r N energyBound meshError W meshD M hn hcertificate.1 hW hresolution
  simpa only [M, initializationDirectTaylorH10CauchyRemainderEnvelope] using
    henvelope.trans hcertificate.2

/-- At zero strict cutoff, the mesh-resolved logarithmic degree gives the
direct-Taylor strict-complement source tail with no additional Cauchy-scale
hypothesis.  The calibrated Cauchy-event charge remains explicit. -/
theorem measure_directTaylorH10StrictComplementTail_logarithmic_zeroCutoff_meshResolvedLogDegree
    {n r : ℕ} (N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {delta : ℝ} (hdelta : 0 < delta)
    (hnodeBudget : delta / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : delta / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : delta ≤ 4 * (r : ℝ))
    (houtputBudget : delta ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : delta ≤ 4 * (n : ℝ) * (r : ℝ))
    (meshD tolerance scaleA tailD : ℝ) (htolerance : 0 < tolerance)
    (htailD : 0 ≤ tailD) (hlog : 1 < Real.log (n : ℝ))
    (htoleranceScale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution n r N
      (complexDiskLatticeEnergyThreshold n r (delta / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta)
      meshD) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementSourceTailEvent n r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree n r N
          (complexDiskLatticeEnergyThreshold n r (delta / 2))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
              (complexDiskLatticeEnergyThreshold n r (delta / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)) delta)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta)
          meshD tolerance)
        0 (strictComplementMarkovRadius n scaleA tailD)) ≤
      ENNReal.ofReal (2 * delta) + ENNReal.ofReal (logarithmicTailTolerance n tailD) := by
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
    (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)) delta
  let W :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta
  let M := initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
    n r N energyBound meshError W meshD tolerance
  have hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N energyBound meshError W meshD M tolerance := by
    simpa only [M] using
      meshResolvedDegreeCertificateOfLogDegree
        n r N energyBound meshError W meshD tolerance htolerance
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact Real.sqrt_nonneg _
  have henvelope : initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ tolerance := by
    exact initializationDirectTaylorH10CauchyRemainderEnvelope_meshResolvedLogDegree_le
      n r N energyBound meshError W meshD tolerance hn hW htolerance hresolution
  have hscale : 0 * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
      initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound meshError W M ≤
        (Real.log (n : ℝ)) ^ scaleA := by
    simpa only [zero_mul, zero_add] using henvelope.trans htoleranceScale
  simpa only [energyBound, meshError, W, M] using
    measure_directTaylorH10StrictComplementTail_logarithmic N 0 hn hr hN hcertificate.1
      (by norm_num) hdelta hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
      scaleA tailD htailD hlog hscale

/-- The canonical general-failure Cauchy mesh supplies the same zero-cutoff
direct-H10 tail without asking a caller to replay its five elementary union
budget inequalities. -/
theorem measure_directTaylorH10StrictComplementTail_logarithmic_zeroCutoff_generalDeltaLogDegree
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {delta meshD tolerance scaleA tailD : ℝ}
    (hdelta : 0 < delta) (hdeltaone : delta ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (htoleranceScale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementSourceTailEvent n r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
          n r delta meshD tolerance)
        0 (strictComplementMarkovRadius n scaleA tailD)) ≤
      ENNReal.ofReal (2 * delta) + ENNReal.ofReal (logarithmicTailTolerance n tailD) := by
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta meshD
  let nodeBound := complexDiskLatticeNodeThreshold r 7 N (delta / 2)
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
    (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N nodeBound energyBound biasBound)
    delta
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta
  let M := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
    n r delta meshD tolerance
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
      n r energyBound W meshD
  have hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N energyBound W meshD := by
    dsimp only [N]
    exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution_of_choice
      n r energyBound W meshD (Real.sqrt_nonneg _) hmeshD
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact Real.sqrt_nonneg _
  have hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N energyBound meshError W meshD M tolerance := by
    simpa only [N, nodeBound, energyBound, biasBound, meshError, W, M,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree]
      using
        meshResolvedDegreeCertificateOfLogDegree
          n r N energyBound meshError W meshD tolerance htolerance
  have henvelope : initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ tolerance := by
    simpa only [N, nodeBound, energyBound, biasBound, meshError, W, M,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree]
      using
        initializationDirectTaylorH10CauchyRemainderEnvelope_meshResolvedLogDegree_le
          n r N energyBound meshError W meshD tolerance hn hW htolerance hresolution
  have hraw :=
    (initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree
      n r hn hr hdelta hdeltaone hmeshD tolerance htolerance).1
  have hrawGood : 1 - 2 * delta ≤ mu.real
      (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N nodeBound
        energyBound biasBound meshError W) := by
    simpa only [mu, N, nodeBound, energyBound, biasBound, meshError, W,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent] using hraw
  have hcauchy :=
    measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_of_rawGoodEvent_lower
      (M := M) 0 N nodeBound energyBound biasBound meshError W (2 * delta) hrawGood
  have hpair : initializationDirectTaylorH10CauchyEnvironmentPairEvent
      n r N nodeBound energyBound biasBound meshError W =
        (initializationDirectTaylorH10CauchyEnvironmentEvent
          n r N nodeBound energyBound biasBound meshError W) ×ˢ Set.univ := by
    ext p
    simp only [initializationDirectTaylorH10CauchyEnvironmentPairEvent, Set.mem_setOf_eq,
      Set.mem_prod, Set.mem_univ, and_true]
  rw [hpair] at hcauchy
  have htail :=
    measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_of_cauchyEnvironment
      (n := n) (r := r) (M := M) N nodeBound energyBound biasBound meshError W 0 hn hN hcertificate.1
      (by norm_num) (radius := strictComplementMarkovRadius n scaleA tailD)
      (strictComplementMarkovRadius_pos hlog)
  have htailZeroCutoff :
      mu (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M 0
        (strictComplementMarkovRadius n scaleA tailD)) ≤
        mu.map (initializationDirectTaylorH10StrictEnvironmentHigh n r M 0)
          ((initializationDirectTaylorH10CauchyEnvironmentEvent
            n r N nodeBound energyBound biasBound meshError W) ×ˢ Set.univ)ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound meshError W M ^ 2 /
              strictComplementMarkovRadius n scaleA tailD ^ 2) := by
    simpa only [mu, zero_mul, zero_add] using htail
  have henvelopeNonneg : 0 ≤ initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M := by
    unfold initializationDirectTaylorH10CauchyRemainderEnvelope
    exact Real.sqrt_nonneg _
  have hmarkov : (1 / 3 : ℝ) *
      initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError W M ^ 2 /
        strictComplementMarkovRadius n scaleA tailD ^ 2 ≤
          (Real.log (n : ℝ)) ^ (-tailD) := by
    apply strictComplementMarkov_charge_le_logarithmicTail scaleA tailD
      (initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound meshError W M)
      htailD hlog henvelopeNonneg
    exact henvelope.trans htoleranceScale
  calc
    mu (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M 0
        (strictComplementMarkovRadius n scaleA tailD)) ≤
        mu.map (initializationDirectTaylorH10StrictEnvironmentHigh n r M 0)
          ((initializationDirectTaylorH10CauchyEnvironmentEvent
            n r N nodeBound energyBound biasBound meshError W) ×ˢ Set.univ)ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound meshError W M ^ 2 /
              strictComplementMarkovRadius n scaleA tailD ^ 2) := htailZeroCutoff
    _ ≤ ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) :=
      add_le_add hcauchy (ENNReal.ofReal_le_ofReal hmarkov)
    _ = ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal (logarithmicTailTolerance n tailD) := by
      rfl

end

end MMNNTrain
