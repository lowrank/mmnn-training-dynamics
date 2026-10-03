import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandRankSizedHSEventTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibration
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEventMeasurable

/-!
# Calibrated Cauchy charge in the adaptive Hilbert--Schmidt event

The raw radius-seven disk event has failure probability at most `2 * δ`.
Insert that bound into the rank-sized Hilbert--Schmidt event ledger, without
replacing the three remaining literal tails by unrelated coarse bounds.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The calibrated radius-seven raw Cauchy event has failure at most `2 * δ`. -/
theorem measureReal_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_compl_le
    (n r N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
        (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
          (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
            (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
            (complexDiskLatticeEnergyThreshold n r (δ / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r δ))ᶜ ≤ 2 * δ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let G := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
    n r N δ
  have hG : MeasurableSet G :=
    measurableSet_initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
      n r N δ
  have hlower : 1 - 2 * δ ≤ μ.real G := by
    simpa only [μ, G, initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent]
      using
        initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_radiusSeven_measureReal_lower_tail_calibrated
          n r N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget
          houtputBudget houterBudget
  have hsum : μ.real G + μ.real Gᶜ = 1 := probReal_add_probReal_compl hG
  change μ.real Gᶜ ≤ 2 * δ
  linarith

/-- At a rank-sized lower exposure, the Cauchy failure in the conditional
Hilbert--Schmidt ledger costs only `2 * δ`. -/
theorem measureReal_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_calibratedCauchy
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M) (hn : n ≠ 0) (hr : r ≠ 0)
    (sigma B highRadius rowRadius entryRadius : ℝ)
    (hcutoff : sigma ^ 2 ≤ tau ^ 2) (htau : 0 ≤ tau)
    (hB : 0 ≤ B) (hhigh : 0 ≤ highRadius) (hrow : 0 ≤ rowRadius)
    (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius)
    {δ delta : ℝ} (hδ : 0 < δ) (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
    let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
    let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      nodeBound energyBound biasBound
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N H δ
    let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
      n r δ
    let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
    let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
    let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError W M + tau) * lowerRadius) *
        (D + 2 * highRadius +
          (initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound meshError W M + tau) * lowerRadius)))
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ≤
      2 * δ + delta +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outerWeightMatrixAbsTailEvent n r entryRadius) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
  let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    nodeBound energyBound biasBound
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N H δ
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r δ
  let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
  let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
    (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M + tau) * lowerRadius) *
      (D + 2 * highRadius +
        (initializationDirectTaylorH10CauchyRemainderEnvelope
          n r N energyBound meshError W M + tau) * lowerRadius)))
  have hW : 0 ≤ W := by
    dsimp only [W, initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold]
    exact Real.sqrt_nonneg _
  have hmain :
      (μ.map (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
        (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ≤
      μ.real (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
        nodeBound energyBound biasBound meshError W)ᶜ + delta +
        μ.real (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
        μ.real (outputBiasAbsTailEvent n r B) +
        μ.real (outerWeightMatrixAbsTailEvent n r entryRadius) := by
    simpa only [μ, nodeBound, energyBound, biasBound, H, meshError, W,
      lowerRadius, D, rho] using
      measureReal_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_rankSizedRawTails
        expansion condition hreference N nodeBound energyBound biasBound meshError W
        hN hM hn hW sigma B highRadius rowRadius entryRadius htau hcutoff
        hB hhigh hrow hrowRadius hdelta hdeltaOne
  have hraw : μ.real (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)ᶜ ≤ 2 * δ := by
    simpa only [μ, nodeBound, energyBound, biasBound, H, meshError, W] using
      measureReal_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_compl_le
        n r N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
  change (μ.map (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ≤ _
  linarith

#print axioms measureReal_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_compl_le
#print axioms measureReal_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_calibratedCauchy

end

end MMNNTrain
