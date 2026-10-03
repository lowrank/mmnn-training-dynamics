import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandSmallFieldBound
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCalibratedHSEventTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandGaussianTailLedger

/-!
# Raw probability ledger for the adaptive cutoff-band small field

The small field is deterministic on the same Cauchy and exposed four-bound
event used by the conditional null-field calculation. This file charges that
event's failure with the finite-rank lower-amplitude and literal Gaussian
tails, without assuming a strict-reference condition.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exposed lower-radius, high-source, residual, and row event has the
finite-rank Gaussian lower-radius charge and three literal raw tails. -/
theorem measureReal_map_initializationAdaptiveCutoffBandInitialBoundsRowEvent_compl_le_finiteRank
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (sigma tau B highRadius rowRadius entryRadius : ℝ)
    (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
    let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
        target.continuous_eval tau lowerRadius highRadius D rowRadius)ᶜ ≤
      delta +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outerWeightMatrixAbsTailEvent n r entryRadius) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    μ.map (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)
  let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
  let initial := initializationAdaptiveCutoffBandInitialBoundsEvent n r M target.eval
    target.continuous_eval tau lowerRadius highRadius D
  let row := initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius
  let joint := initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
    target.continuous_eval tau lowerRadius highRadius D rowRadius
  have hJointENN : ν jointᶜ ≤ ν initialᶜ + ν rowᶜ := by
    simpa only [joint, initial, row] using
      measure_initializationAdaptiveCutoffBandInitialBoundsRowEvent_compl_le
        ν target.eval target.continuous_eval tau lowerRadius highRadius D rowRadius
  have hJointReal : ν.real jointᶜ ≤ ν.real initialᶜ + ν.real rowᶜ := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hJointENN
    change (ν jointᶜ).toReal ≤ (ν initialᶜ + ν rowᶜ).toReal at h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    exact h
  have hInitial : ν.real initialᶜ ≤
      delta + μ.real (initializationActualStrictHighSourceTailEvent
        n r M tau highRadius) + μ.real (outputBiasAbsTailEvent n r B) := by
    simpa only [ν, μ, initial, lowerRadius, D] using
      measureReal_map_initializationAdaptiveCutoffBandInitialBoundsEvent_compl_le_finiteRank
        hn sigma tau highRadius B hdelta hdeltaOne hcutoff
        target.eval target.continuous_eval
  have hRowENN : ν rowᶜ ≤ μ (outerWeightMatrixAbsTailEvent n r entryRadius) := by
    simpa only [ν, μ, row] using
      measure_map_initializationAdaptiveCutoffBandRowEnvelopeEvent_compl_le_outerWeightMatrixTail
        (M := M) sigma rowRadius entryRadius hrowRadius
  have hRow : ν.real rowᶜ ≤ μ.real (outerWeightMatrixAbsTailEvent n r entryRadius) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hRowENN
  dsimp only [ν, μ, joint, lowerRadius, D] at hJointReal ⊢
  linarith

/-- At the calibrated radius-seven Cauchy threshold, the small field costs
two disk-event shares, the finite-rank lower-radius share, and three literal
Gaussian tails. No reference-condition hypothesis is required. -/
theorem measureReal_initializationPostFirstKickHighSmallSmallErrorField_le_rawTails
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion tau sigma B highRadius rowRadius entryRadius : ℝ)
    (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (hrow : 0 ≤ rowRadius) (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius)
    (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M)
    {δ delta : ℝ} (hδ : 0 < δ) (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
    let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
    let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
    let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      nodeBound energyBound biasBound
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N Henv δ
    let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
    let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
    let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
    let E := (initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M + tau) * lowerRadius
    let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * highRadius + E)))
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | lowerRadius * rho < ‖initializationPostFirstKickHighSmallSmallErrorField
        target (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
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
  let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    nodeBound energyBound biasBound
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N Henv δ
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
  let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
  let E := (initializationDirectTaylorH10CauchyRemainderEnvelope
    n r N energyBound meshError W M + tau) * lowerRadius
  let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
    (2 * E * (D + 2 * highRadius + E)))
  have hsmall : μ.real
      {z | lowerRadius * rho < ‖initializationPostFirstKickHighSmallSmallErrorField
        target (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      μ.real (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
        nodeBound energyBound biasBound meshError W)ᶜ +
      (μ.map (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
        (initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
          target.continuous_eval tau lowerRadius highRadius D rowRadius)ᶜ := by
    simpa only [μ, nodeBound, energyBound, biasBound, Henv, meshError, W,
      lowerRadius, D, E, rho] using
      measureReal_initializationPostFirstKickHighSmallSmallErrorField_cutoffBand_le
        target hn expansion N hN hM nodeBound energyBound biasBound meshError W
        sigma tau lowerRadius D highRadius rowRadius htau hcutoff hrow
  have hCauchy : μ.real (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)ᶜ ≤ 2 * δ := by
    simpa only [μ, nodeBound, energyBound, biasBound, Henv, meshError, W] using
      measureReal_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_compl_le
        n r N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
  have hbounds :
      (μ.map (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
        (initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
          target.continuous_eval tau lowerRadius highRadius D rowRadius)ᶜ ≤
      delta + μ.real (initializationActualStrictHighSourceTailEvent
        n r M tau highRadius) + μ.real (outputBiasAbsTailEvent n r B) +
        μ.real (outerWeightMatrixAbsTailEvent n r entryRadius) := by
    simpa only [μ, lowerRadius, D] using
      measureReal_map_initializationAdaptiveCutoffBandInitialBoundsRowEvent_compl_le_finiteRank
        target hn sigma tau B highRadius rowRadius entryRadius hcutoff hrowRadius
        hdelta hdeltaOne
  dsimp only [μ, nodeBound, energyBound, biasBound, Henv, meshError, W,
    lowerRadius, D, E, rho] at hsmall hCauchy hbounds ⊢
  linarith

/-- At the shared finite Gaussian thresholds, the small-field failure costs
only the full-entry and disk allocations; unlike the null field there is no
conditional Markov charge. -/
theorem measureReal_initializationPostFirstKickHighSmallSmallErrorField_le_gaussianCalibrated
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion tau sigma : ℝ) (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M)
    {q δ : ℝ} (hq : 0 < q)
    (hqBudget : q ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ))
    (hδ : 0 < δ) (hδOne : δ ≤ 1)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    let B := fullEntryGaussianTrainableThreshold n r q
    let Wfull := fullEntryGaussianOuterThreshold n r q
    let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
    let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M Wfull δ
    let rowRadius := (r : ℝ) * Wdisk
    let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
    let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
    let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
    let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      nodeBound energyBound biasBound
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N Henv δ
    let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M δ
    let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
    let E := (initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError Wdisk M + tau) * lowerRadius
    let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * E * (D + 2 * highRadius + E)))
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | lowerRadius * rho < ‖initializationPostFirstKickHighSmallSmallErrorField
        target (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      2 * q + (9 / 2 : ℝ) * δ := by
  dsimp only
  let B := fullEntryGaussianTrainableThreshold n r q
  let Wfull := fullEntryGaussianOuterThreshold n r q
  let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M Wfull δ
  let rowRadius := (r : ℝ) * Wdisk
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hhigh : 0 ≤ highRadius := by
    unfold highRadius initializationStrictHighFiniteRankGaussianSourceRadius
      initializationStrictHighFiniteRankGaussianAmplitudeRadius
    positivity
  have hrow : 0 ≤ rowRadius := by
    dsimp only [rowRadius, Wdisk,
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold]
    positivity
  have hraw :=
    measureReal_initializationPostFirstKickHighSmallSmallErrorField_le_rawTails
      target hn hr expansion tau sigma B highRadius rowRadius Wdisk
      htau hcutoff hrow le_rfl N hN hM hδ hδ hδOne
      hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
  have hgauss := measureReal_adaptiveCutoffBandGaussianTails_le
    n r M hn hr tau hq hqBudget hδ hδOne houterBudget
  dsimp only [B, Wfull, Wdisk, highRadius, rowRadius] at hraw hgauss ⊢
  linarith

#print axioms measureReal_map_initializationAdaptiveCutoffBandInitialBoundsRowEvent_compl_le_finiteRank
#print axioms measureReal_initializationPostFirstKickHighSmallSmallErrorField_le_rawTails
#print axioms measureReal_initializationPostFirstKickHighSmallSmallErrorField_le_gaussianCalibrated

end

end MMNNTrain
