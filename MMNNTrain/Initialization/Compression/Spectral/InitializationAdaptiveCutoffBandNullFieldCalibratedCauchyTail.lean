import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCalibratedHSEventTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandNullFieldHSEventTail

/-!
# Radius-seven Cauchy calibration for the literal cutoff-band null field

This combines the calibrated Hilbert--Schmidt event ledger with the
conditional Gaussian null-field tail. The strict-high source, output-bias,
and outer-row charges remain visible until their own calibrations are chosen.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal null summand is controlled by the calibrated radius-seven
Cauchy event, the rank-sized lower exposure, three raw Gaussian tails, and
its conditional second-moment charge. -/
theorem measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_calibrated
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M) (hn : n ≠ 0) (hr : r ≠ 0)
    (sigma B highRadius rowRadius entryRadius : ℝ)
    (hsigma : 0 ≤ sigma) (hsigma_tau : sigma ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (htau : 0 ≤ tau) (hB : 0 ≤ B) (hhigh : 0 ≤ highRadius) (hrow : 0 ≤ rowRadius)
    (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius)
    {δ delta : ℝ} (hδ : 0 < δ) (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ))
    {radius : ℝ} (hradius : 0 < radius) :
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
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖initializationPostFirstKickHighSmallNullErrorField target
        (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      2 * δ + delta +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outerWeightMatrixAbsTailEvent n r entryRadius) +
        (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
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
  have hlower : 0 ≤ lowerRadius := by
    dsimp only [lowerRadius, initializationLowerCutoffFiniteRankGaussianRadius]
    positivity
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hrem : 0 ≤ initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M := by
    unfold initializationDirectTaylorH10CauchyRemainderEnvelope
    exact Real.sqrt_nonneg _
  have hrho : 0 ≤ rho := by
    dsimp only [rho]
    positivity
  have hhs :=
    measureReal_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_calibratedCauchy
      expansion condition hreference N hN hM hn hr sigma B highRadius rowRadius entryRadius
      hcutoff htau hB hhigh hrow hrowRadius hδ hdelta hdeltaOne
      hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
  have hnull :=
    measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_norm_ge_le_hs
      condition hreference hn sigma rho hsigma hsigma_tau hrho hradius
  dsimp only at hhs
  linarith

#print axioms
  measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_calibrated

end

end MMNNTrain
