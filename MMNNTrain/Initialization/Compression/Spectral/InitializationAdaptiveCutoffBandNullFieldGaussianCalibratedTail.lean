import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandNullFieldCalibratedCauchyTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandGaussianTailLedger
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate

/-!
# Literal cutoff-band null tail with all Gaussian charges calibrated

This combines the radius-seven Cauchy and lower-cutoff charges with the
strict-high, bias, and outer-entry Gaussian ledger. The reference condition
and cutoff geometry are deliberately retained as explicit hypotheses.
-/

namespace MMNNTrain

open MeasureTheory Set
open Filter

noncomputable section

/-- At the shared finite Gaussian quantiles, the literal null-field tail
costs two full-entry budgets, nine half disk-budget shares, and its Markov
charge. No independent-tail assumption is used. -/
theorem measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_gaussianCalibrated
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M) (hn : n ≠ 0) (hr : r ≠ 0)
    (sigma : ℝ) (hsigma : 0 ≤ sigma) (hsigma_tau : sigma ≤ tau)
    (hcutoff : sigma ^ 2 ≤ tau ^ 2) (htau : 0 ≤ tau)
    {q δ : ℝ} (hq : 0 < q)
    (hqBudget : q ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ))
    (hδ : 0 < δ) (hδOne : δ ≤ 1)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ))
    {radius : ℝ} (hradius : 0 < radius) :
    let B := fullEntryGaussianTrainableThreshold n r q
    let Wfull := fullEntryGaussianOuterThreshold n r q
    let Wdisk :=
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
    let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M Wfull δ
    let rowRadius := (r : ℝ) * Wdisk
    let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
    let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
    let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      nodeBound energyBound biasBound
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N H δ
    let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M δ
    let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
    let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError Wdisk M + tau) * lowerRadius) *
        (D + 2 * highRadius +
          (initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound meshError Wdisk M + tau) * lowerRadius)))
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
      2 * q + (9 / 2 : ℝ) * δ + (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  dsimp only
  let B := fullEntryGaussianTrainableThreshold n r q
  let Wfull := fullEntryGaussianOuterThreshold n r q
  let Wdisk :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M Wfull δ
  let rowRadius := (r : ℝ) * Wdisk
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hhigh : 0 ≤ highRadius := by
    unfold highRadius initializationStrictHighFiniteRankGaussianSourceRadius
      initializationStrictHighFiniteRankGaussianAmplitudeRadius
    positivity
  have hrow : 0 ≤ rowRadius := by
    dsimp only [rowRadius]
    exact mul_nonneg (Nat.cast_nonneg r) (by
      dsimp only [Wdisk, initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold]
      exact Real.sqrt_nonneg _)
  have hraw :=
    measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_calibrated
      expansion condition hreference N hN hM hn hr sigma B highRadius rowRadius Wdisk
      hsigma hsigma_tau hcutoff htau hB hhigh hrow le_rfl hδ hδ hδOne
      hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget hradius
  have hgauss := measureReal_adaptiveCutoffBandGaussianTails_le
    n r M hn hr tau hq hqBudget hδ hδOne houterBudget
  dsimp only at hraw hgauss
  dsimp only [B, Wfull, Wdisk, highRadius, rowRadius] at hraw hgauss ⊢
  linarith

/-- When the disk allocation is at most one, all five finite mesh-budget
premises of the calibrated null-field estimate follow from positive widths
and a nonempty mesh. -/
theorem measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_smallBudget
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M) (hn : n ≠ 0) (hr : r ≠ 0)
    (sigma : ℝ) (hsigma : 0 ≤ sigma) (hsigma_tau : sigma ≤ tau)
    (hcutoff : sigma ^ 2 ≤ tau ^ 2) (htau : 0 ≤ tau)
    {q δ : ℝ} (hq : 0 < q)
    (hqBudget : q ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ))
    (hδ : 0 < δ) (hδOne : δ ≤ 1)
    {radius : ℝ} (hradius : 0 < radius) :
    let B := fullEntryGaussianTrainableThreshold n r q
    let Wfull := fullEntryGaussianOuterThreshold n r q
    let Wdisk :=
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ
    let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M Wfull δ
    let rowRadius := (r : ℝ) * Wdisk
    let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
    let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
    let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      nodeBound energyBound biasBound
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N H δ
    let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M δ
    let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
    let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError Wdisk M + tau) * lowerRadius) *
        (D + 2 * highRadius +
          (initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound meshError Wdisk M + tau) * lowerRadius)))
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
      2 * q + (9 / 2 : ℝ) * δ + (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  obtain ⟨hnode, henergy, hbias, houtput, houter⟩ :=
    complexDiskLattice_radiusSeven_unionBudgets_of_le_one n r N hn hr hN hδOne
  exact measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_gaussianCalibrated
    expansion condition hreference N hN hM hn hr sigma hsigma hsigma_tau hcutoff htau
    hq hqBudget hδ hδOne hnode henergy hbias houtput houter hradius

#print axioms
  measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_gaussianCalibrated
#print axioms
  measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_smallBudget

/-- A single logarithmic exponent shift absorbs the complete canonical
cutoff-band null-field charge, including its quarter-budget Markov term. -/
theorem eventually_adaptiveCutoffBandNullField_canonicalCharge_le_logTail (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (27 / 8 : ℝ) * logarithmicTailTolerance n (D + 5) ≤
        logarithmicTailTolerance n D := by
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (27 / 8 : ℝ) (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hscale, hlog] with n hscale hlog
  have hmiddle : logarithmicTailTolerance n (D + 4) ≤
      logarithmicTailTolerance n D :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hstep : (27 / 8 : ℝ) * logarithmicTailTolerance n (D + 5) ≤
      logarithmicTailTolerance n (D + 4) := by
    simpa only [show D + 4 + 1 = D + 5 by ring] using hscale.le
  exact hstep.trans hmiddle

#print axioms eventually_adaptiveCutoffBandNullField_canonicalCharge_le_logTail

end

end MMNNTrain
