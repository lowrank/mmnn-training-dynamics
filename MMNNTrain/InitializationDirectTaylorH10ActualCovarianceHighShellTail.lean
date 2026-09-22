import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellProbability
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellFiveTailProbability
import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceGoodEventRate
import MMNNTrain.InitializationDirectTaylorH10CauchyEnvelope
import MMNNTrain.InitializationComplexDiskLatticeEnergyMeshCalibration
import MMNNTrain.InitializationSourceOutputMarkovTailRate
import MMNNTrain.InitializationStrictComplementMarkovTailRate

/-!
The direct-Taylor actual-covariance event joined to the available
trigonometric-five projected-high residual-shell ledger.  The only technical
interface retained here is Borel measurability of that literal residual shell.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The logarithmically calibrated direct-Taylor covariance ledger and an
explicit trigonometric-five residual shell give one common stopped-ball event. -/
theorem measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_of_trigFiveTail
    {n r M : ℕ} (target : RealTrigPolynomial) (N : ℕ) (strictTau : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (hstrictTau : 0 ≤ strictTau)
    {cauchyDelta : ℝ} (hcauchyDelta : 0 < cauchyDelta)
    (hnodeBudget : cauchyDelta / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : cauchyDelta / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : cauchyDelta ≤ 4 * (r : ℝ))
    (houtputBudget : cauchyDelta ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : cauchyDelta ≤ 4 * (n : ℝ) * (r : ℝ))
    (scaleA sourceD tailD : ℝ) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscale : strictTau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        initializationDirectTaylorH10CauchyRemainderEnvelope n r N
          (complexDiskLatticeEnergyThreshold n r (cauchyDelta / 2))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (cauchyDelta / 2))
              (complexDiskLatticeEnergyThreshold n r (cauchyDelta / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r cauchyDelta))
            cauchyDelta)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
            cauchyDelta)
          M ≤ (Real.log (n : ℝ)) ^ scaleA)
    (B A W H d : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {determinantFailure : ℝ}
    (hdet : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
        target n r d)ᶜ ≤ determinantFailure)
    (rowDetThreshold sourceDelta sourceTau amplitudeCap residualFloor sigma rowTail : ℝ)
    (hsourceDelta : 0 < sourceDelta) (hsourceTau : 0 < sourceTau)
    (hsigma : 0 < sigma) (hsigmaLower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hrowTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
        rowDetThreshold)ᶜ ≤ rowTail)
    (hresidualMeasurable : MeasurableSet
      (fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H sourceDelta sourceTau
        ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
        (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor)) :
    1 -
        (fullEntryGaussianFailureBudget n r B A W H +
          (logarithmicTailTolerance n sourceD + 2 * cauchyDelta +
            logarithmicTailTolerance n tailD) +
          (2 * cauchyDelta + logarithmicTailTolerance n tailD) + determinantFailure +
          (fullEntryGaussianFailureBudget n r B A W H + rowTail +
            ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
            ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau
          (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
          (strictComplementMarkovRadius n scaleA tailD) d sourceDelta sourceTau
          ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  have hcovariance :=
    measureReal_initializationDirectTaylorH10ActualCovarianceGoodEvent_lower_logarithmic
      target N strictTau hn hr hN hM hstrictTau hcauchyDelta
      hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget scaleA sourceD tailD
      hsourceD htailD hlog hscale B A W H d hB hA hW hH hdet
  have hresidual := fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveTail
    target B A W H rowDetThreshold sourceDelta sourceTau amplitudeCap residualFloor sigma rowTail
    hB hA hW hH hn hsourceDelta hsourceTau hsigma hsigmaLower hamplitudeCap hrowTail
  exact
    measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_of_lower
      target B A W H strictTau
      (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
      (strictComplementMarkovRadius n scaleA tailD) d sourceDelta sourceTau
      ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
      (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor hresidualMeasurable hcovariance hresidual

/-- The same trigonometric-five ledger can start from the projected-high
shell itself.  Since that shell already includes full entry, this removes the
otherwise unnecessary Borel premise for its old noncontinuous spectral
selector and charges full entry only once. -/
theorem
    measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_of_trigFiveTail_shellFirst
    {n r M : ℕ} (target : RealTrigPolynomial) (N : ℕ) (strictTau : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (hstrictTau : 0 ≤ strictTau)
    {cauchyDelta : ℝ} (hcauchyDelta : 0 < cauchyDelta)
    (hnodeBudget : cauchyDelta / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : cauchyDelta / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : cauchyDelta ≤ 4 * (r : ℝ))
    (houtputBudget : cauchyDelta ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : cauchyDelta ≤ 4 * (n : ℝ) * (r : ℝ))
    (scaleA sourceD tailD : ℝ) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscale : strictTau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        initializationDirectTaylorH10CauchyRemainderEnvelope n r N
          (complexDiskLatticeEnergyThreshold n r (cauchyDelta / 2))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (cauchyDelta / 2))
              (complexDiskLatticeEnergyThreshold n r (cauchyDelta / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r cauchyDelta))
            cauchyDelta)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
            cauchyDelta)
          M ≤ (Real.log (n : ℝ)) ^ scaleA)
    (B A W H d : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {determinantFailure : ℝ}
    (hdet : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
        target n r d)ᶜ ≤ determinantFailure)
    (rowDetThreshold sourceDelta sourceTau amplitudeCap residualFloor sigma rowTail : ℝ)
    (hsourceDelta : 0 < sourceDelta) (hsourceTau : 0 < sourceTau)
    (hsigma : 0 < sigma) (hsigmaLower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hrowTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
        rowDetThreshold)ᶜ ≤ rowTail) :
    1 -
        (fullEntryGaussianFailureBudget n r B A W H + rowTail +
          ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
          ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
          (logarithmicTailTolerance n sourceD + 2 * cauchyDelta +
            logarithmicTailTolerance n tailD) +
          (2 * cauchyDelta + logarithmicTailTolerance n tailD) + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau
          (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
          (strictComplementMarkovRadius n scaleA tailD) d sourceDelta sourceTau
          ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let sourceRadius := sourceOutputMarkovRadius n sourceD
  let complementRadius := strictComplementMarkovRadius n scaleA tailD
  let highRadius := sourceRadius + complementRadius
  let sourceTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceRadius
  let complementTail := initializationDirectTaylorH10StrictComplementSourceTailEvent
    n r M strictTau complementRadius
  let highTail := initializationDirectTaylorH10StrictHighSourceTailEvent
    n r M strictTau highRadius
  let residualFailure : ℝ :=
    fullEntryGaussianFailureBudget n r B A W H + rowTail +
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))
  let highFailure : ℝ := logarithmicTailTolerance n sourceD + 2 * cauchyDelta +
    logarithmicTailTolerance n tailD
  let complementFailure : ℝ := 2 * cauchyDelta + logarithmicTailTolerance n tailD
  have hsource : μ.real sourceTail ≤ logarithmicTailTolerance n sourceD := by
    simpa only [μ, sourceTail, sourceRadius] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le_logarithmic
        n r sourceD hsourceD hn hlog measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
  have hcomplementENN :=
    measure_directTaylorH10StrictComplementTail_logarithmic N strictTau hn hr hN hM hstrictTau
      hcauchyDelta hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget scaleA tailD
      htailD hlog hscale
  have hcauchyDelta_nonneg : 0 ≤ 2 * cauchyDelta :=
    mul_nonneg (by norm_num) hcauchyDelta.le
  have htail_nonneg : 0 ≤ logarithmicTailTolerance n tailD := by
    unfold logarithmicTailTolerance
    exact Real.rpow_nonneg (le_trans (by norm_num) hlog.le) _
  have hcomplement : μ.real complementTail ≤ complementFailure := by
    change (μ complementTail).toReal ≤ _
    calc
      (μ complementTail).toReal ≤
          (ENNReal.ofReal (2 * cauchyDelta) +
            ENNReal.ofReal (logarithmicTailTolerance n tailD)).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mpr
          (by simpa only [μ, complementTail, complementRadius] using hcomplementENN)
      _ = complementFailure := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hcauchyDelta_nonneg, ENNReal.toReal_ofReal htail_nonneg]
  have hhighENN :=
    measure_initializationDirectTaylorH10StrictHighSourceTailEvent_le
      (n := n) (r := r) (M := M) strictTau sourceRadius complementRadius
  have hhigh : μ.real highTail ≤ highFailure := by
    change (μ highTail).toReal ≤ _
    calc
      (μ highTail).toReal ≤ (μ sourceTail + μ complementTail).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mpr
          (by simpa only [μ, highTail, sourceTail, complementTail, highRadius] using hhighENN)
      _ = μ.real sourceTail + μ.real complementTail := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        rfl
      _ ≤ logarithmicTailTolerance n sourceD +
          (2 * cauchyDelta + logarithmicTailTolerance n tailD) :=
        add_le_add hsource hcomplement
      _ = highFailure := by ring
  have hresidual := fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveTail
    target B A W H rowDetThreshold sourceDelta sourceTau amplitudeCap residualFloor sigma rowTail
    hB hA hW hH hn hsourceDelta hsourceTau hsigma hsigmaLower hamplitudeCap hrowTail
  have hledger :=
    measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_of_shell
    target B A W H strictTau highRadius complementRadius d sourceDelta sourceTau
      ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
      (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor
      (by simpa only [μ, residualFailure] using hresidual)
      (by simpa only [μ, highTail] using hhigh)
      (by simpa only [μ, complementTail] using hcomplement)
      (by simpa only [μ] using hdet)
  calc
    1 -
        (fullEntryGaussianFailureBudget n r B A W H + rowTail +
          ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
          ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
          (logarithmicTailTolerance n sourceD + 2 * cauchyDelta +
            logarithmicTailTolerance n tailD) +
          (2 * cauchyDelta + logarithmicTailTolerance n tailD) + determinantFailure) =
        1 - (residualFailure + highFailure + complementFailure + determinantFailure) := by
      dsimp only [residualFailure, highFailure, complementFailure]
    _ ≤ μ.real (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
        B A W H strictTau highRadius complementRadius d sourceDelta sourceTau
          ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := hledger
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau
          (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
          (strictComplementMarkovRadius n scaleA tailD) d sourceDelta sourceTau
          ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
      rfl

end RealTrigPolynomial

end

end MMNNTrain
