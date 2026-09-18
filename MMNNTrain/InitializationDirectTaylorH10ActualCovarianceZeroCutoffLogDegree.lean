import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceGoodEventRate
import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellProbability
import MMNNTrain.InitializationDirectTaylorH10CauchyZeroCutoffMeshResolvedLogDegree
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellFiveTailProbability

/-!
The canonical zero-cutoff Cauchy degree in the literal direct-Taylor
first-kick covariance ledger.

The preceding Cauchy module supplies the strict-complement tail at its
canonical mesh-resolved degree.  This file feeds that result into the actual
four-charge covariance event, so callers no longer have to provide a separate
Cauchy-scale inequality or five raw Cauchy budget inequalities.  It does not
make the remaining covariance margin positive or supply a residual shell.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The canonical mesh-resolved degree converts the zero-cutoff
strict-complement ENNReal tail into the real-valued ledger charge used by the
first-kick event. -/
theorem
    measureReal_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_zeroCutoff
    {n r : ℕ} {delta meshD tolerance scaleA tailD : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta) (hdeltaone : delta ≤ 1)
    (hmeshD : 0 < meshD) (htolerance : 0 < tolerance) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (htoleranceScale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
      (initializationDirectTaylorH10StrictComplementSourceTailEvent n r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
          n r delta meshD tolerance)
        0 (strictComplementMarkovRadius n scaleA tailD)) ≤
      2 * delta + logarithmicTailTolerance n tailD := by
  let mu : Measure (InitializationCoordinate n r) := initializationProbabilitySpace n r
  let M := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
    n r delta meshD tolerance
  let complementRadius := strictComplementMarkovRadius n scaleA tailD
  let complementTail := initializationDirectTaylorH10StrictComplementSourceTailEvent n r M 0
    complementRadius
  have htailENN :=
    measure_directTaylorH10StrictComplementTail_logarithmic_zeroCutoff_generalDeltaLogDegree
      hn hr hdelta hdeltaone hmeshD htolerance htailD hlog htoleranceScale
  have hdelta_nonneg : 0 ≤ 2 * delta := mul_nonneg (by norm_num) hdelta.le
  have htail_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ (-tailD) :=
    Real.rpow_nonneg (le_trans (by norm_num) hlog.le) _
  change (mu complementTail).toReal ≤ _
  calc
    (mu complementTail).toReal ≤
        (ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal (logarithmicTailTolerance n tailD)).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.add_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mpr
        (by simpa only [mu, M, complementTail, complementRadius] using htailENN)
    _ = 2 * delta + logarithmicTailTolerance n tailD := by
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hdelta_nonneg, ENNReal.toReal_ofReal htail_nonneg]
      rfl

/-- Combining the ordinary source tail with the preceding zero-cutoff
strict-complement tail gives the actual strict-high source-radius charge. -/
theorem measureReal_initializationDirectTaylorH10StrictHighSourceTailEvent_le_zeroCutoff
    {n r : ℕ} {delta meshD tolerance scaleA sourceD tailD : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta) (hdeltaone : delta ≤ 1)
    (hmeshD : 0 < meshD) (htolerance : 0 < tolerance) (hsourceD : 0 ≤ sourceD)
    (htailD : 0 ≤ tailD) (hlog : 1 < Real.log (n : ℝ))
    (htoleranceScale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
      (initializationDirectTaylorH10StrictHighSourceTailEvent n r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
          n r delta meshD tolerance)
        0 (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)) ≤
      logarithmicTailTolerance n sourceD + 2 * delta + logarithmicTailTolerance n tailD := by
  let mu : Measure (InitializationCoordinate n r) := initializationProbabilitySpace n r
  let M := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
    n r delta meshD tolerance
  let sourceRadius := sourceOutputMarkovRadius n sourceD
  let complementRadius := strictComplementMarkovRadius n scaleA tailD
  let highRadius := sourceRadius + complementRadius
  let sourceTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceRadius
  let complementTail := initializationDirectTaylorH10StrictComplementSourceTailEvent n r M 0
    complementRadius
  let highTail := initializationDirectTaylorH10StrictHighSourceTailEvent n r M 0 highRadius
  have hsource : mu.real sourceTail ≤ logarithmicTailTolerance n sourceD := by
    simpa only [mu, sourceTail, sourceRadius] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le_logarithmic
        n r sourceD hsourceD hn hlog measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
  have hcomplement : mu.real complementTail ≤
      2 * delta + logarithmicTailTolerance n tailD := by
    simpa only [mu, M, complementTail, complementRadius] using
      measureReal_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_zeroCutoff
        hn hr hdelta hdeltaone hmeshD htolerance htailD hlog htoleranceScale
  have hhighENN :=
    measure_initializationDirectTaylorH10StrictHighSourceTailEvent_le 0 sourceRadius
      complementRadius
  change (mu highTail).toReal ≤ _
  calc
    (mu highTail).toReal ≤ (mu sourceTail + mu complementTail).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.add_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mpr
        (by simpa only [mu, highTail, sourceTail, complementTail, highRadius] using hhighENN)
    _ = mu.real sourceTail + mu.real complementTail := by
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    _ ≤ logarithmicTailTolerance n sourceD +
        (2 * delta + logarithmicTailTolerance n tailD) := add_le_add hsource hcomplement
    _ = logarithmicTailTolerance n sourceD + 2 * delta +
        logarithmicTailTolerance n tailD := by ring

/-- At strict cutoff zero, the canonical general-failure Cauchy mesh supplies
the entire direct-Taylor first-kick covariance ledger.  The source tail,
strict-complement tail, full-entry charge, and target-determinant charge all
remain displayed. -/
theorem
    measureReal_initializationDirectTaylorH10ActualCovarianceGoodEvent_lower_zeroCutoff
    {n r : ℕ} (target : RealTrigPolynomial)
    {delta meshD tolerance scaleA sourceD tailD : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta) (hdeltaone : delta ≤ 1)
    (hmeshD : 0 < meshD) (htolerance : 0 < tolerance) (hsourceD : 0 ≤ sourceD)
    (htailD : 0 ≤ tailD) (hlog : 1 < Real.log (n : ℝ))
    (htoleranceScale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA)
    (B A W H d : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {determinantFailure : ℝ}
    (hdet :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
          target n r d)ᶜ ≤ determinantFailure) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      (logarithmicTailTolerance n sourceD + 2 * delta + logarithmicTailTolerance n tailD) +
        (2 * delta + logarithmicTailTolerance n tailD) + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
        (initializationDirectTaylorH10ActualCovarianceGoodEvent target n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
            n r delta meshD tolerance)
          B A W H 0
          (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
          (strictComplementMarkovRadius n scaleA tailD) d) := by
  let mu : Measure (InitializationCoordinate n r) := initializationProbabilitySpace n r
  let M := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
    n r delta meshD tolerance
  let sourceRadius := sourceOutputMarkovRadius n sourceD
  let complementRadius := strictComplementMarkovRadius n scaleA tailD
  let highRadius := sourceRadius + complementRadius
  let complementTail := initializationDirectTaylorH10StrictComplementSourceTailEvent n r M 0
    complementRadius
  let highTail := initializationDirectTaylorH10StrictHighSourceTailEvent n r M 0 highRadius
  have hentry := initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH
  have hcomplement : mu.real complementTail ≤
      2 * delta + logarithmicTailTolerance n tailD := by
    simpa only [mu, M, complementTail, complementRadius] using
      measureReal_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_zeroCutoff
        hn hr hdelta hdeltaone hmeshD htolerance htailD hlog htoleranceScale
  have hhigh : mu.real highTail ≤
      logarithmicTailTolerance n sourceD + 2 * delta + logarithmicTailTolerance n tailD := by
    simpa only [mu, M, highTail, highRadius] using
      measureReal_initializationDirectTaylorH10StrictHighSourceTailEvent_le_zeroCutoff
        hn hr hdelta hdeltaone hmeshD htolerance hsourceD htailD hlog htoleranceScale
  simpa only [mu, M, sourceRadius, complementRadius, highRadius] using
    (measureReal_initializationDirectTaylorH10ActualCovarianceGoodEvent_lower
      target B A W H 0 highRadius complementRadius d
      (by simpa only [mu] using hentry) hhigh hcomplement hdet)

/-- The zero-cutoff covariance charges can start from the existing
trigonometric-five projected-high shell.  This leaves its literal lower
residual small-ball and row-determinant inputs visible, while removing the
separate Cauchy-scale and elementary Cauchy-budget premises. -/
theorem
    measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_zeroCutoff
    {n r : ℕ} (target : RealTrigPolynomial)
    {cauchyDelta meshD tolerance scaleA sourceD tailD : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hcauchyDelta : 0 < cauchyDelta)
    (hcauchyDeltaone : cauchyDelta ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (htoleranceScale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA)
    (B A W H d : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {determinantFailure : ℝ}
    (hdet :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
          target n r d)ᶜ ≤ determinantFailure)
    (rowDetThreshold sourceDelta sourceTau amplitudeCap residualFloor sigma rowTail : ℝ)
    (hsourceDelta : 0 < sourceDelta) (hsourceTau : 0 < sourceTau)
    (hsigma : 0 < sigma) (hsigmaLower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hrowTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).map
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
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
            n r cauchyDelta meshD tolerance)
          B A W H 0
          (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
          (strictComplementMarkovRadius n scaleA tailD) d sourceDelta sourceTau
          ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  let M := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
    n r cauchyDelta meshD tolerance
  let sourceRadius := sourceOutputMarkovRadius n sourceD
  let complementRadius := strictComplementMarkovRadius n scaleA tailD
  let highRadius := sourceRadius + complementRadius
  let amplitudeRadius := Real.sqrt (n : ℝ) * amplitudeCap
  let projectionHighRadius := (1 + sourceDelta + sourceTau) * amplitudeRadius
  let residualFailure : ℝ :=
    fullEntryGaussianFailureBudget n r B A W H + rowTail +
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))
  have hresidual : 1 - residualFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta sourceTau
          projectionHighRadius amplitudeRadius residualFloor) := by
    simpa only [residualFailure, projectionHighRadius, amplitudeRadius] using
      fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveTail
        target B A W H rowDetThreshold sourceDelta sourceTau amplitudeCap residualFloor sigma
          rowTail hB hA hW hH hn hsourceDelta hsourceTau hsigma hsigmaLower hamplitudeCap
          hrowTail
  have hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M 0
          complementRadius) ≤ 2 * cauchyDelta + logarithmicTailTolerance n tailD := by
    simpa only [M, complementRadius] using
      measureReal_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_zeroCutoff
        hn hr hcauchyDelta hcauchyDeltaone hmeshD htolerance htailD hlog htoleranceScale
  have hhigh :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M 0 highRadius) ≤
        logarithmicTailTolerance n sourceD + 2 * cauchyDelta +
          logarithmicTailTolerance n tailD := by
    simpa only [M, highRadius] using
      measureReal_initializationDirectTaylorH10StrictHighSourceTailEvent_le_zeroCutoff
        hn hr hcauchyDelta hcauchyDeltaone hmeshD htolerance hsourceD htailD hlog
          htoleranceScale
  simpa only [M, sourceRadius, complementRadius, highRadius, amplitudeRadius,
    projectionHighRadius, residualFailure] using
    (measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_of_shell
      target B A W H 0 highRadius complementRadius d sourceDelta sourceTau projectionHighRadius
        amplitudeRadius residualFloor hresidual hhigh hcomplement hdet)

end RealTrigPolynomial

end

end MMNNTrain
