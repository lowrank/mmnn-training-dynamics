import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceGoodEvent
import MMNNTrain.InitializationDirectTaylorH10CauchyEnvironmentTailRate
import MMNNTrain.InitializationFullEntryTailRate
import MMNNTrain.InitializationSourceOutputMarkovTailRate

/-!
An inverse-logarithmic probability ledger for the direct-Taylor first-kick
covariance event.  The strict high tail is split once into the ordinary source
tail and the direct-Taylor complement tail; both charges stay explicit.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

private theorem directTaylorH10StrictHighTailBound
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau
          (fullRadius + complementRadius)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) := by
  exact measure_initializationDirectTaylorH10StrictHighSourceTailEvent_le
    (n := n) (r := r) (M := M) tau fullRadius complementRadius

/-- The four-charge direct-Taylor covariance event has a concrete lower
probability once the Cauchy scale and determinant failure are supplied. -/
theorem measureReal_initializationDirectTaylorH10ActualCovarianceGoodEvent_lower_logarithmic
    {n r M : ℕ} (target : RealTrigPolynomial) (N : ℕ) (tau : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    {delta : ℝ} (hdelta : 0 < delta)
    (hnodeBudget : delta / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : delta / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : delta ≤ 4 * (r : ℝ))
    (houtputBudget : delta ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : delta ≤ 4 * (n : ℝ) * (r : ℝ))
    (scaleA sourceD tailD : ℝ) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscale : tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        initializationDirectTaylorH10CauchyRemainderEnvelope n r N
          (complexDiskLatticeEnergyThreshold n r (delta / 2))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
              (complexDiskLatticeEnergyThreshold n r (delta / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)) delta)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta)
          M ≤ (Real.log (n : ℝ)) ^ scaleA)
    (B A W H d : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {determinantFailure : ℝ}
    (hdet : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
        target n r d)ᶜ ≤ determinantFailure) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      (logarithmicTailTolerance n sourceD + 2 * delta + logarithmicTailTolerance n tailD) +
        (2 * delta + logarithmicTailTolerance n tailD) + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M B A W H tau
          (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
          (strictComplementMarkovRadius n scaleA tailD) d) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let sourceRadius := sourceOutputMarkovRadius n sourceD
  let complementRadius := strictComplementMarkovRadius n scaleA tailD
  let highRadius := sourceRadius + complementRadius
  let sourceTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceRadius
  let complementTail :=
    initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau complementRadius
  let highTail := initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius
  have hentry := initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH
  have hsource : μ.real sourceTail ≤ logarithmicTailTolerance n sourceD := by
    simpa only [μ, sourceTail, sourceRadius] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le_logarithmic
        n r sourceD hsourceD hn hlog measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
  have hcomplementENN :=
    measure_directTaylorH10StrictComplementTail_logarithmic N tau hn hr hN hM htau hdelta
      hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget scaleA tailD htailD hlog
      hscale
  have hdelta_nonneg : 0 ≤ 2 * delta := mul_nonneg (by norm_num) hdelta.le
  have htail_nonneg : 0 ≤ logarithmicTailTolerance n tailD := by
    unfold logarithmicTailTolerance
    exact Real.rpow_nonneg (le_trans (by norm_num) hlog.le) _
  have hcomplement : μ.real complementTail ≤ 2 * delta + logarithmicTailTolerance n tailD := by
    change (μ complementTail).toReal ≤ _
    calc
      (μ complementTail).toReal ≤
          (ENNReal.ofReal (2 * delta) + ENNReal.ofReal (logarithmicTailTolerance n tailD)).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mpr
          (by simpa only [μ, complementTail, complementRadius] using hcomplementENN)
      _ = 2 * delta + logarithmicTailTolerance n tailD := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hdelta_nonneg, ENNReal.toReal_ofReal htail_nonneg]
  have hhighENN :=
    directTaylorH10StrictHighTailBound (n := n) (r := r) (M := M)
      tau sourceRadius complementRadius
  have hhigh : μ.real highTail ≤
      logarithmicTailTolerance n sourceD + 2 * delta + logarithmicTailTolerance n tailD := by
    change (μ highTail).toReal ≤ _
    calc
      (μ highTail).toReal ≤
          (μ sourceTail + μ complementTail).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mpr
          (by simpa only [μ, highTail, sourceTail, complementTail, highRadius] using hhighENN)
      _ = μ.real sourceTail + μ.real complementTail := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        rfl
      _ ≤ logarithmicTailTolerance n sourceD +
          (2 * delta + logarithmicTailTolerance n tailD) := add_le_add hsource hcomplement
      _ = logarithmicTailTolerance n sourceD + 2 * delta + logarithmicTailTolerance n tailD := by
        ring
  simpa only [μ, sourceRadius, complementRadius, highRadius] using
    (measureReal_initializationDirectTaylorH10ActualCovarianceGoodEvent_lower
      target B A W H tau highRadius complementRadius d
      (by simpa only [μ] using hentry) hhigh hcomplement hdet)

end RealTrigPolynomial

end

end MMNNTrain
