import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10CauchyEnvironmentTailCalibration
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Initialization.Reference.InitializationStrictComplementMarkovTailRate

/-!
Inverse-logarithmic post-processing for the direct-Taylor strict-complement
source tail.  It reuses the general Markov-radius calculation after a caller
supplies the one explicit logarithmic bound for the Cauchy remainder scale.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The calibrated Cauchy strict-complement source tail has its Markov charge
at inverse-logarithmic scale once the displayed remainder scale is logarithmic.
The separate raw Cauchy failure charge `2 * delta` remains visible. -/
theorem
    measure_directTaylorH10StrictComplementTail_logarithmic
    {n r M : ℕ} (N : ℕ) (tau : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hM : 10 ≤ M) (htau : 0 ≤ tau) {delta : ℝ} (hdelta : 0 < delta)
    (hnodeBudget : delta / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : delta / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : delta ≤ 4 * (r : ℝ))
    (houtputBudget : delta ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : delta ≤ 4 * (n : ℝ) * (r : ℝ))
    (A D : ℝ) (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hscale : tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        initializationDirectTaylorH10CauchyRemainderEnvelope n r N
          (complexDiskLatticeEnergyThreshold n r (delta / 2))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
              (complexDiskLatticeEnergyThreshold n r (delta / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)) delta)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta)
          M ≤ (Real.log (n : ℝ)) ^ A) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
        (strictComplementMarkovRadius n A D)) ≤
      ENNReal.ofReal (2 * delta) + ENNReal.ofReal (logarithmicTailTolerance n D) := by
  let rho : ℝ :=
    tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
      initializationDirectTaylorH10CauchyRemainderEnvelope n r N
        (complexDiskLatticeEnergyThreshold n r (delta / 2))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
          (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
            (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
            (complexDiskLatticeEnergyThreshold n r (delta / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)) delta)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta)
        M
  have hrho : 0 ≤ rho := by
    dsimp only [rho]
    apply add_nonneg
    · exact mul_nonneg htau (Real.sqrt_nonneg _)
    · unfold initializationDirectTaylorH10CauchyRemainderEnvelope
      exact Real.sqrt_nonneg _
  have htail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
          (strictComplementMarkovRadius n A D)) ≤
        ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 /
            strictComplementMarkovRadius n A D ^ 2) := by
    simpa only [rho] using
      measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_tailCalibrated
        N tau hn hr hN hM htau hdelta hnodeBudget henergyBudget hbiasBudget
        houtputBudget houterBudget
        (radius := strictComplementMarkovRadius n A D)
        (strictComplementMarkovRadius_pos hlog)
  have hmarkov : (1 / 3 : ℝ) * rho ^ 2 /
      strictComplementMarkovRadius n A D ^ 2 ≤ (Real.log (n : ℝ)) ^ (-D) := by
    apply strictComplementMarkov_charge_le_logarithmicTail A D rho hD hlog hrho
    simpa only [rho] using hscale
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
          (strictComplementMarkovRadius n A D)) ≤
        ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 /
            strictComplementMarkovRadius n A D ^ 2) := htail
    _ ≤ ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-D)) :=
      add_le_add_right (ENNReal.ofReal_le_ofReal hmarkov)
        (ENNReal.ofReal (2 * delta))
    _ = ENNReal.ofReal (2 * delta) + ENNReal.ofReal (logarithmicTailTolerance n D) := by
      rfl

/-- The two occurrences of the direct-Taylor complement charge can be folded into
one inverse-logarithmic budget.  This is the scalar ledger step used after the
common-event estimate; the analytic tail and determinant charges remain separate.
-/
theorem directTaylor_twoComplementCharges_le_logarithmic
    {n : ℕ} (delta tailD targetD cDelta cTail : ℝ)
    (hdelta : 4 * delta ≤ cDelta * logarithmicTailTolerance n targetD)
    (htail : 2 * logarithmicTailTolerance n tailD ≤
      cTail * logarithmicTailTolerance n targetD) :
    (2 * delta + logarithmicTailTolerance n tailD) +
        (2 * delta + logarithmicTailTolerance n tailD) ≤
      (cDelta + cTail) * logarithmicTailTolerance n targetD := by
  calc
    (2 * delta + logarithmicTailTolerance n tailD) +
        (2 * delta + logarithmicTailTolerance n tailD) =
      4 * delta + 2 * logarithmicTailTolerance n tailD := by ring
    _ ≤ cDelta * logarithmicTailTolerance n targetD +
        cTail * logarithmicTailTolerance n targetD := add_le_add hdelta htail
    _ = (cDelta + cTail) * logarithmicTailTolerance n targetD := by ring

end

end MMNNTrain
