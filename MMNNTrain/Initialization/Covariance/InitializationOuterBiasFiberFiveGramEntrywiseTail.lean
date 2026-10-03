import MMNNTrain.Scaffold.Probability.Concentration.FiniteFiveGramTwoSidedUnion
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveGramCenteredIdentity

/-!
Fixed-fiber simultaneous entrywise tails for the centered five-mode Gram statistic.

The center is the exact product-phase fiber mean.  This is a `25`-entry union
bound on one fixed non-bias environment; it neither integrates the fiber kernel
nor supplies a population spectral margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The matrix of width-rescaled five-mode Gram deviations from their exact
product-phase fiber means. -/
def sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j

/-- On a fixed non-bias environment fiber, the simultaneous entrywise deviation
of the width-rescaled five-mode Gram matrix has the `50`-fold Hoeffding charge. -/
theorem measureReal_finiteFiveCenteredRowGramDeviationBadEvent_le_fifty_mul_exp
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (outerBiasFiberPhaseMeasure n).real
      (finiteFiveGramEntryDeviationBadEvent
        (sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix e) 0 ε) ≤
      50 * Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  apply measureReal_finiteFiveGramEntryDeviationBadEvent_le_fifty_mul
  · intro i j
    simp only [sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix, Matrix.zero_apply,
      sub_zero]
    change (outerBiasFiberPhaseMeasure n).real
        {b | ε < sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j} ≤ _
    refine (measureReal_mono ?_).trans
      (measureReal_sourceTrigonometricFiveNormalizedRowCenteredDeviation_ge_le hn e i j hε)
    intro b hb
    simpa only [Set.mem_ofPred_eq] using
      le_of_lt (show ε < sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j by
        simpa only [Set.mem_ofPred_eq] using hb)
  · intro i j
    simp only [sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix, Matrix.zero_apply,
      sub_zero]
    change (outerBiasFiberPhaseMeasure n).real
        {b | sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j < -ε} ≤ _
    refine (measureReal_mono ?_).trans
      (measureReal_sourceTrigonometricFiveNormalizedRowCenteredDeviation_le_neg_le hn e i j hε)
    intro b hb
    simpa only [Set.mem_ofPred_eq] using
      le_of_lt (show sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j < -ε by
        simpa only [Set.mem_ofPred_eq] using hb)

end

end MMNNTrain
