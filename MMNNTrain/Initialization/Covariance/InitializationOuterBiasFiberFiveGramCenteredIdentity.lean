import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveCenteredMeasurability
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveGramDecomposition

/-!
The centered fixed-fiber statistic written as a literal five-mode Gram entry.

This is only an exact normalization identity.  The product-phase means remain
explicit, so it supplies neither a uniform population margin nor an
unconditional initialization tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The centered normalized row statistic is width times the literal
five-mode Gram entry, less its coordinatewise product-phase means. -/
theorem sourceTrigonometricFiveNormalizedRowCenteredDeviation_eq_width_mul_rowGram_sub
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) :
    sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j =
      (n : ℝ) * RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) i j -
      ∑ k, (outerBiasFiberPhaseMeasure n)[fun b ↦
        sourceTrigonometricFiveNormalizedRowProduct e b i j k] := by
  rw [sourceTrigonometricFiveNormalizedRowCenteredDeviation_eq_sum_centered hn e,
    Finset.sum_sub_distrib,
    sum_sourceTrigonometricFiveNormalizedRowProduct_eq_width_mul_rowGram]

end

end MMNNTrain
