import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveRowStatistic
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveFiniteMargin

/-!
Exact conversion between normalized row statistics and the five-mode Gram.

This is deterministic normalization bookkeeping: any future tail for the row
sum transfers to the actual Gram entry without a further approximation.
-/

namespace MMNNTrain

noncomputable section

/-- The sum of normalized row products is exactly width times the actual
five-mode Gram entry on the reassembled outer-bias fiber. -/
theorem sum_sourceTrigonometricFiveNormalizedRowProduct_eq_width_mul_rowGram
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) :
    ∑ k, sourceTrigonometricFiveNormalizedRowProduct e b i j k =
      (n : ℝ) * RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) i j := by
  rw [RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold sourceTrigonometricFiveNormalizedRowProduct
  ring

end

end MMNNTrain
