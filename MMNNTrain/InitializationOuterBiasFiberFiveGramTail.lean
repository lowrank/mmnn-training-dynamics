import MMNNTrain.InitializationOuterBiasFiberFiveGramDecomposition
import MMNNTrain.InitializationOuterBiasFiberFiveHoeffding

/-!
Fixed-fiber Hoeffding tails written for the literal five-mode Gram entries.

The population center is still an unevaluated product-fiber integral.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The fixed-bias-fiber upper Hoeffding tail, expressed for width times an
actual five-mode Gram entry. -/
theorem measureReal_width_mul_sourceTrigonometricFiveRowGram_ge_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => fullPeriodUniformMeasure
    μ.real {b | ε ≤ (n : ℝ) *
      RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) i j -
      ∑ k, μ[fun b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k]} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  dsimp only
  have hsum := measureReal_sum_sourceTrigonometricFiveNormalizedRowProduct_ge_le
    hn e i j hε
  convert hsum using 1
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_sub_distrib,
    sum_sourceTrigonometricFiveNormalizedRowProduct_eq_width_mul_rowGram]

/-- The fixed-bias-fiber lower Hoeffding tail, expressed for width times an
actual five-mode Gram entry. -/
theorem measureReal_width_mul_sourceTrigonometricFiveRowGram_le_neg_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => fullPeriodUniformMeasure
    μ.real {b | (n : ℝ) *
      RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) i j -
      ∑ k, μ[fun b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k] ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  dsimp only
  have hsum := measureReal_sum_sourceTrigonometricFiveNormalizedRowProduct_le_neg_le
    hn e i j hε
  convert hsum using 1
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_sub_distrib,
    sum_sourceTrigonometricFiveNormalizedRowProduct_eq_width_mul_rowGram]

end

end MMNNTrain
