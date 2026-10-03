import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramMarginEvent
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveGramEntrywiseTail

/-!
Fixed-fiber margin transfer for the width-rescaled five-mode row Gram matrix.

The empirical matrix, its exact product-phase mean, and their centered
deviation are identified entrywise.  Thus a supplied fiber-mean quadratic
margin transfers outside the existing `50`-charge bad event.  No uniform
population margin or integration over non-bias environments is asserted.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The actual width-rescaled five-mode row Gram matrix on one frozen
non-bias environment and outer-bias phase vector. -/
def sourceTrigonometricFiveWidthRescaledRowGramMatrix {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ (n : ℝ) * RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
    (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) i j

/-- The exact product-phase mean matrix of the width-rescaled five-mode row Gram matrix. -/
def sourceTrigonometricFiveNormalizedRowFiberMeanMatrix {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ sourceTrigonometricFiveNormalizedRowFiberMean e i j

/-- Entrywise, the centered matrix is the actual width-rescaled Gram matrix
minus its exact product-phase fiber mean. -/
theorem sourceTrigonometricFiveCenteredDeviationMatrix_eq_widthRescaledRowGram_sub_fiberMean
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) :
    sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix e b =
      sourceTrigonometricFiveWidthRescaledRowGramMatrix e b -
        sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e := by
  ext i j
  simpa only [sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix,
    sourceTrigonometricFiveWidthRescaledRowGramMatrix,
    sourceTrigonometricFiveNormalizedRowFiberMeanMatrix, Matrix.sub_apply,
    sourceTrigonometricFiveNormalizedRowCenteredDeviation,
    sourceTrigonometricFiveNormalizedRowSum] using
    congrArg (fun z ↦ z - sourceTrigonometricFiveNormalizedRowFiberMean e i j)
      (sum_sourceTrigonometricFiveNormalizedRowProduct_eq_width_mul_rowGram e b i j)

/-- The entrywise version of the centered-matrix identity. -/
theorem sourceTrigonometricFiveWidthRescaledRowGram_sub_fiberMean_eq_centeredDeviation
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) (i j : Fin 5) :
    sourceTrigonometricFiveWidthRescaledRowGramMatrix e b i j -
      sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e i j =
      sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix e b i j := by
  simpa only [Matrix.sub_apply] using
    congrFun (congrFun
      (sourceTrigonometricFiveCenteredDeviationMatrix_eq_widthRescaledRowGram_sub_fiberMean
        e b).symm i) j

/-- The actual Gram deviation event around its fiber mean is literally the
centered-deviation event around zero. -/
theorem finiteFiveWidthRescaledRowGramDeviationBadEvent_eq_centered
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (ε : ℝ) :
    finiteFiveGramEntryDeviationBadEvent
        (sourceTrigonometricFiveWidthRescaledRowGramMatrix e)
        (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) ε =
      finiteFiveGramEntryDeviationBadEvent
        (sourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix e) 0 ε := by
  ext b
  simp only [finiteFiveGramEntryDeviationBadEvent, finiteFiveEntryBadEvent, Set.mem_iUnion,
    Set.mem_ofPred_eq, Matrix.zero_apply, sub_zero]
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rwa [sourceTrigonometricFiveWidthRescaledRowGram_sub_fiberMean_eq_centeredDeviation
      e b i j] at hij
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rwa [sourceTrigonometricFiveWidthRescaledRowGram_sub_fiberMean_eq_centeredDeviation
      e b i j]

/-- On a fixed non-bias environment fiber, the actual width-rescaled Gram
matrix has the existing simultaneous `50`-charge entrywise tail around its
exact product-phase mean. -/
theorem measureReal_finiteFiveWidthRescaledRowGramDeviationBadEvent_le_fifty_mul_exp
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (outerBiasFiberPhaseMeasure n).real
      (finiteFiveGramEntryDeviationBadEvent
        (sourceTrigonometricFiveWidthRescaledRowGramMatrix e)
        (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) ε) ≤
      50 * Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  rw [finiteFiveWidthRescaledRowGramDeviationBadEvent_eq_centered e ε]
  exact measureReal_finiteFiveCenteredRowGramDeviationBadEvent_le_fifty_mul_exp hn e hε

/-- A supplied fiber-mean quadratic margin transfers to the actual
width-rescaled Gram matrix outside its simultaneous entrywise deviation event. -/
theorem quadratic_lower_sourceTrigonometricFiveWidthRescaledRowGram_of_not_mem_badEvent
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) {gamma epsilon : ℝ}
    (hlower : ∀ x, gamma * dotProduct x x ≤
      dotProduct x (Matrix.mulVec (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) x))
    (hepsilon : 0 ≤ epsilon) {b : Fin n → ℝ}
    (hb : b ∉ finiteFiveGramEntryDeviationBadEvent
      (sourceTrigonometricFiveWidthRescaledRowGramMatrix e)
      (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) epsilon) (x : Fin 5 → ℝ) :
    (gamma - 5 * epsilon) * dotProduct x x ≤
      dotProduct x (Matrix.mulVec (sourceTrigonometricFiveWidthRescaledRowGramMatrix e b) x) := by
  exact quadratic_lower_finFive_of_not_mem_finiteFiveGramEntryDeviationBadEvent
    (sourceTrigonometricFiveWidthRescaledRowGramMatrix e)
    (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) hlower hepsilon hb x

/-- The fixed-fiber probability of failure of a transferred supplied quadratic
margin is at most the existing `50`-charge Hoeffding bound. -/
theorem measureReal_finiteFiveWidthRescaledRowGramQuadraticMarginBadEvent_le_fifty_mul_exp
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) {gamma ε : ℝ}
    (hlower : ∀ x, gamma * dotProduct x x ≤
      dotProduct x (Matrix.mulVec (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) x))
    (hε : 0 ≤ ε) :
    (outerBiasFiberPhaseMeasure n).real
      (finiteFiveGramQuadraticMarginBadEvent
        (sourceTrigonometricFiveWidthRescaledRowGramMatrix e) gamma ε) ≤
      50 * Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  calc
    (outerBiasFiberPhaseMeasure n).real
        (finiteFiveGramQuadraticMarginBadEvent
          (sourceTrigonometricFiveWidthRescaledRowGramMatrix e) gamma ε) ≤
        (outerBiasFiberPhaseMeasure n).real
          (finiteFiveGramEntryDeviationBadEvent
            (sourceTrigonometricFiveWidthRescaledRowGramMatrix e)
            (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) ε) :=
      measureReal_mono (finiteFiveGramQuadraticMarginBadEvent_subset_entryDeviationBadEvent
        (sourceTrigonometricFiveWidthRescaledRowGramMatrix e)
        (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) hlower hε)
    _ ≤ 50 * Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) :=
      measureReal_finiteFiveWidthRescaledRowGramDeviationBadEvent_le_fifty_mul_exp hn e hε

end

end MMNNTrain
