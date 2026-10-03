import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCoefficient
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveFiniteMargin
import Mathlib.MeasureTheory.Integral.Prod

/-!
Centered five-mode complete-row statistics on the common-environment fiber.

The center is the exact product law of the complete outer rows.  It is not a
positive population-margin assertion, which remains a separate analytic task.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The exact product law of all complete initialized outer phase/weight
rows. -/
def outerFeatureMatrixFiberRowMeasure (n r : ℕ) : Measure (Fin n → ℝ × (Fin r → ℝ)) :=
  Measure.pi fun k ↦ (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)

/-- The width-rescaled five-mode Gram entry on a fixed common-environment
fiber. -/
def outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5) : ℝ :=
  ∑ k, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k)

/-- The exact complete-row product-fiber mean of one width-rescaled five-mode
Gram entry. -/
def outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) : ℝ :=
  ∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j
    ∂outerFeatureMatrixFiberRowMeasure n r

/-- The centered complete-row width-rescaled five-mode Gram entry. -/
def outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5) : ℝ :=
  outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j -
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j

/-- The complete-row normalized sum is exactly width times the literal
five-mode row-Gram entry on the reassembled sample. -/
theorem outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum_eq_width_mul_rowGram
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5) :
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j =
      (n : ℝ) * RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) i j := by
  rw [RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
  rw [← sourceTrigonometricFiveAnalysisCoefficient_outerFeatureMatrixReassembly_eq_rowCoefficient
    e rows i k,
    ← sourceTrigonometricFiveAnalysisCoefficient_outerFeatureMatrixReassembly_eq_rowCoefficient
      e rows j k]
  ring

/-- The complete-row normalized summand is measurable as a function of the
entire row array on a fixed common-environment fiber. -/
theorem measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) :
    Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k)) := by
  exact (measurable_const.mul
    ((measurable_outerFeatureMatrixFiberTrigonometricFiveCoefficient e i k).comp
      (measurable_pi_apply k))).mul
    ((measurable_outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k).comp
      (measurable_pi_apply k))

/-- The actual normalized five-mode row sum is jointly measurable in the
common environment and complete outer row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
    {n r : ℕ} (i j : Fin 5) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum p.1 p.2 i j) := by
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
  apply Finset.measurable_sum
  intro k _
  have hrow : Measurable (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
      (p.1, p.2 k)) :=
    measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
  have hleft :=
    (measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveCoefficient i k).comp hrow
  have hright :=
    (measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveCoefficient j k).comp hrow
  exact (measurable_const.mul hleft).mul hright

/-- The exact complete-row product-fiber mean is measurable in the common
environment. -/
theorem measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
    {n r : ℕ} (i j : Fin 5) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
  let hmeas := measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
    (n := n) (r := r) i j
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- The centered complete-row statistic is exactly the sum centered by the
individual complete-row product-law expectations. -/
theorem outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation_eq_sum_centered
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5) :
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation e rows i j =
      ∑ k, (outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k) -
        (outerFeatureMatrixFiberRowMeasure n r)[fun rows ↦
          outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k)]) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hintegrable (k : Fin n) :
      Integrable (fun rows ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k))
        (outerFeatureMatrixFiberRowMeasure n r) := by
    have hmeas :=
      measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
      hn e i j k (rows k)
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hintegrable k)]
  rw [← Finset.sum_sub_distrib]

/-- The centered complete-row row statistic is jointly measurable in the
common environment and complete outer-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
    {n r : ℕ} (i j : Fin 5) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j) := by
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
  exact (measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum i j).sub
    ((measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean i j).comp
      measurable_fst)

/-- The complete-row normalized summand is almost everywhere measurable under
the exact complete-row product measure. -/
theorem aemeasurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) :
    AEMeasurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k))
      (outerFeatureMatrixFiberRowMeasure n r) :=
  (measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k).aemeasurable

/-- On a fixed common environment fiber, the upper centered deviation of a
complete-row normalized five-mode Gram sum obeys Hoeffding's bound. -/
theorem measureReal_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation_ge_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε ≤ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
        e rows i j} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [outerFeatureMatrixFiberRowMeasure,
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation_eq_sum_centered hn e]
    using measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
        e i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j)
      (aemeasurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_mem_Icc_neg_one_one
          hn e i j k (rows k))
      hε

/-- On a fixed common environment fiber, the lower centered deviation of a
complete-row normalized five-mode Gram sum obeys the same Hoeffding bound. -/
theorem measureReal_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation_le_neg_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
        e rows i j ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [outerFeatureMatrixFiberRowMeasure,
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation_eq_sum_centered hn e]
    using measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
        e i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j)
      (aemeasurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_mem_Icc_neg_one_one
          hn e i j k (rows k))
      hε

end

end MMNNTrain
