import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Scaffold.Probability.Concentration.FiniteTwoGramEntrywiseUnion
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestTruncation

/-!
Fixed-fiber Hoeffding concentration for the bounded actual target-basis test
Gram.  Unlike direct Taylor correlations, these summands are uniformly bounded
without a row truncation or a common-environment event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- A deterministic absolute envelope for one normalized bounded target-test
Gram summand. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope
    (n : ℕ) (target : RealTrigPolynomial) : ℝ :=
  (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) ^ 2

/-- The bounded summands lie in the symmetric interval given by their
deterministic envelope. -/
theorem outerFeatureMatrixFiberTargetBasisTestGramEntrySummand_mem_Icc_neg_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k p ∈
      Set.Icc (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n) := by
  simpa only [Set.mem_Icc, outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope, pow_two]
    using abs_le.mp
      (target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand_le_envelope e i j k p)

/-- The complete-row bounded target-test summands are jointly independent
under the literal product-row law. -/
theorem iIndepFun_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) :
    iIndepFun
      (fun k rows ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
        e i j k (rows k))
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  have hmeas (k : Fin n) :
      Measurable (target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k) :=
    measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e target i j k
  exact iIndepFun_pi
    (X := fun k p ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k p)
    (fun k ↦ (hmeas k).aemeasurable)

/-- The centered bounded target-test entry is the sum centered by the
individual complete-row expectations. -/
theorem outerFeatureMatrixFiberTargetBasisTestGramEntryCenteredDeviation_eq_sum_centered
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j =
      ∑ k, (target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k) -
        (outerFeatureMatrixFiberRowMeasure n r)[fun rows ↦
          target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)]) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hintegrable (k : Fin n) :
      Integrable (fun rows ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k))
        (outerFeatureMatrixFiberRowMeasure n r) := by
    refine Integrable.of_bound
      ((measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
        e target i j k).comp (measurable_pi_apply k)).aestronglyMeasurable
      (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n) ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    simpa only [outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope, pow_two] using
      target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand_le_envelope
        e i j k (rows k)
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryMean
    outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hintegrable k)]
  rw [← Finset.sum_sub_distrib]

/-- The upper fixed-fiber Hoeffding tail for one bounded target-test Gram
entry. -/
theorem measureReal_outerFeatureMatrixFiberTargetBasisTestGramEntryCenteredDeviation_ge_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | epsilon ≤ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j} ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [outerFeatureMatrixFiberRowMeasure,
    outerFeatureMatrixFiberTargetBasisTestGramEntryCenteredDeviation_eq_sum_centered e target i j]
    using measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
        e i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e target i j)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
          e target i j k).comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand_mem_Icc_neg_envelope
          e i j k (rows k)) hepsilon

/-- The lower fixed-fiber Hoeffding tail for one bounded target-test Gram
entry. -/
theorem measureReal_outerFeatureMatrixFiberTargetBasisTestGramEntryCenteredDeviation_le_neg_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j ≤ -epsilon} ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [outerFeatureMatrixFiberRowMeasure,
    outerFeatureMatrixFiberTargetBasisTestGramEntryCenteredDeviation_eq_sum_centered e target i j]
    using measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
        e i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e target i j)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
          e target i j k).comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand_mem_Icc_neg_envelope
          e i j k (rows k)) hepsilon

/-- The two-sided bounded target-test entry deviation has twice the
one-sided Hoeffding charge. -/
theorem measureReal_outerFeatureMatrixFiberTargetBasisTestGramEntry_absTail_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | epsilon < |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j|} ≤
      2 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
  let upper : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows | epsilon ≤
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j}
  let lower : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows |
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j ≤ -epsilon}
  have hsubset :
      {rows | epsilon < |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j|} ⊆ upper ∪ lower := by
    intro rows hrows
    change epsilon < |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j| at hrows
    by_cases hnonneg : 0 ≤ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j
    · left
      change epsilon ≤ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j
      rw [abs_of_nonneg hnonneg] at hrows
      exact hrows.le
    · right
      change target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j ≤ -epsilon
      rw [abs_of_neg (lt_of_not_ge hnonneg)] at hrows
      linarith
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hupper : (outerFeatureMatrixFiberRowMeasure n r).real upper ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
    simpa only [upper] using
      measureReal_outerFeatureMatrixFiberTargetBasisTestGramEntryCenteredDeviation_ge_le
        e target i j hepsilon
  have hlower : (outerFeatureMatrixFiberRowMeasure n r).real lower ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
    simpa only [lower] using
      measureReal_outerFeatureMatrixFiberTargetBasisTestGramEntryCenteredDeviation_le_neg_le
        e target i j hepsilon
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | epsilon < |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j -
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j|} ≤
        (outerFeatureMatrixFiberRowMeasure n r).real (upper ∪ lower) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (outerFeatureMatrixFiberRowMeasure n r).real upper +
        (outerFeatureMatrixFiberRowMeasure n r).real lower :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add hupper hlower
    _ = 2 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
      ring

/-- The bounded actual target-test Gram on one complete outer-row fiber. -/
def outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j

/-- The exact bounded actual target-test population center on one fiber. -/
def outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j

/-- All four bounded target-test entries satisfy a simultaneous fixed-fiber
Hoeffding bound around their exact population center. -/
theorem measureReal_outerFeatureMatrixFiberTargetBasisTest_fourEntryTail_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (finiteTwoGramEntryDeviationBadEvent
        (target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix e)
        (target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix e) epsilon) ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
  have htail : ∀ i j,
      (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | epsilon < |target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
            e rows i j - target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix e i j|} ≤
        2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
    intro i j
    simpa only [outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix,
      outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix] using
      measureReal_outerFeatureMatrixFiberTargetBasisTestGramEntry_absTail_le
        e target i j hepsilon
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (finiteTwoGramEntryDeviationBadEvent
          (target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix e)
          (target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix e) epsilon) ≤
        4 * (2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)))) :=
      measureReal_finiteTwoGramEntryDeviationBadEvent_le_four_mul
        (outerFeatureMatrixFiberRowMeasure n r)
        (target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix e)
        (target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix e) epsilon _ htail
    _ = 8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
      ring

end RealTrigPolynomial

end

end MMNNTrain
