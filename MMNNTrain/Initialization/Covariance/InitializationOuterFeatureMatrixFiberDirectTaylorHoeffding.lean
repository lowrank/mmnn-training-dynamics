import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorCoefficient
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCentered

/-!
Fixed-fiber Hoeffding tails for the literal direct-Taylor target Gram.

The Taylor correlations are not bounded globally.  Accordingly every tail in
this file keeps its complete-row interval premise explicit.  The result is the
probabilistic layer needed once an analytic row bound or truncation supplies
that premise; it makes no unconditional direct-Taylor concentration claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- One complete-row summand of an uncut direct-Taylor target-Gram entry. -/
def outerFeatureMatrixFiberDirectTaylorGramEntrySummand {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  ((Real.sqrt (n : ℝ))⁻¹ *
      target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k p) *
    ((Real.sqrt (n : ℝ))⁻¹ *
      target.outerFeatureMatrixFiberDirectTaylorCorrelation e M j k p)

/-- The literal direct-Taylor target-Gram entry on a fixed common-environment
fiber, represented as its complete-row sum. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryRowSum {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 2) : ℝ :=
  ∑ k, target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k)

/-- The product-fiber population mean of one direct-Taylor target-Gram entry. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryMean {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) : ℝ :=
  ∫ rows, target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j
    ∂outerFeatureMatrixFiberRowMeasure n r

/-- The centered direct-Taylor target-Gram entry on one complete-row fiber. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 2) : ℝ :=
  target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
    target.outerFeatureMatrixFiberDirectTaylorGramEntryMean e M i j

/-- The reassembled raw target-Gram entry is definitionally its complete-row
direct-Taylor sum. -/
theorem directTaylorCompressionTargetGram_outerFeatureMatrixReassembly_eq_rowSum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 2) :
    target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) M i j =
      target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j := by
  rw [directTaylorCompressionTargetGram_outerFeatureMatrixReassembly_entry_eq_sum]
  rfl

/-- One direct-Taylor Gram summand is measurable in its complete outer row. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorGramEntrySummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k) := by
  exact (measurable_const.mul
    (measurable_outerFeatureMatrixFiberDirectTaylorCorrelation e target M i k)).mul
    (measurable_const.mul
      (measurable_outerFeatureMatrixFiberDirectTaylorCorrelation e target M j k))

/-- The complete-row summands of a fixed direct-Taylor target-Gram entry are
jointly independent under their literal product law. -/
theorem iIndepFun_outerFeatureMatrixFiberDirectTaylorGramEntrySummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) :
    iIndepFun
      (fun k rows ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k))
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  have hmeas (k : Fin n) :
      Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k) :=
    measurable_outerFeatureMatrixFiberDirectTaylorGramEntrySummand e target M i j k
  exact iIndepFun_pi
    (X := fun k p ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p)
    (fun k ↦ (hmeas k).aemeasurable)

/-- The centered direct-Taylor entry is the sum centered by its individual
complete-row expectations whenever each row summand has the stated interval
bound. -/
theorem outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation_eq_sum_centered
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {a b : ℝ}
    (hbound : ∀ k p,
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈ Set.Icc a b)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    target.outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation e M rows i j =
      ∑ k, (target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k) -
        (outerFeatureMatrixFiberRowMeasure n r)[fun rows ↦
          target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k)]) := by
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
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k))
        (outerFeatureMatrixFiberRowMeasure n r) := by
    refine Integrable.of_bound
      ((measurable_outerFeatureMatrixFiberDirectTaylorGramEntrySummand e target M i j k).comp
        (measurable_pi_apply k)).aestronglyMeasurable (|a| + |b|) ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    apply abs_le.2
    have hrow := hbound k (rows k)
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b,
      hrow.1, hrow.2]
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryMean
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryRowSum
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hintegrable k)]
  rw [← Finset.sum_sub_distrib]

/-- A complete-row interval bound gives the upper fixed-fiber Hoeffding tail
for one direct-Taylor target-Gram entry. -/
theorem measureReal_outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation_ge_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {a b ε : ℝ}
    (hbound : ∀ k p,
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈ Set.Icc a b)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation
        e M rows i j} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) := by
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
    outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation_eq_sum_centered e target M
      i j hbound] using
    measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberDirectTaylorGramEntrySummand e target M i j)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberDirectTaylorGramEntrySummand e target M i j k).comp
          (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦ hbound k (rows k)) hε

/-- A complete-row interval bound gives the lower fixed-fiber Hoeffding tail
for one direct-Taylor target-Gram entry. -/
theorem measureReal_outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation_le_neg_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {a b ε : ℝ}
    (hbound : ∀ k p,
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈ Set.Icc a b)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | target.outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation
        e M rows i j ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) := by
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
    outerFeatureMatrixFiberDirectTaylorGramEntryCenteredDeviation_eq_sum_centered e target M
      i j hbound] using
    measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberDirectTaylorGramEntrySummand e target M i j)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberDirectTaylorGramEntrySummand e target M i j k).comp
          (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦ hbound k (rows k)) hε

end RealTrigPolynomial

end

end MMNNTrain
