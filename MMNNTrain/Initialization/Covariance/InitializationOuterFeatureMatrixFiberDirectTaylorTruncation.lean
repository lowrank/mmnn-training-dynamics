import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorHoeffding

/-!
Row-local truncation for the direct-Taylor complete-row Gram fiber.

The literal Taylor correlations are unbounded.  This file supplies the exact
bounded replacement needed for a later analytic row-good event: it zeroes a
summand only outside that event, preserves product-row independence, and
identifies the original sum with the truncated sum away from the explicit
union of row failures.  No row-good probability or Taylor envelope is claimed.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The bounded replacement of a direct-Taylor Gram row summand.  It agrees
with the literal summand on `good` and is zero on its complement. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  good.indicator
    (target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k) p

/-- The complete-row sum of the row-locally truncated direct-Taylor Gram
summands. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2) : ℝ :=
  ∑ k, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
    e M i j k good (rows k)

/-- The exact product-fiber mean of the row-locally truncated sum. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (good : Set (ℝ × (Fin r → ℝ)))
    (i j : Fin 2) : ℝ :=
  ∫ rows, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
    e M good rows i j ∂outerFeatureMatrixFiberRowMeasure n r

/-- The centered row-locally truncated direct-Taylor Gram entry. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2) : ℝ :=
  target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      e M good rows i j -
    target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j

/-- The event on which at least one complete outer row is removed by the
row-local truncation. -/
def outerFeatureMatrixFiberDirectTaylorTruncationBadEvent {n r : ℕ}
    (good : Set (ℝ × (Fin r → ℝ))) : Set (Fin n → ℝ × (Fin r → ℝ)) :=
  {rows | ∃ k, rows k ∉ good}

/-- On a retained row, the truncated summand is exactly the literal one. -/
theorem outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand_eq_of_mem
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (p : ℝ × (Fin r → ℝ)) (hp : p ∈ good) :
    target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
      e M i j k good p =
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p := by
  rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
    Set.indicator_of_mem hp]

/-- A measurable row-good set makes each truncated summand Borel. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
      e M i j k good) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
  exact (measurable_outerFeatureMatrixFiberDirectTaylorGramEntrySummand
    e target M i j k).indicator hgood

/-- A row-local interval bound and an interval containing zero bound the
truncated summand globally. -/
theorem outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand_mem_Icc
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) {a b : ℝ}
    (hzero : (0 : ℝ) ∈ Set.Icc a b)
    (hbound : ∀ k p, p ∈ good →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈
        Set.Icc a b)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
      e M i j k good p ∈ Set.Icc a b := by
  by_cases hp : p ∈ good
  · rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
      Set.indicator_of_mem hp]
    exact hbound k p hp
  · rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
      Set.indicator_of_notMem hp]
    exact hzero

/-- The truncated summands remain independent because each still depends only
on its own complete outer row. -/
theorem iIndepFun_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    iIndepFun
      (fun k rows ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
        e M i j k good (rows k))
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  have hmeas (k : Fin n) :
      Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
        e M i j k good) :=
    measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
      e target M i j k good hgood
  exact iIndepFun_pi
    (X := fun k p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
      e M i j k good p)
    (fun k ↦ (hmeas k).aemeasurable)

/-- The centered truncated entry is the finite sum centered by its individual
row expectations. -/
theorem outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation_eq_sum_centered
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) {a b : ℝ}
    (hzero : (0 : ℝ) ∈ Set.Icc a b)
    (hbound : ∀ k p, p ∈ good →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈
        Set.Icc a b)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
        e M good rows i j =
      ∑ k, (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
          e M i j k good (rows k) -
        (outerFeatureMatrixFiberRowMeasure n r)[fun rows ↦
          target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
            e M i j k good (rows k)]) := by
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
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
          e M i j k good (rows k))
        (outerFeatureMatrixFiberRowMeasure n r) := by
    have hmeas :=
      measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
        e target M i j k good hgood
    refine Integrable.of_bound (hmeas.comp (measurable_pi_apply k)).aestronglyMeasurable
      (|a| + |b|) ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    apply abs_le.2
    have hrow :=
      outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand_mem_Icc
        e target M i j good hzero hbound k (rows k)
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b,
      hrow.1, hrow.2]
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hintegrable k)]
  rw [← Finset.sum_sub_distrib]

/-- A row-local analytic envelope yields an upper Hoeffding tail for the
truncated direct-Taylor Gram entry. -/
theorem measureReal_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation_ge_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) {a b ε : ℝ}
    (hzero : (0 : ℝ) ∈ Set.Icc a b)
    (hbound : ∀ k p, p ∈ good →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈
        Set.Icc a b)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
        e M good rows i j} ≤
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
    outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation_eq_sum_centered
      e target M i j good hgood hzero hbound] using
    measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
        e M i j k good (rows k))
      (iIndepFun_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
        e target M i j good hgood)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
          e target M i j k good hgood).comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand_mem_Icc
          e target M i j good hzero hbound k (rows k)) hε

/-- The same row-local analytic envelope yields the lower Hoeffding tail. -/
theorem measureReal_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation_le_neg_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) {a b ε : ℝ}
    (hzero : (0 : ℝ) ∈ Set.Icc a b)
    (hbound : ∀ k p, p ∈ good →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈
        Set.Icc a b)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
        e M good rows i j ≤ -ε} ≤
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
    outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation_eq_sum_centered
      e target M i j good hgood hzero hbound] using
    measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
        e M i j k good (rows k))
      (iIndepFun_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
        e target M i j good hgood)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
          e target M i j k good hgood).comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand_mem_Icc
          e target M i j good hzero hbound k (rows k)) hε

/-- Outside the row-failure union, the literal and truncated complete-row
sums coincide exactly. -/
theorem outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_eq_truncatedRowSum_of_not_mem
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2)
    (hrows : rows ∉ outerFeatureMatrixFiberDirectTaylorTruncationBadEvent good) :
    target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j =
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
        e M good rows i j := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryRowSum
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
  apply Finset.sum_congr rfl
  intro k _
  have hk : rows k ∈ good := by
    by_contra hnot
    apply hrows
    exact ⟨k, hnot⟩
  rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
    Set.indicator_of_mem hk]

/-- The reassembled raw target-Gram entry equals the bounded truncated row sum
whenever no complete outer row is discarded. -/
theorem directTaylorCompressionTargetGram_outerFeatureMatrixReassembly_eq_truncatedRowSum_of_not_mem
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2)
    (hrows : rows ∉ outerFeatureMatrixFiberDirectTaylorTruncationBadEvent good) :
    target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) M i j =
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
        e M good rows i j := by
  rw [directTaylorCompressionTargetGram_outerFeatureMatrixReassembly_eq_rowSum,
    outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_eq_truncatedRowSum_of_not_mem
      e target M good rows i j hrows]

end RealTrigPolynomial

end

end MMNNTrain
