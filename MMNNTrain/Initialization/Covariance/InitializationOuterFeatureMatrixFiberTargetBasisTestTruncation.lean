import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorActualTruncatedBridge
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestMean

/-!
The row-local truncation of the bounded target-test Gram, matched to the
existing direct-Taylor truncation.  This is a deterministic comparison layer.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The bounded-test summand with the same row-local indicator used for the
direct-Taylor summand. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  good.indicator (target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k) p

/-- The complete-row sum of the bounded-test summands with a common
row-local truncation. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2) : ℝ :=
  ∑ k, target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
    e i j k good (rows k)

/-- A measurable row indicator preserves Borel measurability of the bounded
target-test summand. -/
theorem measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable (target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
      e i j k good) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
  exact (measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
    e target i j k).indicator hgood

/-- The exact product-fiber mean of the matched bounded target-test row sum. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (good : Set (ℝ × (Fin r → ℝ)))
    (i j : Fin 2) : ℝ :=
  ∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
    e good rows i j ∂outerFeatureMatrixFiberRowMeasure n r

/-- The matched bounded-test summand has the same uniform envelope before and
after its row-local truncation. -/
theorem abs_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand_le_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
        e i j k good p| ≤
      (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) := by
  by_cases hp : p ∈ good
  · rw [outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
      Set.indicator_of_mem hp]
    unfold outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
    rw [abs_mul, abs_mul, abs_mul]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (target.abs_outerFeatureMatrixFiberRowTargetBasisTestCoefficient_le_envelope e i k p)
        (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left
        (target.abs_outerFeatureMatrixFiberRowTargetBasisTestCoefficient_le_envelope e j k p)
        (abs_nonneg _)
    · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    · exact mul_nonneg (abs_nonneg _)
        target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  · rw [outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
      Set.indicator_of_notMem hp]
    simpa only [abs_zero] using
      mul_nonneg
        (mul_nonneg (abs_nonneg ((Real.sqrt (n : ℝ))⁻¹))
          target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
        (mul_nonneg (abs_nonneg ((Real.sqrt (n : ℝ))⁻¹))
          target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)

/-- The untruncated bounded-test summand obeys the same envelope. -/
theorem abs_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand_le_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k p| ≤
      (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) := by
  simpa only [outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
    Set.indicator_univ] using
    target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand_le_envelope
      e i j k Set.univ p

/-- A complete bounded-test row is bounded by the finite sum of its uniform
summand envelopes. -/
theorem abs_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum_le_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 2) :
    |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| ≤
      ∑ _k : Fin n,
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
  calc
    |∑ k, target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)| ≤
        ∑ k, |target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n,
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) := by
      apply Finset.sum_le_sum
      intro k _
      exact target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand_le_envelope
        e i j k (rows k)

/-- The row-local truncation preserves the same complete-row envelope. -/
theorem abs_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum_le_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2) :
    |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j| ≤
      ∑ _k : Fin n,
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
  calc
    |∑ k, target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
        e i j k good (rows k)| ≤
        ∑ k, |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
          e i j k good (rows k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n,
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) := by
      apply Finset.sum_le_sum
      intro k _
      exact target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand_le_envelope
        e i j k good (rows k)

/-- The matched bounded-test complete-row sum is integrable under any Borel
row truncation. -/
theorem integrable_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (good : Set (ℝ × (Fin r → ℝ)))
    (hgood : MeasurableSet good) (i j : Fin 2) :
    Integrable (fun rows ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
  apply integrable_finsetSum Finset.univ
  intro k _
  have hmeas :=
    target.measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
      e i j k good hgood
  refine Integrable.of_bound (hmeas.comp (measurable_pi_apply k)).aestronglyMeasurable
    ((|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
      (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) ?_
  filter_upwards with rows
  rw [Real.norm_eq_abs]
  exact target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand_le_envelope
    e i j k good (rows k)

/-- The untruncated bounded-test complete row is integrable as the trivial
row truncation. -/
theorem integrable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) :
    Integrable (fun rows ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
  have h := target.integrable_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
    e Set.univ MeasurableSet.univ i j
  refine h.congr ?_
  filter_upwards with rows
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
  apply Finset.sum_congr rfl
  intro k _
  rw [outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
    Set.indicator_univ]

/-- Outside its row-failure union, the bounded-test row sum is unchanged by
the same row-local truncation. -/
theorem outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum_eq_truncatedRowSum_of_not_mem
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (good : Set (ℝ × (Fin r → ℝ)))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2)
    (hrows : rows ∉ outerFeatureMatrixFiberDirectTaylorTruncationBadEvent good) :
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j =
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
  apply Finset.sum_congr rfl
  intro k _
  have hk : rows k ∈ good := by
    by_contra hnot
    apply hrows
    exact ⟨k, hnot⟩
  rw [outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
    Set.indicator_of_mem hk]

private theorem outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap_nonneg
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (i j : Fin 2) :
    0 ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
      (n := n) (r := r) M W H i j := by
  have hcap (q : Fin 2) :
      0 ≤ target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
        (n := n) (r := r) M W H q := by
    unfold outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
    exact mul_nonneg
      (div_nonneg (entryOuterFeatureDerivativeEnvelope_nonneg n r hW hH (M + 1))
        (by positivity)) (norm_nonneg _)
  unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
  apply add_nonneg
  · apply mul_nonneg
    · exact mul_nonneg (abs_nonneg _) (hcap i)
    · exact add_nonneg
        (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
        (mul_nonneg (abs_nonneg _) (hcap j))
  · exact mul_nonneg
      (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
      (mul_nonneg (abs_nonneg _) (hcap j))

/-- The two matched truncated summands differ by the deterministic retained-row
cap, including on discarded rows where both summands vanish. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedSummand_sub_targetBasisTestTruncated_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (i j : Fin 2) (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand e M i j k
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand e i j k
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p| ≤
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
        (n := n) (r := r) M W H i j := by
  by_cases hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  · rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
      outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
      Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    have herror :=
      target.abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_sub_targetBasisTest_le_error
        e M i j k p
    have hcap :=
      outerFeatureMatrixFiberDirectTaylorGramEntrySummandErrorEnvelope_le_of_environment_row_cap
        e target M hW hH hfrequency hhidden i j k p hp
    exact herror.trans hcap
  · rw [outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand,
      outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand,
      Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    simpa using
      outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap_nonneg
        target M hW hH i j

/-- The two matched truncated complete-row sums differ by the finite sum of
their deterministic retained-row comparison caps. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedRowSum_sub_targetBasisTestTruncated_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 2) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) rows i j| ≤
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
    outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ k, (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand e M i j k
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k) -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand e i j k
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k))| ≤
        ∑ k, |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand e M i j k
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k) -
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand e i j k
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) (rows k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
      apply Finset.sum_le_sum
      intro k _
      have hrow :=
        abs_outerFeatureMatrixFiberDirectTaylorTruncatedSummand_sub_targetBasisTestTruncated_le
          e target M hW hH hfrequency hhidden i j k (rows k)
      exact hrow

/-- The matching truncated product-row means inherit the finite deterministic
Taylor comparison cap. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_targetBasisTestTruncatedMean_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (i j : Fin 2) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean e
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j| ≤
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
  let good : Set (ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  let D : ℝ := ∑ _k : Fin n,
    target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
      (n := n) (r := r) M W H i j
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hdirectMeas : Measurable (fun rows ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M good rows i j) := by
    unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
    apply Finset.measurable_sum
    intro k _
    exact (measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
      e target M i j k good (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W)).comp
        (measurable_pi_apply k)
  have hactualMeas : Measurable (fun rows ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j) := by
    unfold outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
    apply Finset.measurable_sum
    intro k _
    exact (target.measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedSummand
      e i j k good (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W)).comp
        (measurable_pi_apply k)
  have hdiff : Integrable (fun rows ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M good rows i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
    refine Integrable.of_bound (hdirectMeas.sub hactualMeas).aestronglyMeasurable D ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    have hrow :=
      target.abs_outerFeatureMatrixFiberDirectTaylorTruncatedRowSum_sub_targetBasisTestTruncated_le
        e M hW hH hfrequency hhidden rows i j
    simpa only [D, good] using hrow
  have hactual : Integrable (fun rows ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) :=
    target.integrable_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good
      (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j
  have hdirect : Integrable (fun rows ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M good rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
    refine (hdiff.add hactual).congr ?_
    filter_upwards with rows
    change (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M good rows i j -
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j) +
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j =
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M good rows i j
    ring
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
    outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean
  calc
    |(∫ rows,
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M good rows i j
          ∂outerFeatureMatrixFiberRowMeasure n r) -
        ∫ rows,
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j
            ∂outerFeatureMatrixFiberRowMeasure n r| =
        ‖∫ rows,
          target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum e M good rows i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j
            ∂outerFeatureMatrixFiberRowMeasure n r‖ := by
      rw [integral_sub hdirect hactual, Real.norm_eq_abs]
    _ ≤ ∫ _rows, D ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply norm_integral_le_of_norm_le (integrable_const D)
      filter_upwards with rows
      rw [Real.norm_eq_abs]
      have hrow :=
        abs_outerFeatureMatrixFiberDirectTaylorTruncatedRowSum_sub_targetBasisTestTruncated_le
          e target M hW hH hfrequency hhidden rows i j
      simpa only [D, good] using hrow
    _ = D := by simp
    _ = ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := rfl

/-- The bounded actual-test truncation bias is charged only to the explicit
outer-weight row-failure event. -/
theorem abs_outerFeatureMatrixFiberTargetBasisTestTruncatedMean_sub_mean_le_outerWeightCharge
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) {W : ℝ} (hW : 0 ≤ W) (i j : Fin 2) :
    |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean e
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j| ≤
      (2 * ∑ _k : Fin n,
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) *
        (∑ _k : Fin n, ∑ _l : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
  let good : Set (ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  let bad : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W
  let B : ℝ := ∑ _k : Fin n,
    (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
      (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)
  let K : ℝ := 2 * B
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hgood : MeasurableSet good := by
    exact measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  have hbad : MeasurableSet bad := by
    dsimp only [bad]
    rw [outerFeatureMatrixFiberOuterWeightTruncationBadEvent_eq_iUnion]
    apply MeasurableSet.iUnion
    intro k
    exact (measurableSet_outerFeatureMatrixFiberOuterWeightRowBadSet r W).preimage
      (measurable_pi_apply k)
  have hB : 0 ≤ B := by
    dsimp only [B]
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg
      (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
      (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by norm_num) hB
  have htruncated : Integrable (fun rows ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
    exact
      target.integrable_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
        e good hgood i j
  have hmean : Integrable (fun rows ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) :=
    target.integrable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e i j
  let h : (Fin n → ℝ × (Fin r → ℝ)) → ℝ := bad.indicator fun _ ↦ K
  have hh : Integrable h (outerFeatureMatrixFiberRowMeasure n r) := by
    dsimp only [h]
    rw [integrable_indicator_iff hbad]
    exact integrableOn_const
  have hpoint (rows : Fin n → ℝ × (Fin r → ℝ)) :
      ‖target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j -
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j‖ ≤ h rows := by
    by_cases hrows : rows ∈ bad
    · dsimp only [h]
      rw [Set.indicator_of_mem hrows]
      rw [Real.norm_eq_abs]
      have htruncatedBound :=
        target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum_le_envelope
          e good rows i j
      have hmeanBound :=
        target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum_le_envelope e rows i j
      calc
        |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| ≤
            |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
              e good rows i j| +
              |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| :=
          calc
            |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
                e good rows i j -
                target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| =
                |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
                  e good rows i j +
                  -target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| := by
              rw [sub_eq_add_neg]
            _ ≤ |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
                e good rows i j| +
                |-target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| :=
              abs_add_le _ _
            _ = |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
                e good rows i j| +
                |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j| := by
              rw [abs_neg]
        _ ≤ B + B := by simpa only [B] using add_le_add htruncatedBound hmeanBound
        _ = K := by dsimp only [K]; ring
    · dsimp only [h]
      rw [Set.indicator_of_notMem hrows]
      rw [Real.norm_eq_abs]
      have heq : target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j =
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum
            e good rows i j := by
        apply
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum_eq_truncatedRowSum_of_not_mem
            e good rows i j
        simpa only [bad, good, outerFeatureMatrixFiberOuterWeightTruncationBadEvent] using hrows
      rw [← heq, sub_self, abs_zero]
  have hcharge : (outerFeatureMatrixFiberRowMeasure n r).real bad ≤
      ∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    dsimp only [bad]
    exact measureReal_outerFeatureMatrixFiberOuterWeightTruncationBadEvent_le hW
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean
    outerFeatureMatrixFiberTargetBasisTestGramEntryMean
  calc
    |(∫ rows,
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j
          ∂outerFeatureMatrixFiberRowMeasure n r) -
        ∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j
          ∂outerFeatureMatrixFiberRowMeasure n r| =
        ‖∫ rows,
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedRowSum e good rows i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j
            ∂outerFeatureMatrixFiberRowMeasure n r‖ := by
      rw [integral_sub htruncated hmean, Real.norm_eq_abs]
    _ ≤ ∫ rows, h rows ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply norm_integral_le_of_norm_le hh
      filter_upwards with rows
      exact hpoint rows
    _ = (outerFeatureMatrixFiberRowMeasure n r).real bad * K := by
      dsimp only [h]
      rw [integral_indicator_const K hbad, smul_eq_mul]
    _ = K * (outerFeatureMatrixFiberRowMeasure n r).real bad := by ring
    _ ≤ K * (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcharge hK
    _ = (2 * ∑ _k : Fin n,
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) *
        (∑ _k : Fin n, ∑ _l : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
      rfl

/-- The direct-Taylor truncated mean is close to the untruncated bounded-test
mean by the conditional Taylor cap plus the explicit row-failure charge. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_targetBasisTestMean_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (i j : Fin 2) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j| ≤
      (∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j) +
        (2 * ∑ _k : Fin n,
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
            (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) *
          (∑ _k : Fin n, ∑ _l : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
  calc
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j| =
        |(target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean e
              (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j) +
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean e
              (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j)| := by
      congr 1
      ring
    _ ≤
        |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean e
              (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j| +
          |target.outerFeatureMatrixFiberTargetBasisTestGramEntryTruncatedMean e
              (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j| :=
      abs_add_le _ _
    _ ≤
        (∑ _k : Fin n,
          target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
            (n := n) (r := r) M W H i j) +
          (2 * ∑ _k : Fin n,
            (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
              (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) *
            (∑ _k : Fin n, ∑ _l : Fin r,
              2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
      apply add_le_add
      · exact
          abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_targetBasisTestTruncatedMean_le
            e target M hW hH hfrequency hhidden i j
      · exact
          abs_outerFeatureMatrixFiberTargetBasisTestTruncatedMean_sub_mean_le_outerWeightCharge
            e target hW i j

end RealTrigPolynomial

end

end MMNNTrain
