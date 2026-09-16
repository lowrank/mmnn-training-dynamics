import MMNNTrain.InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail

/-!
Raw direct-Taylor entry tails after an explicit outer-weight row truncation.

The only remaining hypothesis is a pointwise summand envelope on retained
rows.  The theorem combines the exact discarded-row Gaussian charge with the
already proved finite Hoeffding charge.  It makes no claim that the required
envelope holds on every common environment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The upper raw-entry tail around the truncated fiber mean is bounded by
the outer-weight truncation charge plus the exact Hoeffding charge. -/
theorem measureReal_outerFeatureMatrixFiberDirectTaylorRowSum_sub_outerWeightTruncatedMean_ge_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {W a b ε : ℝ}
    (hW : 0 ≤ W) (hzero : (0 : ℝ) ∈ Set.Icc a b)
    (hbound : ∀ k p, p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈
        Set.Icc a b)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j} ≤
      (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) := by
  let good : Set (ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  let bad : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let truncatedUpper : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows | ε ≤
    target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
      e M good rows i j}
  have hsubset :
      {rows | ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j} ⊆
        bad ∪ truncatedUpper := by
    intro rows hrows
    by_cases hbad : rows ∈ bad
    · exact Or.inl hbad
    · right
      change ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
        e M good rows i j
      unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
      rw [← target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_eq_truncatedRowSum_of_not_mem
        e M good rows i j]
      · exact hrows
      · exact hbad
  have hbadTail : (outerFeatureMatrixFiberRowMeasure n r).real bad ≤
      ∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    simpa only [bad] using
      measureReal_outerFeatureMatrixFiberOuterWeightTruncationBadEvent_le
        (n := n) (r := r) hW
  have hHoeffding : (outerFeatureMatrixFiberRowMeasure n r).real truncatedUpper ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) := by
    simpa only [truncatedUpper] using
      measureReal_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation_ge_le
        e target M i j good
        (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W) hzero
        (by simpa only [good] using hbound) hε
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | ε ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
          target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j} ≤
        (outerFeatureMatrixFiberRowMeasure n r).real (bad ∪ truncatedUpper) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (outerFeatureMatrixFiberRowMeasure n r).real bad +
        (outerFeatureMatrixFiberRowMeasure n r).real truncatedUpper :=
      measureReal_union_le _ _
    _ ≤ (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
        Real.exp (-ε ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) :=
      add_le_add hbadTail hHoeffding

/-- The lower raw-entry tail around the truncated fiber mean has the same
outer-weight truncation and Hoeffding charges. -/
theorem measureReal_outerFeatureMatrixFiberDirectTaylorRowSum_sub_outerWeightTruncatedMean_le_neg_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) {W a b ε : ℝ}
    (hW : 0 ≤ W) (hzero : (0 : ℝ) ∈ Set.Icc a b)
    (hbound : ∀ k p, p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W →
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p ∈
        Set.Icc a b)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j ≤ -ε} ≤
      (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) := by
  let good : Set (ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  let bad : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let truncatedLower : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows |
    target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
      e M good rows i j ≤ -ε}
  have hsubset :
      {rows | target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j ≤ -ε} ⊆
        bad ∪ truncatedLower := by
    intro rows hrows
    by_cases hbad : rows ∈ bad
    · exact Or.inl hbad
    · right
      change target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
        e M good rows i j ≤ -ε
      unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation
      rw [← target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_eq_truncatedRowSum_of_not_mem
        e M good rows i j]
      · exact hrows
      · exact hbad
  have hbadTail : (outerFeatureMatrixFiberRowMeasure n r).real bad ≤
      ∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    simpa only [bad] using
      measureReal_outerFeatureMatrixFiberOuterWeightTruncationBadEvent_le
        (n := n) (r := r) hW
  have hHoeffding : (outerFeatureMatrixFiberRowMeasure n r).real truncatedLower ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) := by
    simpa only [truncatedLower] using
      measureReal_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedCenteredDeviation_le_neg_le
        e target M i j good
        (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W) hzero
        (by simpa only [good] using hbound) hε
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum e M rows i j -
          target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j ≤ -ε} ≤
        (outerFeatureMatrixFiberRowMeasure n r).real (bad ∪ truncatedLower) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (outerFeatureMatrixFiberRowMeasure n r).real bad +
        (outerFeatureMatrixFiberRowMeasure n r).real truncatedLower :=
      measureReal_union_le _ _
    _ ≤ (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
        Real.exp (-ε ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance a b)) :=
      add_le_add hbadTail hHoeffding

end RealTrigPolynomial

end

end MMNNTrain
