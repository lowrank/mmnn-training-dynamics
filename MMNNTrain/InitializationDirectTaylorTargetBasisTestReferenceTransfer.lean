import MMNNTrain.InitializationDirectTaylorTargetBasisTestActualBridge
import MMNNTrain.InitializationDirectTaylorRawDeterminantEntrywiseTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorRandomMeanReferenceBridge
import MMNNTrain.InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail

/-!
The deterministic event transfer from the raw direct-Taylor target Gram to the
bounded target-test population reference.  This is only a pathwise reduction:
the three displayed failures retain their separate probabilistic charges.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The finite uniform cap obtained by summing all four direct-Taylor
entrywise factorial comparison caps. -/
def directTaylorTargetBasisTestActualErrorCap {n r : ℕ}
    (target : RealTrigPolynomial) (M : ℕ) (W H : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ _k : Fin n,
    target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
      (n := n) (r := r) M W H i j

private theorem outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap_nonneg
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (i j : Fin 2) :
    0 ≤ target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
      (n := n) (r := r) M W H i j := by
  have hcorrelation (q : Fin 2) :
      0 ≤ target.outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
        (n := n) (r := r) M W H q := by
    unfold outerFeatureMatrixFiberDirectTaylorCorrelationConditionalErrorCap
    exact mul_nonneg
      (div_nonneg (entryOuterFeatureDerivativeEnvelope_nonneg n r hW hH (M + 1))
        (by positivity))
      (norm_nonneg _)
  unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
  apply add_nonneg
  · apply mul_nonneg
    · exact mul_nonneg (abs_nonneg _) (hcorrelation i)
    · exact add_nonneg
        (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
        (mul_nonneg (abs_nonneg _) (hcorrelation j))
  · exact mul_nonneg
      (mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg)
      (mul_nonneg (abs_nonneg _) (hcorrelation j))

/-- Every single Gram-entry cap is bounded by the finite uniform cap. -/
theorem sum_directTaylorGramEntrySummandConditionalErrorCap_le_actualErrorCap
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (i j : Fin 2) :
    (∑ _k : Fin n,
      target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
        (n := n) (r := r) M W H i j) ≤
      target.directTaylorTargetBasisTestActualErrorCap (n := n) (r := r) M W H := by
  have hentry (a b : Fin 2) :
      0 ≤ ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H a b := by
    apply Finset.sum_nonneg
    intro k _
    exact
      outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap_nonneg
        target M hW hH a b
  have hrow (a : Fin 2) :
      0 ≤ ∑ b : Fin 2, ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H a b := by
    apply Finset.sum_nonneg
    intro b _
    exact hentry a b
  calc
    ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j ≤
        ∑ b : Fin 2, ∑ _k : Fin n,
          target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
            (n := n) (r := r) M W H i b :=
      Finset.single_le_sum (fun b _ ↦ hentry i b) (Finset.mem_univ j)
    _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H a b :=
      Finset.single_le_sum (fun a _ ↦ hrow a) (Finset.mem_univ i)
    _ = target.directTaylorTargetBasisTestActualErrorCap (n := n) (r := r) M W H := rfl

/-- The literal direct-Taylor reference failure is covered by a common-
environment failure, an outer-row truncation failure, or the bounded actual
target-test reference failure. -/
theorem initializationDirectTaylorCompressionTargetGramReferenceTailEvent_subset_actualReference
    {n r M : ℕ} (target : RealTrigPolynomial) {W H C epsilon : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hcap : ∀ i j,
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j ≤ C) :
    initializationDirectTaylorCompressionTargetGramReferenceTailEvent target n r M
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
        (C + epsilon) ⊆
      (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ ∪
        (initializationOuterFeatureMatrix n r) ⁻¹'
          outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) ∪
          initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r epsilon := by
  intro z hz
  by_cases henvironment : outerFeatureMatrixEnvironmentTuple n r z ∈
    outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H
  · by_cases hrows : initializationOuterFeatureMatrix n r z ∈
        outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
    · exact Or.inl (Or.inr hrows)
    · right
      by_contra hactual
      simp only [initializationDirectTaylorCompressionTargetGramReferenceTailEvent,
        finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq] at hz
      rcases hz with ⟨i, j, hfar⟩
      have hactualBound :=
        (not_mem_finiteTwoGramEntryDeviationBadEvent_iff
          (fun y ↦ target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
            (outerFeatureMatrixEnvironmentTuple n r y)
            (initializationOuterFeatureMatrix n r y))
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
          epsilon z).mp hactual
      have hbridge := target.abs_directTaylorCompressionTargetGram_sub_targetBasisTestActualGram_le
        z M hW hH henvironment hrows i j
      have hactualEntry :
          |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j -
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j|
            ≤ epsilon := by
        change |target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
            (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z) i j -
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j|
            ≤ epsilon
        exact hactualBound i j
      have htriangle :
          |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j -
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j|
            ≤ C + epsilon := by
        calc
          |target.directTaylorCompressionTargetGram
              (nonAmplitudeEnvironmentTuple n r z) M i j -
              initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target n r i j| =
              |(target.directTaylorCompressionTargetGram
                    (nonAmplitudeEnvironmentTuple n r z) M i j -
                  target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
                    n r z i j) +
                (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
                    n r z i j -
                  initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                    target n r i j)| := by
                congr 1
                ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := add_le_add (hbridge.trans (hcap i j)) hactualEntry
      exact (not_lt_of_ge htriangle) hfar
  · exact Or.inl (Or.inl henvironment)

/-- The raw direct-Taylor determinant failure is covered by the same three
literal failures after the standard finite two-by-two determinant loss. -/
theorem initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_subset_actualReference
    {n r M : ℕ} (target : RealTrigPolynomial) {W H C epsilon d : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hcap : ∀ i j,
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j ≤ C)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det) :
    (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
      (d - finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
        (C + epsilon)))ᶜ ⊆
      (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ ∪
        (initializationOuterFeatureMatrix n r) ⁻¹'
          outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) ∪
          initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r epsilon := by
  intro z hz
  by_contra hbad
  apply hz
  change d - finiteTwoDeterminantEntrywiseLoss
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
      (C + epsilon) ≤
    (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det
  apply target.mem_directTaylorCompressionTargetGramDetLowerEvent_of_not_mem_entrywiseDeviation
    M (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) hdet
  rw [not_mem_finiteTwoGramEntryDeviationBadEvent_iff]
  have hdirect : z ∉ initializationDirectTaylorCompressionTargetGramReferenceTailEvent
      target n r M
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
      (C + epsilon) := by
    intro htail
    have htransfer :=
      initializationDirectTaylorCompressionTargetGramReferenceTailEvent_subset_actualReference
        target (epsilon := epsilon) hW hH hcap
    exact hbad (htransfer htail)
  simpa only [initializationDirectTaylorCompressionTargetGramReferenceTailEvent,
    finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] using hdirect

/-- Any three separate charges for the event-transfer failures give a raw
direct-Taylor determinant lower-tail charge. -/
theorem measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_of
    {n r M : ℕ} (target : RealTrigPolynomial) {W H C epsilon d qE qR qA : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hcap : ∀ i j,
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j ≤ C)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    (henvironment :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) ≤ qE)
    (hrows :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationOuterFeatureMatrix n r) ⁻¹'
          outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)) ≤ qR)
    (hactual :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r epsilon) ≤ qA) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
        (d - finiteTwoDeterminantEntrywiseLoss
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
          (C + epsilon)))ᶜ ≤ qE + qR + qA := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
          (d - finiteTwoDeterminantEntrywiseLoss
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
            (C + epsilon)))ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
              (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ ∪
            (initializationOuterFeatureMatrix n r) ⁻¹'
              outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
                (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)) ∪
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
              target n r epsilon) :=
      measureReal_mono
        (initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_subset_actualReference
          target hW hH hcap hdet)
        (measure_ne_top _ _)
    _ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            ((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
                (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ ∪
              (initializationOuterFeatureMatrix n r) ⁻¹'
                outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
                  (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
              target n r epsilon) :=
      measureReal_union_le _ _
    _ ≤
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            ((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
                (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            ((initializationOuterFeatureMatrix n r) ⁻¹'
              outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
                (outerFeatureMatrixFiberOuterWeightRowGoodSet r W))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
              target n r epsilon) := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ (qE + qR) + qA := add_le_add (add_le_add henvironment hrows) hactual
    _ = qE + qR + qA := by ring

/-- The existing environment, outer-weight, and bounded-reference estimates
give a fully explicit, though not yet rate-calibrated, direct-Taylor raw
determinant lower tail. -/
theorem measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le
    {n r M N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (profileEpsilon deviation tau epsilon rho : ℝ)
    {W H C d : ℝ} (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau) ≤ rho)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hcap : ∀ i j,
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j ≤ C)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
        (d - finiteTwoDeterminantEntrywiseLoss
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
          (C + (epsilon + rho))))ᶜ ≤
      (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))) +
        (∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              n r x y profileEpsilon deviation +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))) := by
  apply target.measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_of
    (epsilon := epsilon + rho) hW hH hcap hdet
  · rw [← map_measureReal_apply]
    · exact measureReal_map_outerFeatureMatrixEnvironmentTuple_environmentGoodEvent_compl_le hH
    · exact measurable_pi_lambda _ fun q ↦
        measurable_pi_apply (q : InitializationCoordinate n r)
    · exact (measurableSet_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H).compl
  · have hbad : MeasurableSet
        (outerFeatureMatrixFiberDirectTaylorTruncationBadEvent (n := n) (r := r)
          (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)) := by
      change MeasurableSet (outerFeatureMatrixFiberOuterWeightTruncationBadEvent
        (n := n) (r := r) W)
      rw [outerFeatureMatrixFiberOuterWeightTruncationBadEvent_eq_iUnion]
      apply MeasurableSet.iUnion
      intro a
      exact (measurableSet_outerFeatureMatrixFiberOuterWeightRowBadSet r W).preimage
        (measurable_pi_apply a)
    rw [← map_measureReal_apply]
    · rw [initialization_outerFeatureMatrix_map_eq_pi_rowPair]
      exact measureReal_outerFeatureMatrixFiberOuterWeightTruncationBadEvent_le hW
    · exact measurable_initializationOuterFeatureMatrix n r
    · exact hbad
  · exact measureReal_targetBasisTestPopulationReferenceBadEvent_le
      k hn hr hN target profileEpsilon deviation tau epsilon rho hprofileEpsilon hdeviation
      hdeviation_lt_reference hbudget htau hepsilon

/-- The explicit finite sum of the four factorial comparison caps supplies
the cap premise of the direct-Taylor bounded-reference determinant tail. -/
theorem measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_cap
    {n r M N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (profileEpsilon deviation tau epsilon rho : ℝ)
    {W H d : ℝ} (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau) ≤ rho)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
        (d - finiteTwoDeterminantEntrywiseLoss
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
          (target.directTaylorTargetBasisTestActualErrorCap (n := n) (r := r) M W H +
            (epsilon + rho))))ᶜ ≤
      (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))) +
        (∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              n r x y profileEpsilon deviation +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))) := by
  refine measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le
    k hn hr hN target profileEpsilon deviation tau epsilon rho hprofileEpsilon hdeviation
    hdeviation_lt_reference hbudget htau hepsilon hW hH ?_ hdet
  intro i j
  exact target.sum_directTaylorGramEntrySummandConditionalErrorCap_le_actualErrorCap M hW hH i j

end RealTrigPolynomial

end

end MMNNTrain
