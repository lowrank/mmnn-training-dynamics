import MMNNTrain.InitializationDirectTaylorCompressionTargetGramRandomMeanTail

/-!
The literal direct-Taylor reference bridge.

The existing global estimate controls the initialized raw target Gram around
its random truncated fiber mean.  This file adds only the finite triangle
splice to a deterministic reference.  The mean-to-reference tail remains an
explicit analytic input.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal initialized raw target Gram exits an entrywise box around a
deterministic two-by-two reference matrix. -/
def initializationDirectTaylorCompressionTargetGramReferenceTailEvent
    (target : RealTrigPolynomial) (n r M : ℕ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) (epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteTwoEntryBadEvent fun i j ↦
    {z | epsilon < |target.directTaylorCompressionTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M i j - reference i j|}

/-- The supplied analytic bad event: the random truncated fiber mean exits
an entrywise `eta`-box around the deterministic reference. -/
def initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
    (target : RealTrigPolynomial) (n r M : ℕ) (W eta : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteTwoEntryBadEvent fun i j ↦
    {z | eta < |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
      (outerFeatureMatrixEnvironmentTuple n r z) M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j - reference i j|}

/-- A literal raw-Gram reference failure is covered by either the existing
random-center tail or the supplied mean-reference tail. -/
theorem initializationDirectTaylorCompressionTargetGramReferenceTailEvent_subset_union
    (target : RealTrigPolynomial) {n r M : ℕ} (W : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) {epsilon eta : ℝ} :
    initializationDirectTaylorCompressionTargetGramReferenceTailEvent
        target n r M reference (epsilon + eta) ⊆
      initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
          target n r M W epsilon ∪
        initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
          target n r M W eta reference := by
  intro z hz
  by_contra hgood
  simp only [Set.mem_union, not_or] at hgood
  have hcentered : ∀ i j,
      |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j -
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
          (outerFeatureMatrixEnvironmentTuple n r z) M
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j| ≤ epsilon := by
    simpa only [initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent,
      finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] using
      hgood.1
  have hmean : ∀ i j,
      |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
          (outerFeatureMatrixEnvironmentTuple n r z) M
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j - reference i j| ≤ eta := by
    simpa only [initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent,
      finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] using
      hgood.2
  simp only [initializationDirectTaylorCompressionTargetGramReferenceTailEvent,
    finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨i, j, hij⟩
  have htriangle :
      |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j -
        reference i j| ≤
        |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j -
          target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
            (outerFeatureMatrixEnvironmentTuple n r z) M
              (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j| +
          |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
            (outerFeatureMatrixEnvironmentTuple n r z) M
              (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j - reference i j| := by
    calc
      |target.directTaylorCompressionTargetGram
          (nonAmplitudeEnvironmentTuple n r z) M i j - reference i j| =
          |(target.directTaylorCompressionTargetGram
              (nonAmplitudeEnvironmentTuple n r z) M i j -
            target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
              (outerFeatureMatrixEnvironmentTuple n r z) M
                (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j) +
            (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
              (outerFeatureMatrixEnvironmentTuple n r z) M
                (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j - reference i j)| := by
            congr 1
            ring
      _ ≤ _ := abs_add_le _ _
  exact (not_lt_of_ge (htriangle.trans (add_le_add (hcentered i j) (hmean i j)))) hij

/-- The deterministic-reference literal raw-Gram tail is bounded by the
global random-center charge plus the supplied mean-reference tail. -/
theorem measureReal_initializationDirectTaylorCompressionTargetGramReferenceTail_le
    (target : RealTrigPolynomial) {n r M : ℕ} {W H epsilon eta : ℝ}
    (reference : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationDirectTaylorCompressionTargetGramReferenceTailEvent
        target n r M reference (epsilon + eta)) ≤
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
          (directTaylorEnvironmentSummandCap n r W H M
            target.centeredTargetL2BasisNormCap) epsilon +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
            target n r M W eta reference) := by
  have hsubset :
      initializationDirectTaylorCompressionTargetGramReferenceTailEvent
          target n r M reference (epsilon + eta) ⊆
        initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
            target n r M W epsilon ∪
          initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
            target n r M W eta reference :=
    target.initializationDirectTaylorCompressionTargetGramReferenceTailEvent_subset_union
      W reference
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorCompressionTargetGramReferenceTailEvent
          target n r M reference (epsilon + eta)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
              target n r M W epsilon ∪
            initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
              target n r M W eta reference) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
            target n r M W epsilon) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
              target n r M W eta reference) :=
      measureReal_union_le _ _
    _ ≤ _ := by
      gcongr
      exact measureReal_initializationDirectTaylorCompressionTargetGramTruncatedMeanTail_le
        target hW hH hepsilon

end RealTrigPolynomial

end

end MMNNTrain
