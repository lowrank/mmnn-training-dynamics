import MMNNTrain.InitializationDirectTaylorCompressionTargetGramRandomMeanTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorActualTruncatedBridge
import
  MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceActualWitness

/-!
The literal pathwise bridge from the direct-Taylor target Gram to the bounded
centered-target test Gram.  It uses the existing retained-row truncation only
to expose the factorial comparison cap; no probability estimate is asserted.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- On a good common environment with no discarded outer row, each literal
direct-Taylor Gram entry is within the summed retained-row cap of the actual
bounded centered-target test Gram entry. -/
theorem abs_directTaylorCompressionTargetGram_sub_targetBasisTestActualGram_le
    {n r : ℕ} (target : RealTrigPolynomial) (z : InitializationCoordinate n r → ℝ)
    (M : ℕ) {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H)
    (henvironment : outerFeatureMatrixEnvironmentTuple n r z ∈
      outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)
    (hrows : initializationOuterFeatureMatrix n r z ∉
      outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W))
    (i j : Fin 2) :
    |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j -
        target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j| ≤
      ∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j := by
  rcases mem_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent_bounds
    (outerFeatureMatrixEnvironmentTuple n r z) henvironment with ⟨hfrequency, hhidden⟩
  rw [target.directTaylorCompressionTargetGram_entry_eq_outerFeatureMatrixFiberRowSum]
  change |target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum
      (outerFeatureMatrixEnvironmentTuple n r z) M
      (initializationOuterFeatureMatrix n r z) i j -
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
        (outerFeatureMatrixEnvironmentTuple n r z)
        (initializationOuterFeatureMatrix n r z) i j| ≤ _
  rw [outerFeatureMatrixFiberDirectTaylorGramEntryRowSum_eq_truncatedRowSum_of_not_mem
    (outerFeatureMatrixEnvironmentTuple n r z) target M
    (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
    (initializationOuterFeatureMatrix n r z) i j hrows]
  exact abs_outerFeatureMatrixFiberDirectTaylorTruncatedRowSum_sub_targetBasisTest_le
    (outerFeatureMatrixEnvironmentTuple n r z) target M hW hH hfrequency hhidden
    (initializationOuterFeatureMatrix n r z) i j hrows

end RealTrigPolynomial

end

end MMNNTrain
