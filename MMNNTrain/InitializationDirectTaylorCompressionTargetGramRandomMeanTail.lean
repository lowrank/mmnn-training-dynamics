import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorGlobalEnvironmentTail
import MMNNTrain.InitializationDirectTaylorTargetGramMeasurability

/-!
The global complete-row tail rewritten for the literal initialized raw
direct-Taylor target Gram.  Its center is still the random truncated fiber
mean, not a deterministic reference matrix.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal raw direct-Taylor target Gram exits an entrywise epsilon box
around its common-environment-dependent truncated fiber mean. -/
def initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
    (target : RealTrigPolynomial) (n r M : ℕ) (W ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteTwoEntryBadEvent fun i j ↦
    {z | ε < |target.directTaylorCompressionTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M i j -
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        (outerFeatureMatrixEnvironmentTuple n r z) M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j|}

/-- The random-center raw direct-Taylor tail event is Borel. -/
theorem measurableSet_initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
    (target : RealTrigPolynomial) (n r M : ℕ) (W ε : ℝ) :
    MeasurableSet (initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
      target n r M W ε) := by
  unfold initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
  apply measurableSet_finiteTwoEntryBadEvent
  intro i j
  have hnonAmplitude : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  have hOuterEnvironment : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  have hgram : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j) :=
    (measurable_directTaylorCompressionTargetGram_entry target M i j).comp hnonAmplitude
  have hmean : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        (outerFeatureMatrixEnvironmentTuple n r z) M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j) :=
    (measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
      target M i j (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
      (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W)).comp hOuterEnvironment
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hgram.sub hmean))

/-- The literal raw direct-Taylor target-Gram entry is the complete-row sum
on its own common-environment fiber. -/
theorem directTaylorCompressionTargetGram_entry_eq_outerFeatureMatrixFiberRowSum
    (target : RealTrigPolynomial) {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (M : ℕ) (i j : Fin 2) :
    target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j =
      target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix
        (outerFeatureMatrixEnvironmentTuple n r z) M
        (initializationOuterFeatureMatrix n r z) i j := by
  rw [← outerFeatureMatrixReassembly_environment_rows_eq z,
    directTaylorCompressionTargetGram_outerFeatureMatrixReassembly_eq_rowSum]
  rfl

/-- The literal raw-Gram random-mean event is exactly the already verified
complete-row centered event. -/
theorem initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent_eq_rawCentered
    (target : RealTrigPolynomial) (n r M : ℕ) (W ε : ℝ) :
    initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
      target n r M W ε =
      initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTailEvent
        target n r M W ε := by
  ext z
  simp only [initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent,
    initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTailEvent,
    finiteTwoGramEntryDeviationBadEvent, finiteTwoEntryBadEvent, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rw [target.directTaylorCompressionTargetGram_entry_eq_outerFeatureMatrixFiberRowSum
      z M i j] at hij
    have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := rfl
    simpa only [outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry,
      outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry,
      outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry,
      outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry, Function.comp_apply,
      outerFeatureMatrixFiberDirectTaylorGramEntryRowSum,
      outerFeatureMatrixFiberDirectTaylorRowSumMatrix, Pi.zero_apply, hzero, sub_zero] using hij
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rw [target.directTaylorCompressionTargetGram_entry_eq_outerFeatureMatrixFiberRowSum
      z M i j]
    have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := rfl
    simpa only [outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry,
      outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry,
      outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry,
      outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry, Function.comp_apply,
      outerFeatureMatrixFiberDirectTaylorGramEntryRowSum,
      outerFeatureMatrixFiberDirectTaylorRowSumMatrix, Pi.zero_apply, hzero, sub_zero] using hij

/-- The initialized literal raw direct-Taylor target Gram has the explicit
four-entry tail around its random truncated fiber mean. -/
theorem measureReal_initializationDirectTaylorCompressionTargetGramTruncatedMeanTail_le
    (target : RealTrigPolynomial) {n r M : ℕ} {W H ε : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent
        target n r M W ε) ≤
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
          (directTaylorEnvironmentSummandCap n r W H M
            target.centeredTargetL2BasisNormCap) ε := by
  rw [initializationDirectTaylorCompressionTargetGramTruncatedMeanTailEvent_eq_rawCentered]
  exact measureReal_initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredTail_le
    target hW hH hε

end RealTrigPolynomial

end

end MMNNTrain
