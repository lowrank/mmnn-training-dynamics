import MMNNTrain.ConditionalKernelTailIntegration
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestConditionalLaw

/-!
The global initialization tail for the bounded actual target-basis test Gram.
It integrates the exact complete-row conditional law over every environment,
so unlike a Taylor-truncated statistic it pays no environment-complement
charge.  The center remains the random exact fiber-mean matrix.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The initialized bounded actual target-test Gram centered entrywise by its
exact random fiber mean exits an `epsilon` box. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent
    (target : RealTrigPolynomial) (n r : ℕ) (epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteTwoGramEntryDeviationBadEvent
    (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
      (outerFeatureMatrixEnvironmentTuple n r z, initializationOuterFeatureMatrix n r z))
    0 epsilon

/-- The initialized bounded actual target-test Gram has a global four-entry
Hoeffding tail around its exact random fiber mean.  This does not compare that
mean to a deterministic positive reference or to the direct-Taylor Gram. -/
theorem measureReal_initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTail_le
    (target : RealTrigPolynomial) {n r : ℕ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent target n r epsilon) ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) := outerFeatureMatrixEnvironmentTuple n r
  let Y : (InitializationCoordinate n r → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
      (X z, initializationOuterFeatureMatrix n r z)
  let κ : Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (Matrix (Fin 2) (Fin 2) ℝ) :=
    initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel n r target
  let B : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    finiteTwoGramEntryDeviationBadEvent (fun A ↦ A) 0 epsilon
  let q : ℝ := 8 * Real.exp (-epsilon ^ 2 /
    (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
      (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
      (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)))
  let c : ℝ≥0∞ := ENNReal.ofReal q
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsMarkovKernel κ := by
    dsimp only [κ]
    exact initialization_outerFeatureMatrixFiberTargetBasisTestCenteredMatrix_isMarkovKernel
      n r target
  let _ : IsSFiniteKernel κ := by infer_instance
  have hB : MeasurableSet B := by
    dsimp only [B]
    apply measurableSet_finiteTwoGramEntryDeviationBadEvent
    intro i j
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hqnonneg : 0 ≤ q := by
    dsimp only [q]
    positivity
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcReal : c.toReal = q := by
    simp only [c, ENNReal.toReal_ofReal hqnonneg]
  have hkernel : ∀ e, κ e B ≤ c := by
    intro e
    have hF : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry (e, rows)) :=
      (measurable_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry target).comp
        (measurable_const.prodMk measurable_id)
    have htail : (κ e).real B ≤ q := by
      rw [initialization_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixKernel_apply
        n r target e]
      change ((outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
          (e, rows)) B).toReal ≤ q
      rw [Measure.map_apply hF hB]
      have hbad :
          (fun rows ↦ target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
            (e, rows)) ⁻¹' B =
            finiteTwoGramEntryDeviationBadEvent
              (target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix e)
              (target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix e) epsilon := by
        ext rows
        simp only [Set.mem_preimage, B, finiteTwoGramEntryDeviationBadEvent,
          finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨i, j, hij⟩ <;> refine ⟨i, j, ?_⟩
        all_goals
          have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := rfl
          simpa only [outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry,
            outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry,
            outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry,
            outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry, Function.comp_apply,
            outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum,
            outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix,
            outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix, Pi.zero_apply, hzero, sub_zero]
            using hij
      rw [hbad]
      exact measureReal_outerFeatureMatrixFiberTargetBasisTest_fourEntryTail_le e target hepsilon
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mp
    rw [hcReal]
    exact htail
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_outerFeatureMatrixFiberTargetBasisTestCenteredMatrix_hasCondDistrib n r target
  let _ : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map hcond.aemeasurable_fst
  have hpreimage : μ (Y ⁻¹' B) ≤ c := by
    calc
      μ (Y ⁻¹' B) = μ {z | X z ∈ (Set.univ : Set _) ∧ Y z ∈ B} := by
        congr 1
        ext z
        simp
      _ ≤ c * μ.map X Set.univ :=
        HasCondDistrib.measure_inter_preimage_le_mul_of_forall hcond MeasurableSet.univ hB hkernel
      _ = c := by simp
  have hactual :
      initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent target n r epsilon =
        Y ⁻¹' B := by
    ext z
    simp only [initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent, Y, X, B,
      Set.mem_preimage, finiteTwoGramEntryDeviationBadEvent, finiteTwoEntryBadEvent,
      Set.mem_iUnion, Set.mem_ofPred_eq]
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent target n r epsilon) =
        μ.real (Y ⁻¹' B) := by rw [hactual]
    _ = (μ (Y ⁻¹' B)).toReal := rfl
    _ ≤ c.toReal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mpr hpreimage
    _ = q := hcReal

end RealTrigPolynomial

end

end MMNNTrain
