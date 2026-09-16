import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestGlobalTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference

/-!
Reference tails for the bounded actual target-test Gram.  The compactified
Gaussian-chord tail controls its random exact fiber mean, while the existing
global Hoeffding estimate controls complete-row fluctuation around that mean.
The result is an unconditional tail around a deterministic population matrix;
it does not prove that this matrix has a positive determinant.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The random exact target-test fiber-mean matrix exits an entrywise ball
around its deterministic Gaussian-chord population reference. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent
    (target : RealTrigPolynomial) (n r : ℕ) (rho : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteTwoGramEntryDeviationBadEvent
    (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix
      (outerFeatureMatrixEnvironmentTuple n r z))
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) rho

/-- The initialized complete-row actual target-test Gram exits an entrywise
ball around its deterministic Gaussian-chord population reference. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
    (target : RealTrigPolynomial) (n r : ℕ) (rho : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteTwoGramEntryDeviationBadEvent
    (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
      (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z))
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) rho

/-- Avoiding the compactified chord-reference tail controls all four random
target-test fiber means by the squared representative envelope. -/
theorem targetBasisTestMeanReferenceBadEvent_subset_chordReferenceTail
    {n r N : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {deviation tau rho : ℝ} (hdeviation : 0 ≤ deviation)
    (htau : 0 ≤ tau)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau) ≤ rho) :
    initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent target n r rho ⊆
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau := by
  have hmesh : 0 ≤ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      n r N tau := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    positivity
  have herror : 0 ≤ deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau :=
    add_nonneg hdeviation hmesh
  intro z hz
  simp only [initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent,
    finiteTwoGramEntryDeviationBadEvent, finiteTwoEntryBadEvent, Set.mem_iUnion,
    Set.mem_ofPred_eq] at hz
  rcases hz with ⟨i, j, hfar⟩
  by_contra htail
  have happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau := by
    intro x hx y hy
    apply le_of_not_gt
    intro hfarKernel
    apply htail
    exact ⟨x, hx, y, hy, hfarKernel⟩
  have hmean :
      |target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j -
        initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
        (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau) * target.centeredTargetL2BasisRepresentativeEnvelope *
            target.centeredTargetL2BasisRepresentativeEnvelope := by
    exact abs_outerFeatureMatrixFiberTargetBasisTestMean_sub_gaussianChordReference_le
      hn (outerFeatureMatrixEnvironmentTuple n r z) target i j herror happrox
  have hbound :
      |target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j -
        initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target n r i j| ≤ rho := by
    calc
      |target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j -
        initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) * target.centeredTargetL2BasisRepresentativeEnvelope *
              target.centeredTargetL2BasisRepresentativeEnvelope := hmean
      _ = target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) := by ring
      _ ≤ rho := hbudget
  exact (not_lt_of_ge hbound) hfar

/-- The compactified chord-reference probability ledger controls the random
exact target-test fiber mean around its deterministic population reference. -/
theorem measureReal_targetBasisTestMeanReferenceBadEvent_le
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (profileEpsilon deviation tau rho : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau) ≤ rho) (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent target n r rho) ≤
      ∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon deviation +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent target n r rho) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) :=
      measureReal_mono
        (targetBasisTestMeanReferenceBadEvent_subset_chordReferenceTail
          hn target hdeviation htau hbudget)
        (measure_ne_top _ _)
    _ ≤ ∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) :=
      referenceAbsTail_compactified_measureReal_le
        k hn hr hN profileEpsilon deviation tau hprofileEpsilon hdeviation
        hdeviation_lt_reference htau

/-- A raw actual target-test deviation from its deterministic reference is
contained in either a row-concentration failure or a fiber-mean reference
failure. -/
theorem initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent_subset
    (target : RealTrigPolynomial) {n r : ℕ} (epsilon rho : ℝ) :
    initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
      target n r (epsilon + rho) ⊆
      initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent target n r epsilon ∪
        initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent
          target n r rho := by
  intro z hz
  by_cases hmean : z ∈
      initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent target n r rho
  · exact Or.inr hmean
  · left
    have hmeanbound :=
      (not_mem_finiteTwoGramEntryDeviationBadEvent_iff
        (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix
          (outerFeatureMatrixEnvironmentTuple n r z))
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
        rho z).mp
        hmean
    simp only [initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent,
      finiteTwoGramEntryDeviationBadEvent, finiteTwoEntryBadEvent, Set.mem_iUnion,
      Set.mem_ofPred_eq] at hz
    rcases hz with ⟨i, j, hfar⟩
    have htriangle :
        |target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
            (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z) i j -
          initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
          |target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
              (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z) i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix
              (outerFeatureMatrixEnvironmentTuple n r z) i j| +
            |target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix
                (outerFeatureMatrixEnvironmentTuple n r z) i j -
              initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target n r i j| := by
      calc
        |target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
            (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z) i j -
          initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| =
          |(target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
              (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z) i j -
            target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix
              (outerFeatureMatrixEnvironmentTuple n r z) i j) +
            (target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix
                (outerFeatureMatrixEnvironmentTuple n r z) i j -
              initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target n r i j)| := by
            congr 1
            ring
        _ ≤ _ := abs_add_le _ _
    have hcenter : epsilon <
        |target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
            (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z) i j -
          target.outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix
            (outerFeatureMatrixEnvironmentTuple n r z) i j| := by
      linarith [hfar, htriangle, hmeanbound i j]
    simp only [initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent,
      finiteTwoGramEntryDeviationBadEvent, finiteTwoEntryBadEvent, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    refine ⟨i, j, ?_⟩
    have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := rfl
    simpa only [outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry,
      outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry,
      outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry,
      outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry, Function.comp_apply,
      outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum,
      outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix,
      outerFeatureMatrixFiberTargetBasisTestGramMeanMatrix, Pi.zero_apply, hzero, sub_zero]
      using hcenter

/-- The initialized bounded actual target-test Gram has an unconditional
four-entry tail around its deterministic Gaussian-chord population reference. -/
theorem measureReal_targetBasisTestPopulationReferenceBadEvent_le
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (profileEpsilon deviation tau epsilon rho : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau) ≤ rho) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target n r (epsilon + rho)) ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r (epsilon + rho)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent
              target n r epsilon ∪
            initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent
              target n r rho) :=
      measureReal_mono
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent_subset
          target epsilon rho)
        (measure_ne_top _ _)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent
            target n r epsilon) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent
            target n r rho) :=
      measureReal_union_le _ _
    _ ≤ 8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              n r x y profileEpsilon deviation +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
      apply add_le_add
      · exact measureReal_initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTail_le
          target hepsilon
      · exact measureReal_targetBasisTestMeanReferenceBadEvent_le
          k hn hr hN target profileEpsilon deviation tau rho hprofileEpsilon hdeviation
          hdeviation_lt_reference hbudget htau

end RealTrigPolynomial

end

end MMNNTrain
