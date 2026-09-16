import MMNNTrain.DirectTaylorGramDeterminantStabilityCandidate
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceTail

/-!
The deterministic-reference determinant bridge for the bounded actual
two-target Gram.  This uses the compiled entrywise reference tail and the
standard finite `2 x 2` stability estimate.  A positive deterministic
reference determinant is deliberately retained as an explicit analytic input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The entrywise error term in the standard real `2 x 2` determinant bound. -/
def finiteTwoDeterminantEntrywiseLoss (A : Matrix (Fin 2) (Fin 2) ℝ) (epsilon : ℝ) : ℝ :=
  |A 0 0| * epsilon + |A 1 1| * epsilon + epsilon * epsilon +
    |A 0 1| * epsilon + |A 1 0| * epsilon + epsilon * epsilon

/-- The initialized actual target-test Gram satisfies a determinant lower
threshold. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
    (target : RealTrigPolynomial) (n r : ℕ) (delta : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | delta ≤ (target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
    (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)).det}

/-- Four entrywise bounds around the deterministic target-test reference
imply the standard explicit determinant lower bound. -/
theorem mem_targetBasisTestReferenceDetLowerEvent_of_not_mem
    (target : RealTrigPolynomial) {n r : ℕ} {d epsilon : ℝ}
    (hdet : d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r).det) (z : InitializationCoordinate n r → ℝ)
    (hgood : z ∉ initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
      target n r epsilon) :
    z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
      (d - finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
        epsilon) := by
  have hentry :=
    (not_mem_finiteTwoGramEntryDeviationBadEvent_iff
      (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z))
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
      epsilon z).mp hgood
  change _ ≤ (target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
    (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)).det
  exact Matrix.det_lower_of_entrywise_abs_sub_le
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
    (target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
      (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z))
    hdet (hentry 0 0) (hentry 0 1) (hentry 1 0) (hentry 1 1)

/-- Failure of the determinant lower threshold is covered by the already
bounded four-entry deterministic-reference tail. -/
theorem targetBasisTestReferenceDetLowerEvent_compl_subset
    (target : RealTrigPolynomial) {n r : ℕ} {d epsilon : ℝ}
    (hdet : d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r).det) :
    (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
      (d - finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
        epsilon))ᶜ ⊆
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target n r epsilon := by
  intro z hz
  by_contra hgood
  exact hz
    (mem_targetBasisTestReferenceDetLowerEvent_of_not_mem target hdet z hgood)

/-- The compactified reference and complete-row charges bound failure of the
determinant lower threshold whenever the deterministic reference has the
supplied determinant lower bound. -/
theorem measureReal_targetBasisTestReferenceDetLowerEvent_compl_le
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (profileEpsilon deviation tau epsilon rho d : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau) ≤ rho) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hdet : d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
        (d - finiteTwoDeterminantEntrywiseLoss
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
          (epsilon + rho)))ᶜ ≤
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
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
          (d - finiteTwoDeterminantEntrywiseLoss
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
            (epsilon + rho)))ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r (epsilon + rho)) :=
      measureReal_mono
        (targetBasisTestReferenceDetLowerEvent_compl_subset target hdet)
        (measure_ne_top _ _)
    _ ≤ 8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              n r x y profileEpsilon deviation +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) :=
      measureReal_targetBasisTestPopulationReferenceBadEvent_le
        k hn hr hN target profileEpsilon deviation tau epsilon rho hprofileEpsilon hdeviation
        hdeviation_lt_reference hbudget htau hepsilon

end RealTrigPolynomial

end

end MMNNTrain
