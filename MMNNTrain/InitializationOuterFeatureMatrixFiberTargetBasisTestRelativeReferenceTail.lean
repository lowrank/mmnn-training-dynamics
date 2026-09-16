import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceTail

/-!
The rank-calibrated relative Gaussian-chord concentration estimate for the
bounded two-target test Gram.  This replaces the high-charge absolute-kernel
route while retaining the same deterministic Gaussian-chord population
reference and the same complete-row Hoeffding fluctuation bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The relative-band compactified chord tail controls the random exact
target-test fiber mean around its deterministic population reference. -/
theorem measureReal_targetBasisTestMeanReferenceBadEvent_le_relativeBand
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (delta eta tau rho : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau) ≤ rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent target n r rho) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  have hdeviation : 0 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    have hnReal : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestMeanReferenceBadEvent
          target n r rho) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N
              (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
                n delta eta) tau) :=
      measureReal_mono
        (targetBasisTestMeanReferenceBadEvent_subset_chordReferenceTail
          hn target hdeviation htau hbudget)
        (measure_ne_top _ _)
    _ ≤ _ :=
      relativeBandReferenceTail_compactified_measureReal_le_of_profileRadiusEnvelope
        k hn hr hN delta eta tau hdelta hdelta_lt_one hdelta_rank heta htau

/-- The initialized bounded target-test Gram has the same unconditional
four-entry tail around its deterministic reference with a rank-decaying
relative-band mean charge. -/
theorem measureReal_targetBasisTestPopulationReferenceBadEvent_le_relativeBand
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (delta eta tau epsilon rho : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau) ≤ rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target n r (epsilon + rho)) ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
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
    _ ≤ _ := by
      apply add_le_add
      · exact measureReal_initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTail_le
          target hepsilon
      · exact measureReal_targetBasisTestMeanReferenceBadEvent_le_relativeBand
          k hn hr hN target delta eta tau rho hdelta hdelta_lt_one hdelta_rank heta htau
            hbudget

end RealTrigPolynomial

end

end MMNNTrain
