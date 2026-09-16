import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceTail

/-!
The determinant lower-tail consequence of the rank-calibrated relative
Gaussian-chord reference estimate for the actual bounded target-test Gram.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The relative-band compactified reference charge bounds failure of the
target-test determinant lower threshold under a supplied reference margin. -/
theorem measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_relativeBand
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (delta eta tau epsilon rho d : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau) ≤ rho)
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
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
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
    _ ≤ _ :=
      measureReal_targetBasisTestPopulationReferenceBadEvent_le_relativeBand
        k hn hr hN target delta eta tau epsilon rho hdelta hdelta_lt_one hdelta_rank heta
          htau hepsilon hbudget

end RealTrigPolynomial

end

end MMNNTrain
