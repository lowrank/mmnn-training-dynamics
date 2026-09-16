import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePositive
import
  MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestRelativeReferenceDeterminantTail

/-!
The relative determinant tail with its deterministic floor supplied by a
positive-measure fixed-mean witness, rather than by a separate margin premise.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A positive deterministic reference determinant supplies half of itself as
the floor in the relative Gaussian-chord determinant tail. -/
theorem measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_of_reference_det_pos
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (delta eta tau epsilon rho : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau) ≤ rho)
    (hdet_pos : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det /
          2 -
          finiteTwoDeterminantEntrywiseLoss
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
  have hdet_floor :
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det /
          2 ≤
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target n r).det := by
    linarith
  exact measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_relativeBand
    k hn hr hN target delta eta tau epsilon rho
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det / 2)
      hdelta hdelta_lt_one hdelta_rank heta htau hepsilon hbudget hdet_floor

/-- A positive-measure family of nonsingular fixed target-test means supplies
half the deterministic reference determinant as the floor in the relative
Gaussian-chord determinant tail. -/
theorem measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_of_mean_det_pos
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (target : RealTrigPolynomial) (delta eta tau epsilon rho : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau) ≤ rho)
    (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) E)
    (hmean_det : ∀ z ∈ E, 0 < Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det /
          2 -
          finiteTwoDeterminantEntrywiseLoss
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
  have hdet_pos : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det :=
    det_targetBasisTestPopulationReference_pos_of_mean_det_pos
      hn target E hE hmean_det
  have hdet_floor :
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det /
          2 ≤
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target n r).det := by
    linarith
  exact measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_relativeBand
    k hn hr hN target delta eta tau epsilon rho
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det / 2)
      hdelta hdelta_lt_one hdelta_rank heta htau hepsilon hbudget hdet_floor

end RealTrigPolynomial

end

end MMNNTrain
