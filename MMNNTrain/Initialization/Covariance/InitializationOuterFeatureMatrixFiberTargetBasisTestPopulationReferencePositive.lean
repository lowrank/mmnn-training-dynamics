import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePSD

/-!
Strict positivity of the deterministic two-target reference from a positive
measure set of nonsingular fixed-environment mean Grams.  The remaining
analytic task is to construct such a set from a near-identity Fourier witness.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A positive-measure family of nonsingular fixed-environment target-test
mean Grams forces the deterministic reference to be positive definite. -/
theorem posDef_targetBasisTestPopulationReference_of_mean_det_pos
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E, 0 < Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j)) :
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r).PosDef := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable_entry (i j : Fin 2) :
      Integrable (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j) μ := by
    simpa only [μ] using integrable_targetBasisTestMean_underInitialization target i j
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (posSemidef_targetBasisTestPopulationReference hn target).isHermitian
  · intro x hx
    simp only [star_trivial]
    have hintegrable : Integrable (fun z ↦ dotProduct x
        (Matrix.mulVec
          (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
            (outerFeatureMatrixEnvironmentTuple n r z) i j) x)) μ := by
      change Integrable (fun z ↦ ∑ i, x i * ∑ j,
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j * x j) μ
      apply integrable_finsetSum Finset.univ
      intro i _
      exact (integrable_finsetSum Finset.univ fun j _ ↦
        (hintegrable_entry i j).mul_const (x j)).const_mul (x i)
    have hnonneg (z : InitializationCoordinate n r → ℝ) :
        0 ≤ dotProduct x
          (Matrix.mulVec
            (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
              (outerFeatureMatrixEnvironmentTuple n r z) i j) x) := by
      have hmean := posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestGramEntryMean
        z target
      exact hmean.dotProduct_mulVec_nonneg x
    rw [dotProduct_mulVec_targetBasisTestPopulationReference_eq_integral_mean hn target x]
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hintegrable).mpr
      (by
        apply lt_of_lt_of_le hE
        apply measure_mono
        intro z hz
        rw [Function.mem_support]
        have hmean :=
          posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestGramEntryMean z target
        have hgram : Matrix.PosDef (fun i j ↦
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
              (outerFeatureMatrixEnvironmentTuple n r z) i j) :=
          hmean.posDef_iff_det_ne_zero.mpr (ne_of_gt (hdet z hz))
        exact ne_of_gt (by
          simpa only [star_trivial] using hgram.dotProduct_mulVec_pos hx))

/-- The preceding positive-measure fixed-mean witness gives a strictly
positive deterministic reference determinant. -/
theorem det_targetBasisTestPopulationReference_pos_of_mean_det_pos
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E, 0 < Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j)) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det :=
  (posDef_targetBasisTestPopulationReference_of_mean_det_pos hn target E hE hdet).det_pos

end RealTrigPolynomial

end

end MMNNTrain
