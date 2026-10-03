import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestMeanPSD
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference

/-!
Positive semidefiniteness of the deterministic bounded target-test reference.
It is the initialization-law average of exact fiber Gram means.  Thus a
remaining nonzero determinant witness is automatically a positive margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Every entry of the random exact fiber mean is integrable under the full
initialization law. -/
theorem integrable_targetBasisTestMean_underInitialization
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Integrable (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
      (outerFeatureMatrixEnvironmentTuple n r z) i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (Fin n → ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberRowMeasure n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let B : ℝ := ∑ _k : Fin n,
    (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
      (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure ν := by
    dsimp only [ν]
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hE : Measurable E := by
    dsimp only [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  have hmeas : Measurable (fun z ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean (E z) i j) :=
    (measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryMean target i j).comp hE
  have hbound (z : InitializationCoordinate n r → ℝ) :
      |target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean (E z) i j| ≤ B := by
    change |∫ rows,
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum (E z) rows i j ∂ν| ≤ B
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ rows,
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum (E z) rows i j ∂ν‖ ≤
          ∫ _rows, B ∂ν := by
            apply norm_integral_le_of_norm_le (integrable_const B)
            filter_upwards with rows
            rw [Real.norm_eq_abs]
            exact target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum_le_envelope
              (E z) rows i j
      _ = B := by simp
  refine Integrable.of_bound hmeas.aestronglyMeasurable B ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact hbound z

/-- The deterministic reference is the entrywise initialization-law average
of the exact fiber-mean matrix. -/
private theorem populationReference_eq_integral_meanMatrix
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) :
    initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r =
      fun i j ↦ ∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  ext i j
  exact populationReference_apply_eq_integral_mean hn target i j

/-- The quadratic form of the deterministic target reference is the
initialization-law integral of the fixed-environment mean quadratic form. -/
theorem dotProduct_mulVec_targetBasisTestPopulationReference_eq_integral_mean
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x : Fin 2 → ℝ) :
    dotProduct x (Matrix.mulVec
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) x) =
      ∫ z, dotProduct x (Matrix.mulVec
        (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j) x)
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable (i j : Fin 2) :
      Integrable (fun z ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j) μ := by
    simpa only [μ] using integrable_targetBasisTestMean_underInitialization target i j
  rw [populationReference_eq_integral_meanMatrix hn target]
  change (∑ i, x i * ∑ j,
      (∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j ∂μ) * x j) = _
  calc
    ∑ i, x i * ∑ j,
        (∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j ∂μ) * x j =
        ∑ i, ∑ j, x i *
          ((∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
            (outerFeatureMatrixEnvironmentTuple n r z) i j ∂μ) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ z, x i *
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j * x j ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ z, ∑ i, ∑ j, x i *
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j * x j ∂μ := by
      symm
      calc
        ∫ z, ∑ i, ∑ j, x i *
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
              (outerFeatureMatrixEnvironmentTuple n r z) i j * x j ∂μ =
            ∑ i, ∫ z, ∑ j, x i *
              target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
                (outerFeatureMatrixEnvironmentTuple n r z) i j * x j ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ z, x i *
            target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
              (outerFeatureMatrixEnvironmentTuple n r z) i j * x j ∂μ := by
          apply Finset.sum_congr rfl
          intro i _
          exact integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)
    _ = ∫ z, dotProduct x (Matrix.mulVec
        (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
          (outerFeatureMatrixEnvironmentTuple n r z) i j) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The deterministic bounded target-test reference is positive semidefinite. -/
theorem posSemidef_targetBasisTestPopulationReference
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) :
    Matrix.PosSemidef
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [populationReference_eq_integral_meanMatrix hn target]
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    apply integral_congr_ae
    filter_upwards with z
    have hmean := posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestGramEntryMean
      z target
    simpa only [star_trivial] using hmean.isHermitian.apply i j
  · intro x
    simp only [star_trivial]
    rw [dotProduct_mulVec_targetBasisTestPopulationReference_eq_integral_mean hn target x]
    apply integral_nonneg
    intro z
    have hmean := posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestGramEntryMean
      z target
    exact hmean.dotProduct_mulVec_nonneg x

/-- For the deterministic target-test reference, nonsingularity is equivalent
to positive definiteness. -/
theorem posDef_targetBasisTestPopulationReference_iff_det_ne_zero
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) :
    Matrix.PosDef
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) ↔
      Matrix.det
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) ≠ 0 :=
  Matrix.PosSemidef.posDef_iff_det_ne_zero
    (posSemidef_targetBasisTestPopulationReference hn target)

/-- A nonzero deterministic target-test reference determinant has positive
sign, with no separate sign hypothesis. -/
theorem det_targetBasisTestPopulationReference_pos_of_ne_zero
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (hdet : (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r).det ≠ 0) :
    0 < Matrix.det
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) := by
  exact lt_of_le_of_ne (posSemidef_targetBasisTestPopulationReference hn target).det_nonneg
    hdet.symm

end RealTrigPolynomial

end

end MMNNTrain
