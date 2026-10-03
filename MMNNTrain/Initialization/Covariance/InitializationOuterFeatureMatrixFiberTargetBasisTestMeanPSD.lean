import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestTruncation

/-!
Positive semidefiniteness of the fixed-environment bounded target-test mean.
This is a Gram identity; strict positivity remains a separate analytic task.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Each fixed complete-row bounded target-test Gram is positive semidefinite. -/
theorem posSemidef_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    Matrix.PosSemidef
      (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin n) := fun i ↦
    WithLp.toLp 2 fun k ↦
      (Real.sqrt (n : ℝ))⁻¹ * outerFeatureMatrixFiberRowTestCoefficient e k (rows k)
        (target.centeredTargetL2BasisRepresentative i)
  have heq :
      (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j) =
        Matrix.gram ℝ v := by
    ext i j
    unfold outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
      outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
    simp [v, Matrix.gram, PiLp.inner_apply, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq]
  exact Matrix.posSemidef_gram ℝ v

private theorem dotProduct_mulVec_outerFeatureMatrixFiberTargetBasisTestGramEntryMean_eq_integral
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (x : Fin 2 → ℝ) :
    dotProduct x (Matrix.mulVec
      (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) x) =
      ∫ rows, dotProduct x (Matrix.mulVec
        (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j) x)
          ∂outerFeatureMatrixFiberRowMeasure n r := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hintegrable (i j : Fin 2) :
      Integrable (fun rows ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j)
        (outerFeatureMatrixFiberRowMeasure n r) :=
    target.integrable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e i j
  change (∑ i, x i * ∑ j,
      (∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j
        ∂outerFeatureMatrixFiberRowMeasure n r) * x j) = _
  calc
    ∑ i, x i * ∑ j,
        (∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j
          ∂outerFeatureMatrixFiberRowMeasure n r) * x j =
        ∑ i, ∑ j, x i *
          ((∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j
            ∂outerFeatureMatrixFiberRowMeasure n r) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ rows,
        x i * target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j * x j
          ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ rows, ∑ i, ∑ j,
        x i * target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j * x j
          ∂outerFeatureMatrixFiberRowMeasure n r := by
      symm
      calc
        ∫ rows, ∑ i, ∑ j,
            x i * target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j * x j
              ∂outerFeatureMatrixFiberRowMeasure n r =
            ∑ i, ∫ rows, ∑ j,
              x i * target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j * x j
                ∂outerFeatureMatrixFiberRowMeasure n r :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ rows,
            x i * target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j * x j
              ∂outerFeatureMatrixFiberRowMeasure n r := by
          apply Finset.sum_congr rfl
          intro i _
          exact integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)
    _ = ∫ rows, dotProduct x (Matrix.mulVec
        (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j) x)
          ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply integral_congr_ae
      filter_upwards with rows
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The fixed-environment bounded target-test population matrix is positive
semidefinite.  Its strict positivity is an independent analytic question. -/
theorem posSemidef_outerFeatureMatrixFiberTargetBasisTestGramEntryMean
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) :
    Matrix.PosSemidef
      (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    unfold outerFeatureMatrixFiberTargetBasisTestGramEntryMean
      outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    apply integral_congr_ae
    filter_upwards with rows
    unfold outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro x
    simp only [star_trivial]
    rw [dotProduct_mulVec_outerFeatureMatrixFiberTargetBasisTestGramEntryMean_eq_integral
      e target x]
    apply integral_nonneg
    intro rows
    have hrow :=
      posSemidef_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e target rows
    exact hrow.dotProduct_mulVec_nonneg x

/-- The initialized bounded target-test population matrix inherits the
fixed-environment positive-semidefinite identity. -/
theorem posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestGramEntryMean
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : RealTrigPolynomial) :
    Matrix.PosSemidef (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j) :=
  posSemidef_outerFeatureMatrixFiberTargetBasisTestGramEntryMean
    (outerFeatureMatrixEnvironmentTuple n r z) target

/-- Nonvanishing of the fixed-environment target-test determinant is enough
for a qualitative strict population margin. -/
theorem outerFeatureMatrixFiberTargetBasisTestGramEntryMean_det_pos_of_ne_zero
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial)
    (hdet : Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) ≠ 0) :
    0 < Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) := by
  have hpos := posSemidef_outerFeatureMatrixFiberTargetBasisTestGramEntryMean e target
  have hposDef : Matrix.PosDef
      (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) :=
    hpos.posDef_iff_det_ne_zero.mpr hdet
  exact hposDef.det_pos

end RealTrigPolynomial

end

end MMNNTrain
