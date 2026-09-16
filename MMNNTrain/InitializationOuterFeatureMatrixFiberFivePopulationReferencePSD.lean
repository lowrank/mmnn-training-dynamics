import MMNNTrain.InitializationOuterFeatureMatrixFiberFiveMeanPSD
import MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferenceHermitian

/-!
Positive semidefiniteness of the unconditional complete-row population
reference.

This transfers the pointwise positive-semidefinite fiber means through their
unconditional expectation.  It does not establish a strictly positive
eigenvalue or a finite-covariance convergence tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem integrable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) :
    Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let ν := outerFeatureMatrixFiberRowMeasure n r
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure ν := by
    dsimp [ν]
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum p.1 p.2 i j
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _
      (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r))
  have hf : Integrable f ((μ.map E).prod ν) := by
    simpa only [f, μ, E, ν] using
      integrable_uncurry_outerFeatureMatrixFiberFiveNormalizedRowSum (n := n) (r := r) hn i j
  have hleft : Integrable (fun e ↦ ∫ rows, f (e, rows) ∂ν) (μ.map E) :=
    hf.integral_prod_left
  simpa only [Function.comp_def, f, μ, E, ν,
    initializationOuterFeatureMatrixFiberFiveMeanMatrix,
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean] using hleft.comp_measurable hE

private theorem dotProduct_mulVec_populationReference_eq_integral
    {n r : ℕ} (hn : n ≠ 0) (x : Fin 5 → ℝ) :
    dotProduct x (Matrix.mulVec
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r) x) =
      ∫ z, dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x)
          ∂(initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable (i j : Fin 5) :
      Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j)
        μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply hn i j
  change (∑ i, x i * ∑ j,
      (∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
        ∂μ) * x j) = _
  calc
    ∑ i, x i * ∑ j,
        (∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
          ∂μ) * x j =
        ∑ i, ∑ j, x i *
          ((∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
            ∂μ) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ z,
        x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
          ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ z, ∑ i, ∑ j,
        x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
          ∂μ := by
      symm
      calc
        ∫ z, ∑ i, ∑ j,
            x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
              ∂μ =
            ∑ i, ∫ z, ∑ j,
              x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
                ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ z,
            x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
              ∂μ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)]
    _ = ∫ z, dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x)
          ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The canonical unconditional complete-row population reference is positive
semidefinite. -/
theorem posSemidef_initializationOuterFeatureMatrixFiberFivePopulationReference
    {n r : ℕ} (hn : n ≠ 0) :
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact initializationOuterFeatureMatrixFiberFivePopulationReference_isHermitian hn
  · intro x
    simp only [star_trivial]
    rw [dotProduct_mulVec_populationReference_eq_integral hn x]
    apply integral_nonneg
    intro z
    have hmean := posSemidef_initializationOuterFeatureMatrixFiberFiveMeanMatrix hn z
    exact hmean.dotProduct_mulVec_nonneg x

end

end MMNNTrain
