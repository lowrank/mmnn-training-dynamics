import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorGaussianChordKernelFiveTestAction

/-!
# The averaged population cosine image and its deterministic reference

All initialized outer rows have the same frozen Gaussian-chord population
operator.  Hence their width-normalized population-image average is exactly
the explicit frozen kernel action, which is strongly close to the finite
deterministic reference action on the established kernel event.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The width-normalized average of the rowwise population images is the
single explicit frozen Gaussian-chord action. -/
theorem average_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage_fiveTest_eq
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) :
    (n : ℝ)⁻¹ • ∑ k,
        outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
          (trigonometricFiveTestL2 i) =
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2 M e i := by
  have hrow (k : Fin n) :
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
          (trigonometricFiveTestL2 i) =
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2 M e i := by
    rw [← outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator_apply]
    exact
      (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2_eq_covarianceOperator
        M e k i).symm
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul]

/-- A uniform frozen/reference kernel bound controls the averaged population
image in strong `L²` norm. -/
theorem norm_average_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage_fiveTest_sub_reference_le_of_uniform
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    ‖(n : ℝ)⁻¹ • ∑ k,
          outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
            (trigonometricFiveTestL2 i) -
        initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ ≤
      2 * epsilon := by
  rw [average_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage_fiveTest_eq
    hn M e i]
  exact
    norm_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernelFiveTestActionL2_sub_reference_le_of_uniform
      M e i hepsilon happrox

end

end MMNNTrain
