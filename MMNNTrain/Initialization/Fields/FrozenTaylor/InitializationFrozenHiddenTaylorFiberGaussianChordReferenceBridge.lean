import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveMean

/-!
Deterministic transfer from a frozen-Taylor chord-kernel comparison to the
established Gaussian-chord reference matrix.

The analytic comparison hypothesis is intentionally explicit.  This file
proves its finite five-test consequence but does not assert that the required
uniform comparison holds on a high-probability common-environment event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A uniform frozen-Taylor kernel comparison controls every sine fibre mean
entry against the normalized established Gaussian-chord reference matrix. -/
theorem abs_frozenHiddenTaylorSineBilinearMean_sub_normalizedReference_le
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e
        (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) -
        (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
      4 * epsilon := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hreference :
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j =
        ∫ x, ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
    rw [fiberFivePopulationReference_apply_eq_gaussianChordReferenceKernel hn i j]
    field_simp
    exact integral_prod _
      (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted
        n r i j)
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_kernel hn M e i j,
    hreference]
  exact abs_trigonometricFiveKernel_doubleIntegral_sub_le_of_uniform
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r) i j
    (integrable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_weighted M e i j)
    (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted n r i j)
    hepsilon happrox

/-- The same uniform frozen-Taylor kernel comparison controls every cosine
fibre mean entry against the normalized established reference matrix. -/
theorem abs_frozenHiddenTaylorCosineBilinearMean_sub_normalizedReference_le
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M e
        (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) -
        (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
      4 * epsilon := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hreference :
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j =
        ∫ x, ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
    rw [fiberFivePopulationReference_apply_eq_gaussianChordReferenceKernel hn i j]
    field_simp
    exact integral_prod _
      (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted
        n r i j)
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean_eq_kernel hn M e i j,
    hreference]
  exact abs_trigonometricFiveKernel_doubleIntegral_sub_le_of_uniform
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r) i j
    (integrable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_weighted M e i j)
    (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted n r i j)
    hepsilon happrox

end

end MMNNTrain
