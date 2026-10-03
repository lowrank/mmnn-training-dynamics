import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReference

/-!
The deterministic source-integral bridge from a uniform Gaussian-chord error
to the five-mode fiber population reference.  It reuses the existing weighted
integral stability theorem and only identifies its comparison integral with
the named reference matrix.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A compactified source-square error from the deterministic Gaussian-chord
reference transfers to one fixed-fiber five-mode mean entry with the existing
`4 n` factor. -/
theorem abs_outerFeatureMatrixFiberFiveMean_sub_gaussianChordReference_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j -
      initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
      (n : ℝ) * 4 * epsilon := by
  have hreference :
      (n : ℝ) * ∫ x, ∫ y,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure =
      initializationOuterFeatureMatrixFiberFivePopulationReference n r i j := by
    let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
      rw [normalizedIntervalMeasure_univ]
      norm_num⟩
    calc
      (n : ℝ) * ∫ x, ∫ y,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
            trigonometricFiveTest i x * trigonometricFiveTest j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure =
        (n : ℝ) * ∫ p : ℝ × ℝ,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
            trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
          ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
            congr 1
            exact (integral_prod _
              (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted
                n r i j)).symm
      _ = initializationOuterFeatureMatrixFiberFivePopulationReference n r i j := by
        exact (fiberFivePopulationReference_apply_eq_gaussianChordReferenceKernel hn i j).symm
  rw [← hreference]
  exact abs_outerFeatureMatrixFiberFiveMean_sub_kernelIntegral_le_of_integrable
    hn e i j (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r)
    (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted n r i j)
    hepsilon happrox

/-- The same compactified source-square reference error controls all 25
fixed-fiber five-mode entries with the common `4 n` deterministic bound. -/
theorem outerFeatureMatrixFiberFiveMean_entrywise_gaussianChordReference_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    ∀ i j : Fin 5,
      |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j -
        initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
        (n : ℝ) * 4 * epsilon := by
  intro i j
  exact abs_outerFeatureMatrixFiberFiveMean_sub_gaussianChordReference_le
    hn e i j hepsilon happrox

end

end MMNNTrain
