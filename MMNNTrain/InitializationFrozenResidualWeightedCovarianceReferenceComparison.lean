import MMNNTrain.InitializationFrozenResidualWeightedCovarianceGoodEnvironment
import MMNNTrain.InitializationFrozenHiddenTaylorFiberGaussianChordWeightedFiveMean

/-!
Combine centered finite-row covariance concentration with the weighted
common-environment fibre-mean comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Raw-initialization form of the weighted covariance comparison.  This is
the form used when bounding the complement of a determinant event under the
unconditional initialization law. -/
theorem abs_frozenHiddenTaylorConditionalSineCovariance_weighted_sub_reference_le_of_mem
    {n r M : ℕ} (hn : n ≠ 0)
    (w : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hw : ‖w‖ ≤ 1)
    {centeredError kernelError : ℝ} (hkernelError : 0 ≤ kernelError)
    {z : InitializationCoordinate n r → ℝ}
    (hcentered : z ∈
      initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
        (fun i ↦ weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) i) centeredError)
    (hkernel : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        kernelError)
    (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (weightedTrigonometricFiveTestL2
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w) i))
        (weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) j) -
      initializationGaussianChordReferenceWeightedFiveTestMatrix n r w i j| ≤
      centeredError + 4 * kernelError := by
  let tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    weightedTrigonometricFiveTestL2
      (uniformSineFeatureCompactDensityExtension w)
      (continuous_uniformSineFeatureCompactDensityExtension w) k
  change z ∈
    initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
      tests centeredError at hcentered
  change |inner ℝ
      (frozenHiddenTaylorConditionalSineCovariance n r M
        (nonAmplitudeEnvironmentTuple n r z) (tests i)) (tests j) -
      initializationGaussianChordReferenceWeightedFiveTestMatrix n r w i j| ≤
    centeredError + 4 * kernelError
  calc
    _ ≤ |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (tests i)) (tests j) -
        outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
          (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j)| +
      |outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
          (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j) -
        initializationGaussianChordReferenceWeightedFiveTestMatrix n r w i j| :=
      abs_sub_le _ _ _
    _ ≤ centeredError + 4 * kernelError := add_le_add
      (abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
        (n := n) (r := r) M tests centeredError hcentered i j).le
      (abs_frozenHiddenTaylorSineWeightedBilinearMean_sub_reference_le
        (n := n) (r := r) hn M (outerFeatureMatrixEnvironmentTuple n r z)
        w hw i j hkernelError hkernel)

/-- On the centered covariance event, a common-environment kernel error gives
an entrywise comparison between the literal conditional sine covariance and
the finite weighted Gaussian-chord reference. -/
theorem abs_frozenHiddenTaylorConditionalSineCovariance_weighted_sub_reference_le
    {n r M : ℕ} (hn : n ≠ 0)
    (w : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hw : ‖w‖ ≤ 1)
    {centeredError kernelError : ℝ} (hkernelError : 0 ≤ kernelError)
    {e : NonAmplitudeEnvironment n r}
    (hcentered : e ∈
      frozenResidualWeightedCovarianceGoodEnvironment n r M w centeredError)
    (hkernel : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e 0)) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        kernelError)
    (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M e
          (weightedTrigonometricFiveTestL2
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w) i))
        (weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) j) -
      initializationGaussianChordReferenceWeightedFiveTestMatrix n r w i j| ≤
      centeredError + 4 * kernelError := by
  let mean := outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
    (outerFeatureMatrixEnvironmentTuple n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e 0))
    (weightedTrigonometricFiveTestL2
      (uniformSineFeatureCompactDensityExtension w)
      (continuous_uniformSineFeatureCompactDensityExtension w) i)
    (weightedTrigonometricFiveTestL2
      (uniformSineFeatureCompactDensityExtension w)
      (continuous_uniformSineFeatureCompactDensityExtension w) j)
  have hcenter :
      |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M e
            (weightedTrigonometricFiveTestL2
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w) i))
          (weightedTrigonometricFiveTestL2
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w) j) - mean| ≤
        centeredError :=
    (abs_frozenHiddenTaylorConditionalSineCovariance_weighted_sub_fiberMean_lt_of_mem
      w centeredError hcentered i j).le
  have hmean :
      |mean - initializationGaussianChordReferenceWeightedFiveTestMatrix n r w i j| ≤
        4 * kernelError := by
    exact abs_frozenHiddenTaylorSineWeightedBilinearMean_sub_reference_le
      hn M
      (outerFeatureMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentAmplitudeLift n r e 0))
      w hw i j hkernelError hkernel
  exact (abs_sub_le _ mean _).trans (add_le_add hcenter hmean)

end

end MMNNTrain
