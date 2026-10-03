import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorReferenceWeightedSineCovarianceTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorSineBilinearMeanWeightedReferenceTriple

/-!
# Empirical middle covariance versus the finite reference operator

Outside the deterministic-test Hoeffding bad event, the empirical sine
covariance is close to its population mean.  The population kernel comparison
then transfers it to the finite reference operator.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Empirical weighted sine covariance differs from the deterministic finite
reference-operator form by the sum of its Hoeffding and kernel errors. -/
theorem abs_inner_frozenHiddenTaylorConditionalSineCovariance_referenceWeighted_sub_referenceOperator_le
    {n r : ℕ} (hn : n ≠ 0) (M t : ℕ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    {sineEpsilon kernelError : ℝ} (hkernelError : 0 ≤ kernelError)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∉ initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent
      n r M t v sineEpsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y| ≤
          kernelError)
    (i j : Fin 5) :
    |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j) -
        inner ℝ
          (initializationGaussianChordReferenceKernelOperator t t
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j)| ≤
      sineEpsilon + kernelError := by
  let mean := outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
    (outerFeatureMatrixEnvironmentTuple n r z)
    (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)
    (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j)
  calc
    _ ≤ |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j) - mean| +
        |mean - inner ℝ
          (initializationGaussianChordReferenceKernelOperator t t
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j)| :=
      abs_sub_le _ mean _
    _ ≤ sineEpsilon + kernelError := add_le_add
      (abs_inner_frozenHiddenTaylorConditionalSineCovariance_referenceWeighted_sub_fibreMean_lt_of_not_mem
        M t v sineEpsilon hgood i j).le
      (abs_frozenHiddenTaylorSineBilinearMean_weightedReference_sub_referenceOperator_le
        hn M (outerFeatureMatrixEnvironmentTuple n r z) t v hv i j hkernelError happrox)

end

end MMNNTrain
