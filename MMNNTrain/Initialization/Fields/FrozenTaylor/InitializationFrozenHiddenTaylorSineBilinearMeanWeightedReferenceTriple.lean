import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorWeightedReferenceKernelComparison
import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelOperatorBilinear

/-!
# Frozen sine population comparison with the finite triple reference

The arbitrary-`L2` population identity and the sharp bounded-kernel estimate
are combined with the finite reference operator identification.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The frozen sine population form on deterministic reference images differs
from the finite reference-operator form by at most the uniform kernel error. -/
theorem abs_frozenHiddenTaylorSineBilinearMean_weightedReference_sub_referenceOperator_le
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y| ≤ epsilon) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j) -
        inner ℝ
          (initializationGaussianChordReferenceKernelOperator t t
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j)| ≤ epsilon := by
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_kernel_l2 hn]
  rw [inner_initializationGaussianChordReferenceKernelOperator_eq_integral_kernel]
  exact abs_frozenHiddenTaylorKernelIntegral_weightedReference_sub_reference_le
    M e t v hv i j hepsilon happrox

/-- After the initialized-amplitude factor, the preceding error is
`epsilon / 3` from the exact finite triple-matrix entry. -/
theorem abs_third_frozenHiddenTaylorSineBilinearMean_weightedReference_sub_triple_le
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y| ≤ epsilon) :
    |(1 / 3 : ℝ) * outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j) -
        (1 / 3 : ℝ) * initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v i j| ≤
      epsilon / 3 := by
  rw [← third_inner_initializationGaussianChordReferenceKernelOperator_weightedFiveTest_eq]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have h :=
    abs_frozenHiddenTaylorSineBilinearMean_weightedReference_sub_referenceOperator_le
      hn M e t v hv i j hepsilon happrox
  nlinarith

end

end MMNNTrain
