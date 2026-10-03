import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImageFiveGlobalTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImageAverageReference
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceTail

/-!
# Strong empirical cosine images on the Gaussian-chord reference event

This combines the new Hilbert-valued sample-mean tail with the existing
factorial Taylor and compactified Gaussian-chord reference event.  It gives
the strong outer-image estimate used by the deterministic triple-operator
perturbation lemma.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The reference-kernel environment event with the simultaneous five-image
sample-mean failure removed. -/
def initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
    (n r N M : ℕ) (B A W H deviation tau epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r N B A W H deviation tau \ 
    initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent n r M epsilon

/-- On the joint event, every empirical cosine image of a trigonometric test
is strongly close to the finite deterministic Gaussian-chord reference
image. -/
theorem norm_frozenHiddenTaylorConditionalCosineCovariance_fiveTest_sub_referenceAction_le_of_mem
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (M : ℕ) (epsilon : ℝ) {deviation tau : ℝ}
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hgood : z ∈ initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
      n r N M B A W H deviation tau epsilon)
    (i : Fin 5) :
    ‖frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) -
        initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ ≤
      epsilon + 2 *
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau)) := by
  rcases hgood with ⟨hreference, hstrong⟩
  rcases hreference with ⟨hfactorial, htail⟩
  let e := outerFeatureMatrixEnvironmentTuple n r z
  let avg : Lp ℝ 2 normalizedIntervalMeasure :=
    (n : ℝ)⁻¹ • ∑ k,
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
        (trigonometricFiveTestL2 i)
  let E : ℝ := initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
    (deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau)
  have happrox : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ E := by
    exact
      abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_mem_and_not_mem_tail
        B A W H hcenter hfactorial M hsmall htail
  have hE : 0 ≤ E := by
    exact (abs_nonneg _).trans (happrox 0 (by norm_num) 0 (by norm_num))
  have hemp :
      ‖frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) - avg‖ ≤
        epsilon := by
    have hnot := hstrong
    simp only [initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent,
      Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact (hnot i).le
  have hpop :
      ‖avg - initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ ≤
        2 * E := by
    exact
      norm_average_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage_fiveTest_sub_reference_le_of_uniform
        hn M e i hE happrox
  calc
    ‖frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) -
        initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ =
      ‖(frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) - avg) +
        (avg - initializationGaussianChordReferenceKernelFiveTestActionL2 n r i)‖ := by
          congr 1
          abel
    _ ≤ ‖frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) - avg‖ +
          ‖avg - initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ :=
      norm_add_le _ _
    _ ≤ epsilon + 2 * E := add_le_add hemp hpop
    _ = epsilon + 2 *
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau)) := rfl

end

end MMNNTrain
