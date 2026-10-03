import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImageTail
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveTests

/-!
# Simultaneous strong cosine-image concentration on the five test modes

This is the finite union needed by the kernel-adapted triple-product argument.
It keeps the common environment fixed and controls all five empirical cosine
images on the independent complete-row product fibre.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The five fixed source images simultaneously satisfy the strong empirical
cosine-covariance estimate outside a set of mass at most
`20 / (n * epsilon^2)`. -/
theorem measureReal_iUnion_norm_frozenHiddenTaylorConditionalCosineCovariance_fiveTest_sub_populationImageAverage_ge_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (⋃ i : Fin 5, {rows | ε ≤ ‖
        frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
            (trigonometricFiveTestL2 i) -
          (n : ℝ)⁻¹ • ∑ k,
            outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
              (trigonometricFiveTestL2 i)‖}) ≤
      20 / ((n : ℝ) * ε ^ 2) := by
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (⋃ i : Fin 5, {rows | ε ≤ ‖
          frozenHiddenTaylorConditionalCosineCovariance n r M
              (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
              (trigonometricFiveTestL2 i) -
            (n : ℝ)⁻¹ • ∑ k,
              outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
                (trigonometricFiveTestL2 i)‖}) ≤
      ∑ i : Fin 5, (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | ε ≤ ‖
          frozenHiddenTaylorConditionalCosineCovariance n r M
              (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
              (trigonometricFiveTestL2 i) -
            (n : ℝ)⁻¹ • ∑ k,
              outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
                (trigonometricFiveTestL2 i)‖} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin 5, 4 / ((n : ℝ) * ε ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hnorm : ‖trigonometricFiveTestL2 i‖ = 1 := by
        simpa [trigonometricFiveTests] using
          orthonormal_trigonometricFiveTests.norm_eq_one i
      simpa only [hnorm, one_pow, mul_one] using
        (measureReal_norm_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_ge_le
          (M := M) hn e (trigonometricFiveTestL2 i) hε)
    _ = 20 / ((n : ℝ) * ε ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
