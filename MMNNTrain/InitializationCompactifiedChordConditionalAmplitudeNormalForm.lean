import MMNNTrain.InitializationCompactifiedChordConditionalAmplitudeEnergy
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalCoefficientNormalForm

/-!
The literal compactified-chord common coefficient energy in offset--interaction
normal form.
-/

namespace MMNNTrain

noncomputable section

/-- The common coefficient energy at a raw compactified chord is the exact
sum of squares of its standardized conditional offset--interaction polynomial. -/
theorem
    frozenCommonSectionEnergy_compactifiedChord_eq_sum_sq_normalForm
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {target : ℝ → ℝ} (htarget : Continuous target) (x y : ℝ) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) =
      ∑ k,
        (((Real.sqrt (n : ℝ))⁻¹ •
          EuclideanSpace.equiv (Fin n) ℝ
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) k *
          (frozenHiddenTaylorConditionalCoefficientOffset n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
              (nonAmplitudeEnvironmentTuple n r z)) k +
            ∑ l,
              ((Real.sqrt (n : ℝ))⁻¹ •
                EuclideanSpace.equiv (Fin n) ℝ
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) l *
                frozenHiddenTaylorConditionalCoefficientInteraction n r M
                  (nonAmplitudeEnvironmentTuple n r z)
                  (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
                    (nonAmplitudeEnvironmentTuple n r z)) l k)) ^ 2 := by
  have hsection : Continuous
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
        (nonAmplitudeEnvironmentTuple n r z)) := by
    unfold nonAmplitudeEnvironmentCompactifiedChordSection
    exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))
  rw [initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_compactifiedChord_eq
    hn z target x y]
  unfold frozenHiddenTaylorStandardizedConditionalCoefficientEnergy
    frozenHiddenTaylorStandardizedConditionalCoefficient
  apply Finset.sum_congr rfl
  intro k _
  rw [frozenHiddenTaylorConditionalCoefficient_eq_amplitude_mul_offset_add_interaction
    (nonAmplitudeEnvironmentTuple n r z)
    ((Real.sqrt (n : ℝ))⁻¹ •
      EuclideanSpace.equiv (Fin n) ℝ
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    M htarget hsection]

end

end MMNNTrain
