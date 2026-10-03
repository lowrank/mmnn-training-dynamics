import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeEnergy
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCoefficientNormalForm

/-!
The literal compactified-chord common coefficient energy in offset--interaction
normal form.
-/

namespace MMNNTrain

noncomputable section

/-- On a fixed non-amplitude fibre, the literal compactified coefficient
energy is the explicit offset--interaction polynomial in the exposed
amplitudes.  This is the exact random variable whose lower tail remains to
be proved; no Gaussian-chaos estimate is used here. -/
theorem compactifiedChordConditionalCoefficientEnergy_eq_sum_sq_normalForm
    {n r M : ℕ} (target : RealTrigPolynomial) (x y : ℝ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    compactifiedChordConditionalCoefficientEnergy n r M target x y e xi =
      ∑ k,
        (physicalInitialAmplitudeOfEuclidean xi k *
          (frozenHiddenTaylorConditionalCoefficientOffset n r M e target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k +
            ∑ l, physicalInitialAmplitudeOfEuclidean xi l *
              frozenHiddenTaylorConditionalCoefficientInteraction n r M e
                (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) l k)) ^ 2 := by
  unfold compactifiedChordConditionalCoefficientEnergy
  exact frozenHiddenTaylorConditionalCoefficientEnergy_eq_sum_sq_normalForm
    e (physicalInitialAmplitudeOfEuclidean xi) M target.continuous_eval
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)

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
    physicalInitialAmplitudeOfEuclidean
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
