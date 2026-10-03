import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionEnergy
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientTangential
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization

/-!
The literal compactified-chord common coefficient energy as a conditional
polynomial in the standardized output amplitudes.  This is a deterministic
identification of the scalar energy band used by the volume-atlas route; it
does not give the required polynomial lower-tail estimate.
-/

namespace MMNNTrain

noncomputable section

/-- The compactified chord section is fixed by the non-amplitude environment. -/
theorem outerWeightMatrixEnvironmentCompactifiedChordSection_amplitudeLift_eq_nonAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (x y : ℝ) :
    outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) =
      outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) := by
  rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply,
    outerWeightMatrixEnvironmentCompactifiedChordSection_apply]
  congr 1
  exact decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates _ _
    (initializationAgreesOnNonAmplitudeCoordinates_amplitudeLift_nonAmplitudeLift e a)

/-- At a raw sample, the compactified chord section can be evaluated at the
canonical representative of its complete non-amplitude environment. -/
theorem outerWeightMatrixEnvironmentCompactifiedChordSection_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (x y : ℝ) (z : InitializationCoordinate n r → ℝ) :
    outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
        (outerWeightMatrixEnvironmentTuple n r z) =
      outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) := by
  simpa only [nonAmplitudeEnvironmentAmplitudeLift_reconstruct] using
    (outerWeightMatrixEnvironmentCompactifiedChordSection_amplitudeLift_eq_nonAmplitudeLift
      (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z) x y)

/-- The fixed compactified chord section selected by a complete non-amplitude
environment. -/
def nonAmplitudeEnvironmentCompactifiedChordSection (n r : ℕ) (x y : ℝ)
    (e : NonAmplitudeEnvironment n r) : ℝ → ℝ :=
  outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))

/-- The compactified chord section selected by a complete non-amplitude
environment is continuous. -/
theorem continuous_nonAmplitudeEnvironmentCompactifiedChordSection
    (n r : ℕ) (x y : ℝ) (e : NonAmplitudeEnvironment n r) :
    Continuous (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) := by
  unfold nonAmplitudeEnvironmentCompactifiedChordSection
  exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))

/-- The coefficient using the exposed tangential outer matrix is the same as
the coefficient using the raw outer matrix at a compactified chord section. -/
theorem initializationEnvironmentDependentFrozenCompactifiedChordCoefficient_eq_raw
    {n r M : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (x y : ℝ) (k : Fin n) :
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst
        target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) 0 k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target (outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
          (outerWeightMatrixEnvironmentTuple n r z)) k := by
  have hfst :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst =
        fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
          (initializationOuterWeightMatrix n r z l) := by
    rfl
  simp only [outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient,
    outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
  rw [hfst, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient_tangential_eq]

/-- The literal compactified-chord common coefficient energy in the
normal-volume route is exactly the standardized conditional fourth-order
amplitude energy. -/
theorem initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_compactifiedChord_eq
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (x y : ℝ) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) =
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) := by
  unfold initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
    frozenHiddenTaylorStandardizedConditionalCoefficientEnergy
    nonAmplitudeEnvironmentCompactifiedChordSection
  apply Finset.sum_congr rfl
  intro k _
  rw [initializationEnvironmentDependentFrozenCompactifiedChordCoefficient_eq_raw]
  rw [outerWeightMatrixEnvironmentCompactifiedChordSection_eq_nonAmplitudeEnvironmentLift]
  rw [frozenHiddenTaylorCoefficient_eq_standardizedConditional hn]

/-- The compactified-chord common coefficient energy as a function of the non-amplitude
environment and a standardized amplitude coordinate. -/
def compactifiedChordConditionalCoefficientEnergy (n r M : ℕ)
    (target : RealTrigPolynomial) (x y : ℝ) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  frozenHiddenTaylorConditionalCoefficientEnergy n r M e
    (physicalInitialAmplitudeOfEuclidean xi) target.eval
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)

end

end MMNNTrain
