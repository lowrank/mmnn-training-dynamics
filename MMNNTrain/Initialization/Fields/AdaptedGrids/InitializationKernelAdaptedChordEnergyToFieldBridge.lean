import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualCompactifiedChordAmplitudeCovarianceAdapter
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordCubicCalibration

/-!
# From exact conditional energy to the reference-cosine field

The covariance-good event compares the literal amplitude-dependent
coefficient energy with the deterministic reference covariance. A residual
norm cap then converts an energy sublevel into a reference-field sublevel.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- On the centered-covariance good event and a residual norm cap, a small
literal compactified coefficient energy forces a small reference-field norm.
The residual is evaluated at the same amplitude and chord endpoint on both
sides. -/
theorem norm_sq_frozenReferenceCosineCompactifiedField_le_of_coefficientEnergy_le
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (p : CompactifiedChordEndpoint) {radius L t : ℝ}
    (hradius : 0 ≤ radius) (hL : 0 ≤ L)
    (hgood : xi ∈ frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent
      n r M radius e)
    (hresidual : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
      (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
      target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)‖ ≤ L)
    (henergy : compactifiedChordConditionalCoefficientEnergy n r M target
      p.1.1 p.1.2 e xi ≤ t) :
    ‖frozenReferenceCosineCompactifiedField n r M e target xi p‖ ^ 2 ≤
      3 * (t + radius * L ^ 2) := by
  let _ : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  let f := frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
    (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
    target.continuous_eval
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
  have hperturb :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ xi)‖ ≤ radius := by
    apply opNorm_frozenHiddenTaylorConditionalCenteredCosineCovariance_le_of_mem_goodEvent
      hn e hradius xi
    simpa only [frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent] using hgood
  have hcomparison :=
    frozenHiddenTaylorConditionalCoefficientEnergy_actualReference_sub_opNorm_le
      hn e xi target.eval
      (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
      target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
      radius hperturb
  have hcomparison' :
      inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f -
        radius * ‖f‖ ^ 2 ≤ t := by
    have hcomparison'' :
        inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f -
          radius * ‖f‖ ^ 2 ≤
          compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2 e xi := by
      simpa only [f, compactifiedChordConditionalCoefficientEnergy] using hcomparison
    exact hcomparison''.trans henergy
  have hresidual' : ‖f‖ ^ 2 ≤ L ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hL).mpr hresidual
  have hfield := norm_sq_frozenReferenceCosineCompactifiedField (M := M) hn e target xi p
  change ‖frozenReferenceCosineCompactifiedField n r M e target xi p‖ ^ 2 =
    3 * inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f
    at hfield
  nlinarith [mul_le_mul_of_nonneg_left hresidual' hradius]

/-- The continuum exact-energy sublevel is covered by three explicit events:
covariance failure, a residual-norm overflow at some endpoint, or a small
reference field at some endpoint. No measurability of a continuum existential
event is assumed for this outer-measure inequality. -/
theorem measure_compactifiedChordConditionalCoefficientEnergy_continuumSmallBall_le
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {radius L t : ℝ} (hradius : 0 ≤ radius) (hL : 0 ≤ L) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∉
          frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius
            (nonAmplitudeEnvironmentTuple n r z)} +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z))‖} +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ^ 2 ≤
              3 * (t + radius * L ^ 2)} := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Ebad : Set (InitializationCoordinate n r → ℝ) :=
    {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∉
      frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius
        (nonAmplitudeEnvironmentTuple n r z)}
  let Rbad : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ p : CompactifiedChordEndpoint,
      L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z))‖}
  let Fsmall : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ p : CompactifiedChordEndpoint,
      ‖frozenReferenceCosineCompactifiedField n r M
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ^ 2 ≤
          3 * (t + radius * L ^ 2)}
  have hcover :
      {z | ∃ p : CompactifiedChordEndpoint,
        compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ t} ⊆
        Ebad ∪ (Rbad ∪ Fsmall) := by
    intro z ⟨p, hp⟩
    by_cases hgood : initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈
        frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius
          (nonAmplitudeEnvironmentTuple n r z)
    · by_cases hresidual : L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z))‖
      · exact Or.inr (Or.inl ⟨p, hresidual⟩)
      · exact Or.inr (Or.inr ⟨p,
          norm_sq_frozenReferenceCosineCompactifiedField_le_of_coefficientEnergy_le
            hn target (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p
            hradius hL hgood (le_of_not_gt hresidual) hp⟩)
    · exact Or.inl hgood
  calc
    _ ≤ μ (Ebad ∪ (Rbad ∪ Fsmall)) := measure_mono hcover
    _ ≤ μ Ebad + μ (Rbad ∪ Fsmall) := measure_union_le _ _
    _ ≤ μ Ebad + (μ Rbad + μ Fsmall) := by
      gcongr
      exact measure_union_le Rbad Fsmall
    _ = μ Ebad + μ Rbad + μ Fsmall := by rw [add_assoc]

end

end MMNNTrain
