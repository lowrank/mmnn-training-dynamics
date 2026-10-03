import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordEnergyToFieldBridge
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormJointMeasurability

/-!
# Compactified residual overflow from the unmultiplied norm

Unit inner-frequency support bounds every compactified chord multiplier by
one. The existing global unmultiplied-residual tail therefore controls all
compactified sections at once.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- On the unit-frequency event, multiplying the literal frozen residual by
any compactified chord section cannot increase its normalized `L²` norm. -/
theorem norm_frozenHiddenTaylorConditionalResidualSectionL2_compactified_le_unmultiplied
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) (xi : InitialAmplitudeEuclideanSpace n)
    (p : CompactifiedChordEndpoint) :
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
      (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
      target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)‖ ≤
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ := by
  let z := nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)
  let oe := outerWeightMatrixEnvironmentTuple n r z
  let A := initializationOuterWeightMatrix n r z
  let v := nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e
  let fv := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
    n r M oe A target.eval v target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
  let fone := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
    n r M oe A target.eval (fun _ ↦ 1) target.continuous_eval continuous_const
  change ‖fv‖ ≤ ‖fone‖
  have hbound : ‖fv‖ ≤ 1 * ‖fone‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M oe A target.eval v target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e),
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
        n r M oe A target.eval (fun _ ↦ 1) target.continuous_eval continuous_const]
      with s hs hone
    rw [hs, hone]
    simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection,
      Real.norm_eq_abs, mul_one, abs_mul, one_mul]
    simpa only [v, mul_one] using
      mul_le_mul_of_nonneg_left
        (abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem hn e he
          p.1.1 p.1.2 s)
        (abs_nonneg (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
          n r M oe A target.eval s))
  simpa only [one_mul] using hbound

/-- A compactified residual overflow somewhere on the continuum chart costs
two copies of the scheduled good-environment failure and the existing
unmultiplied inverse-logarithmic residual charge. -/
theorem measure_frozenResidualCompactifiedChordSectionOverflow_le_of_goodEnvironment
    {n r M N : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (delta B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlog : 1 < Real.log (n : ℝ)) :
    let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
    let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z))‖} ≤
      g + (g + ENNReal.ofReal (logarithmicTailTolerance n D)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let G := scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B
  let Rbad : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ p : CompactifiedChordEndpoint,
      L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (X z) (Y z) target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 (X z))
        target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 (X z))‖}
  let Ubad : Set (InitializationCoordinate n r → ℝ) :=
    {z | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (X z) (Y z) target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖}
  have hcover : Rbad ⊆ X ⁻¹' Gᶜ ∪ Ubad := by
    intro z ⟨p, hp⟩
    by_cases he : X z ∈ G
    · right
      exact lt_of_lt_of_le hp
        (norm_frozenHiddenTaylorConditionalResidualSectionL2_compactified_le_unmultiplied
          hn (X z) he.1.2 target (Y z) p)
    · exact Or.inl he
  have hX : Measurable X := by
    unfold X nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have henv : μ (X ⁻¹' Gᶜ) = g := by
    rw [← Measure.map_apply hX
      (measurableSet_scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B).compl]
    rfl
  have hres : μ Ubad ≤ g + ENNReal.ofReal (logarithmicTailTolerance n D) := by
    simpa only [μ, X, Y, G, L, Ubad, g,
      scheduledAdaptedChordGoodEnvironmentFailure] using
      (measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment
        (N := N) hn target delta B D hB hD hlog)
  change μ Rbad ≤ g + (g + ENNReal.ofReal (logarithmicTailTolerance n D))
  calc
    μ Rbad ≤ μ (X ⁻¹' Gᶜ ∪ Ubad) := measure_mono hcover
    _ ≤ μ (X ⁻¹' Gᶜ) + μ Ubad := measure_union_le _ _
    _ ≤ g + (g + ENNReal.ofReal (logarithmicTailTolerance n D)) := by
      exact add_le_add henv.le hres

end

end MMNNTrain
