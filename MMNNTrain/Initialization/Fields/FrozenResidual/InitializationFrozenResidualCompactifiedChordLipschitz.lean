import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualSectionL2MultiplierDifference
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedFrozenResidualUniformSmallBall

/-!
# Pathwise frozen-residual Lipschitz control on the compactified chart

The chart modulus is bounded by the norm of the *unmultiplied* frozen
residual, matching the manuscript's Gaussian norm-tail strategy. Frequency
support is an environment-only condition, independent of amplitudes.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- Unit inner-frequency support turns the literal frozen residual `L²`
section into a two-endpoint Lipschitz field, with its unmultiplied residual
norm as the exact pathwise Lipschitz constant. -/
theorem norm_sub_frozenHiddenTaylorConditionalResidualSectionL2_compactified_le
    {n r M : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) (xi : InitialAmplitudeEuclideanSpace n)
    (x y x' y' : ℝ) :
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) -
      frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e)‖ ≤
      (|x - x'| + |y - y'|) *
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖ := by
  let z := nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)
  let oe := outerWeightMatrixEnvironmentTuple n r z
  let A := initializationOuterWeightMatrix n r z
  have hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r oe)).innerFrequency j| ≤ 1 := by
    intro j
    change |z (.innerFrequency j)| ≤ 1
    change (∀ j : Fin n,
      |(nonAmplitudeEnvironmentLift n r e) (.innerFrequency j)| ≤ 1) at he
    simpa [z, nonAmplitudeEnvironmentAmplitudeLift, nonAmplitudeEnvironmentLift,
      initializationOutputAmplitudeCoordinates] using he j
  have hsection (a b : ℝ) :
      outerWeightMatrixEnvironmentCompactifiedChordSection n r a b oe =
        nonAmplitudeEnvironmentCompactifiedChordSection n r a b e := by
    exact outerWeightMatrixEnvironmentCompactifiedChordSection_amplitudeLift_eq_nonAmplitudeLift
      e (physicalInitialAmplitudeOfEuclidean xi) a b
  have hmesh := norm_sub_frozenResidualCompactifiedChordSectionL2_le (M := M)
    hn oe A target.eval target.continuous_eval hfrequency x y x' y'
  simpa only [frozenHiddenTaylorConditionalResidualSectionL2,
    hsection x y, hsection x' y', z, oe, A] using hmesh

/-- The amplitude event on which the unmultiplied frozen residual has the
norm needed for the compactified chart Lipschitz bound. -/
def frozenResidualUnmultipliedNormEvent
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) (R : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R}

/-- The manuscript-scale cubic tail for the literal frozen residual field.
The pathwise Lipschitz premise is discharged by the actual residual `L²`
norm event; its probability and the uniform fifth margin remain explicit. -/
theorem measure_frozenResidualCompactifiedChord_uniformSmallBall_le_of_normEvent
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) {u R sigma : ℝ}
    (hu : 0 < u) (huR : u ≤ R) (hsigma : 0 < sigma)
    (hsingular : ∀ k : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) •
          (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
            trigonometricFiveTests).comp
            (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
              (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e))
          ).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ k : CompactifiedChordEndpoint,
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (frozenResidualUnmultipliedNormEvent n r M e target R)ᶜ +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 * R ^ 2 * u ^ 3) := by
  apply measure_frozenResidualCompactifiedChord_uniformSmallBall_le hn e target
    (frozenResidualUnmultipliedNormEvent n r M e target R) hu huR hsigma hsingular
  intro z hz k l
  have hmesh := norm_sub_frozenHiddenTaylorConditionalResidualSectionL2_compactified_le (M := M)
    (Nat.pos_of_ne_zero hn) e he target
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    k.1.1 k.1.2 l.1.1 l.1.2
  have hnorm : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R := hz
  calc
    _ ≤ (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) *
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖ := hmesh
    _ ≤ (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) * R :=
      mul_le_mul_of_nonneg_left hnorm (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = R * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) := by ring

end

end MMNNTrain
