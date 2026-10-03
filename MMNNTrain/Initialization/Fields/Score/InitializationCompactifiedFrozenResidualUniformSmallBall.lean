import MMNNTrain.Initialization.Reference.InitializationCompactifiedFiveUniformSmallBallNet
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeEnergy
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveTests

/-!
# Uniform small ball for the literal frozen residual chord section

The existing fixed-section Gaussian theorem supplies the fifth-power charge
at every compactified chart node. This module combines it with the
manuscript-scale chart net, without a width-scale union. The pathwise
Lipschitz event and uniform fifth singular margin remain explicit inputs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The literal environment-selected frozen residual section has a cubic
uniform small-ball bound from its pointwise five-test singular margin. -/
theorem measure_frozenResidualCompactifiedChord_uniformSmallBall_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) (G : Set (InitializationCoordinate n r → ℝ))
    {u L sigma : ℝ} (hu : 0 < u) (huL : u ≤ L) (hsigma : 0 < sigma)
    (hsingular : ∀ k : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) •
          (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
            trigonometricFiveTests).comp
            (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
              (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e))
          ).toLinearMap) 4)
    (hLip : ∀ z ∈ G, ∀ k l : CompactifiedChordEndpoint,
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e) -
        frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r l.1.1 l.1.2 e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r l.1.1 l.1.2 e)‖ ≤
        L * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ k : CompactifiedChordEndpoint,
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 * L ^ 2 * u ^ 3) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Y (z : InitializationCoordinate n r → ℝ) (k : CompactifiedChordEndpoint) :
      Lp ℝ 2 normalizedIntervalMeasure :=
    frozenHiddenTaylorConditionalResidualSectionL2 n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
      target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
  let alpha : ℝ := (√(2 * Real.pi) * sigma)⁻¹
  have halpha : 0 ≤ alpha := by dsimp [alpha]; positivity
  have hcharge :
      (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (3 * u / 2))) ^ 5 =
        ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    have hpositive : 0 ≤ alpha * (3 * u) := by positivity
    convert (ENNReal.ofReal_pow hpositive 5).symm using 1
    · rw [← ENNReal.ofReal_mul halpha]
      congr 1
      ring_nf
    · congr 1
      ring
  have hnode (i : {p : ℝ × ℝ //
      p ∈ compactifiedChordEndpointGrid (Nat.ceil (8 * L / u))}) :
      P {z | ‖Y z (compactifiedChordEndpointGridPoint
        (compactifiedFiveSmallBallCanonicalNet_calibration hu huL).1 i)‖ ≤ 3 * u / 2} ≤
        ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    let k := compactifiedChordEndpointGridPoint
      (compactifiedFiveSmallBallCanonicalNet_calibration hu huL).1 i
    have hpoint :=
      measure_frozenHiddenTaylorConditionalResidualSectionL2_norm_le_of_orthonormal_finiteTests
        hn e target.eval (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        trigonometricFiveTests orthonormal_trigonometricFiveTests hsigma (hsingular k)
        (u := 3 * u / 2)
    change _ ≤ (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (3 * u / 2))) ^ 5 at hpoint
    rw [hcharge] at hpoint
    simpa only [Y, P, k] using hpoint
  have hbound := measure_compactifiedChordEndpointSmallBall_le_cubic_canonical
    P Y G hu huL (by positivity : 0 ≤ (3 * alpha) ^ 5)
      (by simpa only [Y] using hLip) hnode
  simpa only [P, Y, alpha] using hbound

end

end MMNNTrain
