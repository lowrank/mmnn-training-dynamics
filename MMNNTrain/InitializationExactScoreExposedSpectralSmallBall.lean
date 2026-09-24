import MMNNTrain.InitializationExactScoreNonAmplitudeSpectralEvent

/-!
# Exact-score small ball on the exposed spectral environment

The signed quadratic remainder is controlled by a measurable event depending
only on non-amplitude coordinates.  The remaining small-ball premise is the
fifth singular value of the Gaussian linear part, kept separate here.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal Real

noncomputable section

/-- On the exposed frequency and projected-row event, the exact five-score
small ball requires only the Gaussian linear-covariance margin. -/
theorem measure_exactScoreFiveProjectionVector_norm_le_of_exposedSpectralGood
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (hfrequency : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {rowThreshold netThreshold : ℝ}
    (hrow : e ∉ nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (w : Fin 5 → Fin r → ℝ) (hw : ∀ j, ∑ i, w j i ^ 2 = 1)
    (x y : ℝ) {sigma radius remainderRadius : ℝ}
    (hsigma : 0 < sigma) (hremainder : 0 ≤ remainderRadius)
    (hS : 0 < (n : ℝ)⁻¹ *
      (2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold)))
    (hsingular : sigma ≤
      LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) • exactScoreFiveProjectionLinearMap e target
          (innerKernelCompactifiedChord
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 x y) w).toLinearMap)
          4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖exactScoreFiveProjectionVector e target
        (innerKernelCompactifiedChord
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 x y) w z‖ ≤ radius} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (radius + remainderRadius))) ^ 5 +
      5 * ENNReal.ofReal
        (2 * Real.exp (1 / 4 - 3 * remainderRadius /
          (4 * Real.sqrt 5 * Real.sqrt
            ((n : ℝ)⁻¹ *
              (2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) *
                ((n : ℝ) * rowThreshold)))))) := by
  have hmass := exactScoreFiveProjection_bothMass_of_nonAmplitudeGoodEnvironment
    hn e hfrequency hrow w hw x y
  dsimp only at hmass
  exact measure_exactScoreFiveProjectionVector_norm_le_of_spectralMass
    (Nat.ne_of_gt hn) e target
      (innerKernelCompactifiedChord
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 x y) w
      htarget
      (continuous_innerKernelCompactifiedChord_right
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 x y)
      hsigma hsingular hremainder hS hmass.1 hmass.2

#print axioms measure_exactScoreFiveProjectionVector_norm_le_of_exposedSpectralGood

end

end MMNNTrain
