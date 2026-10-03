import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormChernoffTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate

/-!
# Inverse-logarithmic frozen-residual norm event

The Chernoff radius is the square root of the existing trace-calibrated
energy threshold with ridge parameter one. This exactly spends the trace
term and leaves the desired inverse-logarithmic failure probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The Gaussian radius giving a `(log n)^(-D)` frozen-residual norm tail. -/
noncomputable def frozenResidualNormLogarithmicRadius (n : ℕ) (D : ℝ) : ℝ :=
  Real.sqrt (2 * (D * Real.log (Real.log (n : ℝ)) + 1 / 3))

theorem frozenResidualNormLogarithmicRadius_nonneg (n : ℕ) (D : ℝ) :
    0 ≤ frozenResidualNormLogarithmicRadius n D := Real.sqrt_nonneg _

theorem frozenResidualNormLogarithmicRadius_sq
    {n : ℕ} {D : ℝ} (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ)) :
    frozenResidualNormLogarithmicRadius n D ^ 2 =
      2 * (D * Real.log (Real.log (n : ℝ)) + 1 / 3) := by
  have hll : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.log_nonneg hlog.le)
  have hnonneg : 0 ≤ 2 * (D * Real.log (Real.log (n : ℝ)) + 1 / 3) := by
    positivity
  rw [frozenResidualNormLogarithmicRadius, Real.sq_sqrt hnonneg]

/-- The literal frozen-residual norm event has the manuscript's inverse-log
failure charge when its deterministic offset is capped. -/
theorem measure_frozenResidualUnmultipliedNormEvent_compl_le_logarithmic
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) {offsetCap D : ℝ}
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ offsetCap) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (frozenResidualUnmultipliedNormEvent n r M e target
        (offsetCap + frozenResidualNormLogarithmicRadius n D))ᶜ ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have htail := measureReal_frozenResidualUnmultipliedNormEvent_compl_le_exp
    hn e target hoffset (frozenResidualNormLogarithmicRadius_nonneg n D)
  have hexp :
      Real.exp (-(frozenResidualNormLogarithmicRadius n D ^ 2 / 2) + 1 / 3) =
        logarithmicTailTolerance n D := by
    have hlogpos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog
    rw [frozenResidualNormLogarithmicRadius_sq hD hlog]
    unfold logarithmicTailTolerance
    rw [Real.rpow_def_of_pos hlogpos (-D)]
    congr 1
    ring
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (htail.trans_eq hexp)

/-- Combining the calibrated norm event with the compactified two-dimensional
net gives an inverse-log failure charge plus the cubic small-ball term. The
uniform fifth singular margin is intentionally an explicit analytic input. -/
theorem measure_frozenResidualCompactifiedChord_uniformSmallBall_le_logarithmic
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) {offsetCap D u sigma : ℝ}
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ offsetCap)
    (hu : 0 < u) (huR : u ≤ offsetCap + frozenResidualNormLogarithmicRadius n D)
    (hsigma : 0 < sigma)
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
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
            (offsetCap + frozenResidualNormLogarithmicRadius n D) ^ 2 * u ^ 3) := by
  have hsmall := measure_frozenResidualCompactifiedChord_uniformSmallBall_le_of_normEvent
    hn e he target hu huR hsigma hsingular
  exact hsmall.trans (add_le_add_left
    (measure_frozenResidualUnmultipliedNormEvent_compl_le_logarithmic
      hn e target hD hlog hoffset) _)

end

end MMNNTrain
