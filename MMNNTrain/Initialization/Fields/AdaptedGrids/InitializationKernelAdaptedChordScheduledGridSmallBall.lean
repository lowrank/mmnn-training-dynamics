import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScheduledSingularMargin
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineUniformSmallBall
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualEnvelope

/-!
# Uniform weighted small ball on the scheduled adapted grid

The logarithmic-rank schedule selects a fixed endpoint grid from its
reference determinant floor. This theorem uses that exact grid, rather than
requiring it to equal a separate canonical resolution, and derives the
zero-amplitude residual offset from a bound on the exposed output bias.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- On the scheduled grid event and unit-frequency support, a bias bound is
enough for the cubic uniform small-ball estimate for the actual weighted
reference-cosine field. -/
theorem measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_of_fixedGridEvent
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) {delta sigma B D u : ℝ}
    (hdelta : 0 < delta) (hmesh : 1600 / (N : ℝ) ≤ delta / 2)
    (hgrid : e ∈ frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
      n r M N delta)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ (delta / 2) / 5 ^ 4)
    (hB : 0 ≤ B)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ B)
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hu : 0 < u)
    (huR : u ≤ B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ k : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M e target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ≤ u} ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
            (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2 *
              u ^ 3) := by
  have htarget : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |target.eval x| ≤ target.coefficientSum := by
    intro x _
    simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
      target.norm_eval_le_coefficient_sum x
  have hoffset :
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
        target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤
        B + target.coefficientSum := by
    simpa only [mul_one] using
      norm_frozenHiddenTaylorConditionalResidualSectionL2_zero_le_of_bounds
        (M := M) (biasCap := B) (targetCap := target.coefficientSum) (sectionCap := 1)
        e target.eval (fun _ ↦ 1) target.continuous_eval continuous_const
        hB target.coefficientSum_nonneg (by norm_num) hbias htarget (by
          intro x hx
          norm_num)
  have hsingular :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent_singularMargin
      hn hN e he hdelta hmesh hgrid hsigma hsigmaSq
  exact measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_logarithmic
    hn e he target hD hlog hoffset hu huR hsigma hsingular

end

end MMNNTrain
