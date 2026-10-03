import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenCenteredCovarianceGramGlobalTail
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordResidualOverflow

/-!
# A global exact-energy continuum tail from the three explicit charges

The covariance, residual-overflow, and reference-field estimates combine
without assuming measurability of the continuum existential energy event.
The field threshold compatibility is kept explicit for later scheduling.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The exact compactified coefficient-energy event is bounded by the global
covariance Markov charge, two scheduled environment charges, the residual
tail, and any available reference-field small-ball estimate. -/
theorem measure_compactifiedChordConditionalCoefficientEnergy_continuumSmallBall_le_charges
    {n r M N : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (delta B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlog : 1 < Real.log (n : ℝ))
    {radius t u : ℝ} (hradius : 0 < radius) (hu : 0 ≤ u)
    (hcompat :
      3 * (t + radius *
        (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2) ≤
        u ^ 2)
    {fieldCharge : ENNReal}
    (hfield :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
        fieldCharge) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ t} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
          (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
            ENNReal.ofReal (logarithmicTailTolerance n D))) + fieldCharge := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B
  have hL : 0 ≤ L := by
    dsimp only [L]
    have hcoeff := target.coefficientSum_nonneg
    have hres := frozenResidualNormLogarithmicRadius_nonneg n D
    linarith
  have hcover :=
    measure_compactifiedChordConditionalCoefficientEnergy_continuumSmallBall_le
      (n := n) (r := r) (M := M) (radius := radius) (L := L) (t := t)
      hn target hradius.le hL
  have hcov := measure_frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent_failure_le
    (n := n) (r := r) (M := M) hn hradius
  have hoverflow :=
    measure_frozenResidualCompactifiedChordSectionOverflow_le_of_goodEnvironment
      (n := n) (r := r) (M := M) (N := N) hn target delta B D hB hD hlog
  have hoverflow' :
      μ {z | ∃ p : CompactifiedChordEndpoint,
        L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection
            n r p.1.1 p.1.2 (nonAmplitudeEnvironmentTuple n r z))‖} ≤
        g + (g + ENNReal.ofReal (logarithmicTailTolerance n D)) := by
    simpa only [μ, L, g] using hoverflow
  have hsmall :
      μ {z | ∃ p : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ^ 2 ≤
            3 * (t + radius * L ^ 2)} ≤ fieldCharge := by
    apply (measure_mono ?_).trans hfield
    intro z ⟨p, hp⟩
    refine ⟨p, (sq_le_sq₀ (norm_nonneg _) hu).mp ?_⟩
    exact hp.trans (by simpa only [L] using hcompat)
  change _ ≤
    ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
      (g + (g + ENNReal.ofReal (logarithmicTailTolerance n D))) + fieldCharge
  calc
    _ ≤ μ {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∉
            frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius
              (nonAmplitudeEnvironmentTuple n r z)} +
          μ {z | ∃ p : CompactifiedChordEndpoint,
            L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
              (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
                (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection
                n r p.1.1 p.1.2 (nonAmplitudeEnvironmentTuple n r z))‖} +
          μ {z | ∃ p : CompactifiedChordEndpoint,
            ‖frozenReferenceCosineCompactifiedField n r M
              (nonAmplitudeEnvironmentTuple n r z) target
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ^ 2 ≤
                3 * (t + radius * L ^ 2)} := by
            simpa only [μ, L] using hcover
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
          (g + (g + ENNReal.ofReal (logarithmicTailTolerance n D))) + fieldCharge := by
      simpa only [add_assoc] using
        add_le_add (add_le_add hcov hoverflow') hsmall

end

end MMNNTrain
