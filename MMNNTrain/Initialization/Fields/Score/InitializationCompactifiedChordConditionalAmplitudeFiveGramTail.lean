import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeTailTransport
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionFiveGram
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport

/-!
The five-test Gram specialization of compactified-chord amplitude-tail transport.

This consumes a fixed-environment determinant/trace certificate and a
covariance-good event, then passes the resulting literal fibre estimate to
the already-existing conditional-kernel transport.  It does not prove either
analytic certificate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A uniform five-test Gram certificate and covariance-good-event charge
give the compactified conditional coefficient-energy lower tail. -/
theorem measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (G : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    {kappa u delta T sigma : ℝ} {d : ℝ≥0∞}
    (hkappa : 0 < kappa) (hu : 0 ≤ u) (hT : 0 < T) (hsigma : 0 < sigma)
    (hdet : ∀ e ∈ E, delta ≤ Matrix.det (frozenResidualFiveRowGram (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)))
    (htrace : ∀ e ∈ E, Matrix.trace (frozenResidualFiveRowGram (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)) ≤ T)
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / T ^ 4))
    (hgood : ∀ e ∈ E,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G e)ᶜ ≤ d)
    (hlower : ∀ e ∈ E, ∀ xi ∈ G e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ kappa * u ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (d + (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  apply measure_compactifiedChordConditionalCoefficientEnergy_le_of_on target n r M x y E hE
  intro e he
  let v : ℝ → ℝ := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  have hv : Continuous v := by
    simpa only [v] using continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  have hcovariance : ∀ xi ∈ G e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
        target.continuous_eval hv‖ ^ 2 ≤
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
            target.continuous_eval hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
            target.continuous_eval hv) := by
    intro xi hxi
    rw [← compactifiedChordConditionalCoefficientEnergy_eq_conditionalCosineCovariance
      hn target x y e xi]
    simpa only [v] using hlower e he xi hxi
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
          kappa * u ^ 2} =
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target.eval v ≤ kappa * u ^ 2} := by
        rfl
    _ ≤ ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G e)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      exact measure_map_frozenResidual_energy_le_of_det_trace
        hn e target.eval v target.continuous_eval hv (G e) kappa u hkappa hu hcovariance
        (by simpa only [v] using hdet e he)
        (by simpa only [v] using htrace e he)
        hT hsigma hsigma_lower
    _ ≤ d + (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 :=
      add_le_add (hgood e he) le_rfl

/-- A unit envelope for the fixed compactified section makes the five-Gram
trace ceiling automatic, so only its determinant remains a spectral input. -/
theorem measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram_unitSection
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (G : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    {kappa u delta sigma : ℝ} {d : ℝ≥0∞}
    (hkappa : 0 < kappa) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hsection : ∀ e ∈ E, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e s| ≤ 1)
    (hdet : ∀ e ∈ E, delta ≤ Matrix.det (frozenResidualFiveRowGram (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)))
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / (5 : ℝ) ^ 4))
    (hgood : ∀ e ∈ E,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G e)ᶜ ≤ d)
    (hlower : ∀ e ∈ E, ∀ xi ∈ G e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ kappa * u ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (d + (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  exact measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram (M := M)
    hn target x y E hE G hkappa hu (by norm_num) hsigma hdet
    (fun e he ↦ trace_frozenResidualFiveRowGram_le_five (M := M)
      hn e _ (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (hsection e he))
    hsigma_lower hgood hlower

/-- The initialization law is already supported on the environment-only
unit-frequency event.  Thus that event supplies the unit section envelope
without adding an environmental failure charge to the five-Gram tail. -/
theorem measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram_frequencyUnit
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (G : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    {kappa u delta sigma : ℝ} {d : ℝ≥0∞}
    (hkappa : 0 < kappa) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hdet : ∀ e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r, delta ≤
      Matrix.det (frozenResidualFiveRowGram (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)))
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / (5 : ℝ) ^ 4))
    (hgood : ∀ e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G e)ᶜ ≤ d)
    (hlower : ∀ e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r, ∀ xi ∈ G e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ kappa * u ^ 2} ≤
      d + (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ kappa * u ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
          (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ +
        (d + (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
        exact measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram_unitSection (M := M)
          hn target x y (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
          (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) G hkappa hu hsigma
          (fun e he s _ ↦
            abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem hn e he x y s)
          hdet hsigma_lower hgood hlower
    _ = d + (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      rw [measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero]
      exact zero_add _

end

end MMNNTrain
