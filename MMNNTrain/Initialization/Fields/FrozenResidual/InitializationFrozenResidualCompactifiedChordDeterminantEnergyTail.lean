import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeFiveGramTail
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualFiveRowGramDeterminantEventMeasurability

/-!
The conditional coefficient-energy lower tail on the literal compactified
frozen-residual determinant event.

The determinant event is intersected with the unit-frequency support event.
The latter has zero mass under the non-amplitude environment law, so this
intersection does not add a probability loss.  The determinant threshold is
written in the exact form delivered by the finite-reference transfer.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A tail bound for the complement of the literal transferred-determinant
event supplies the corresponding unconditional compactified-chord
coefficient-energy lower tail. -/
theorem measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram_detEvent
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (G : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    {kappa u referenceFloor rho sigma : ℝ}
    {environmentFailure amplitudeFailure : ℝ≥0∞}
    (hkappa : 0 < kappa) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hdetFailure :
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
          (frozenResidualFiveRowGramDeterminantEvent n r M x y
            (referenceFloor - 600 * rho * (2 + rho) ^ 4))ᶜ ≤ environmentFailure)
    (hsigmaLower : sigma ^ 2 ≤ (1 / 3 : ℝ) *
      ((referenceFloor - 600 * rho * (2 + rho) ^ 4) / (5 : ℝ) ^ 4))
    (hgood : ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G e)ᶜ ≤
          amplitudeFailure)
    (hlower : ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r, ∀ xi ∈ G e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ kappa * u ^ 2} ≤
      environmentFailure +
        (amplitudeFailure +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  let D := frozenResidualFiveRowGramDeterminantEvent n r M x y
    (referenceFloor - 600 * rho * (2 + rho) ^ 4)
  let F := nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
  let E := D ∩ F
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
  have hE : MeasurableSet E := by
    exact (measurableSet_frozenResidualFiveRowGramDeterminantEvent n r M x y _).inter
      (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
  have hEFailure : μ Eᶜ ≤ environmentFailure := by
    rw [show E = D ∩ F by rfl, compl_inter]
    calc
      μ (Dᶜ ∪ Fᶜ) ≤ μ Dᶜ + μ Fᶜ := measure_union_le _ _
      _ ≤ environmentFailure + 0 := by
        apply add_le_add
        · simpa only [μ, D] using hdetFailure
        · rw [show F = nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r by rfl,
            measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero]
      _ = environmentFailure := add_zero _
  have htail :=
    measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram_unitSection (M := M)
      hn target x y E hE G hkappa hu hsigma
      (fun e he s hs ↦
        abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
          hn e he.2 x y s)
      (fun e he ↦ he.1) hsigmaLower
      (by simpa only [E, D, F] using hgood)
      (by simpa only [E, D, F] using hlower)
  exact htail.trans (add_le_add (by simpa only [μ] using hEFailure) le_rfl)

end

end MMNNTrain
