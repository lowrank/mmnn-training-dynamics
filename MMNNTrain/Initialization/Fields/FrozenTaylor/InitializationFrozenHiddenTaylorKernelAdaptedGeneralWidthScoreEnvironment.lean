import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthActualSectionDeterminantEventTail
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail

/-!
# Measurable actual-section score environment at independent widths

The common-energy score argument needs three simultaneous environment facts:
the literal adapted determinant margin, unit frequency support, and an output-
bias cap.  Their intersection is measurable and its complement has the raw
determinant ledger plus one explicit Gaussian bias tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Literal adapted determinant margin, frequency support, and output-bias
cap at one compactified endpoint pair. -/
def generalWidthActualSectionAdaptedScoreEnvironment
    (n r M : ℕ) (x y determinantFloor biasCap : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r ∩
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
      (n := n) (r := r) (M := M) x y determinantFloor trigonometricFiveTests) ∩
    nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap

theorem measurableSet_generalWidthActualSectionAdaptedScoreEnvironment
    (n r M : ℕ) (x y determinantFloor biasCap : ℝ) :
    MeasurableSet
      (generalWidthActualSectionAdaptedScoreEnvironment
        n r M x y determinantFloor biasCap) := by
  exact ((measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r).inter
    (measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
      x y determinantFloor trigonometricFiveTests)).inter
    (measurableSet_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap)

theorem generalWidthActualSectionAdaptedScoreEnvironment_frequency
    {n r M : ℕ} {x y determinantFloor biasCap : ℝ}
    {e : NonAmplitudeEnvironment n r}
    (he : e ∈ generalWidthActualSectionAdaptedScoreEnvironment
      n r M x y determinantFloor biasCap) :
    e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r := he.1.1

theorem generalWidthActualSectionAdaptedScoreEnvironment_bias
    {n r M : ℕ} {x y determinantFloor biasCap : ℝ}
    {e : NonAmplitudeEnvironment n r}
    (he : e ∈ generalWidthActualSectionAdaptedScoreEnvironment
      n r M x y determinantFloor biasCap) :
    |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
        biasCap := by
  exact le_of_lt he.2

/-- Membership supplies the fifth singular-value margin required by the
kernel-adapted common-energy score theorem. -/
theorem generalWidthActualSectionAdaptedScoreEnvironment_singularValue_four_lower
    {n r M : ℕ} (hn : n ≠ 0) {x y determinantFloor biasCap sigma : ℝ}
    (hdeterminantFloor : 0 < determinantFloor) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ determinantFloor / 5 ^ 4)
    {e : NonAmplitudeEnvironment n r}
    (he : e ∈ generalWidthActualSectionAdaptedScoreEnvironment
      n r M x y determinantFloor biasCap) :
    sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        trigonometricFiveTests) 4 := by
  have hfrequency :=
    generalWidthActualSectionAdaptedScoreEnvironment_frequency he
  have hsectionUnit : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e s| ≤ 1 := by
    intro s _hs
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
      hn e hfrequency x y s
  apply frozenHiddenTaylorConditionalCosineKernelAdaptedFiveAnalysisMap_singularValue_four_lower_of_det
    hn e
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
    hsectionUnit hdeterminantFloor
  · exact he.1.2
  · exact hsigma
  · exact hsigmaSq

/-- The complement charge is the independent-width raw determinant ledger
plus the explicit Gaussian output-bias tail; frequency failure has zero
pushforward measure. -/
theorem measure_map_generalWidthActualSectionAdaptedScoreEnvironment_compl_le
    {n r kernelMesh sourceMesh : ℕ} (hn : n ≠ 0) (M : ℕ)
    (B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d biasCap : ℝ)
    (hsourceMesh : 0 < sourceMesh) (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon) (hbiasCap : 0 ≤ biasCap)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
        (generalWidthActualSectionAdaptedScoreEnvironment
          n r M x y (d / (2 * 3 ^ 5)) biasCap)ᶜ ≤
      (ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
          (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
            (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
              boundedIntervalSubgaussianVariance (-1) 1)))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
            n r kernelMesh M B A W H deviation tau cosineEpsilon)ᶜ +
        ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2))))) +
      ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
        (2 * (trainableVariance n : ℝ)))) := by
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
  let F := nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
  let D := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
    (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5)) trigonometricFiveTests
  let G := nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap
  have hDtail :=
    measure_map_generalWidthActualSectionAdaptedGramCompactifiedDetEvent_compl_le
      hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
        hsourceMesh hsectionEpsilon hsineEpsilon hcenter hsmall hdet hbudget
  have hGtail :=
    measure_map_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent_compl_le n r hbiasCap
  have hsubset : ((F ∩ D) ∩ G)ᶜ ⊆ Fᶜ ∪ (Dᶜ ∪ Gᶜ) := by
    intro e he
    by_cases hf : e ∈ F
    · by_cases hd : e ∈ D
      · exact Or.inr (Or.inr fun hg ↦ he ⟨⟨hf, hd⟩, hg⟩)
      · exact Or.inr (Or.inl hd)
    · exact Or.inl hf
  change μ ((F ∩ D) ∩ G)ᶜ ≤ _
  calc
    μ ((F ∩ D) ∩ G)ᶜ ≤ μ (Fᶜ ∪ (Dᶜ ∪ Gᶜ)) := measure_mono hsubset
    _ ≤ μ Fᶜ + μ (Dᶜ ∪ Gᶜ) := measure_union_le _ _
    _ ≤ μ Fᶜ + (μ Dᶜ + μ Gᶜ) :=
      add_le_add (le_refl _) (measure_union_le _ _)
    _ ≤ μ Fᶜ +
        (μ Dᶜ + ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
          (2 * (trainableVariance n : ℝ))))) := by
      exact add_le_add (le_refl _) (add_le_add (le_refl _) (by
        simpa only [μ, G] using hGtail))
    _ = μ Dᶜ + ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
          (2 * (trainableVariance n : ℝ)))) := by
      rw [show F = nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r by rfl,
        measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero,
        zero_add]
    _ ≤ _ := by
      simpa only [μ, D] using
        (add_le_add hDtail
          (le_refl (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
            (2 * (trainableVariance n : ℝ)))))))

end

end MMNNTrain
