import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedCompactifiedGramMeasurability
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthActualSectionMargin

/-!
# General-width tail for the literal adapted determinant event

This is the independent-width version needed at logarithmic hidden rank.  The
raw source/cosine/sine good event is pushed through the deterministic actual-
section determinant transfer, yielding the existing explicit raw ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

theorem initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent_subset_preimage_detEvent
    {n r kernelMesh sourceMesh : ℕ} (hn : n ≠ 0) (M : ℕ)
    (B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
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
    initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent
        n r sourceMesh kernelMesh M B A W H deviation tau x y sectionEpsilon
          cosineEpsilon sineEpsilon ⊆
      (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5))
            trigonometricFiveTests := by
  intro z hz
  rcases hz with ⟨⟨hfrequencyRaw, hsection⟩, hgood⟩
  have hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hfrequencyRaw
  exact
    frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionGram_det_half_lower_of_mem
      hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
        hcenter hsmall hfrequency hsection hgood hdet hbudget

/-- The literal general-width adapted determinant-event complement is bounded
by the explicit source-section, cosine-image, and weighted-sine ledger. -/
theorem measure_map_generalWidthActualSectionAdaptedGramCompactifiedDetEvent_compl_le
    {n r kernelMesh sourceMesh : ℕ} (hn : n ≠ 0) (M : ℕ)
    (B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    (hsourceMesh : 0 < sourceMesh) (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon)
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
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5))
            trigonometricFiveTests)ᶜ ≤
      ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r kernelMesh M B A W H deviation tau cosineEpsilon)ᶜ +
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let D := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
    (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5)) trigonometricFiveTests
  let G := initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent
    n r sourceMesh kernelMesh M B A W H deviation tau x y sectionEpsilon
      cosineEpsilon sineEpsilon
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hD : MeasurableSet D := by
    dsimp only [D]
    exact
      measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        x y (d / (2 * 3 ^ 5)) trigonometricFiveTests
  have hsubset : G ⊆ (nonAmplitudeEnvironmentTuple n r) ⁻¹' D := by
    dsimp only [G, D]
    exact
      initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent_subset_preimage_detEvent
        hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
          hcenter hsmall hdet hbudget
  calc
    (μ.map (nonAmplitudeEnvironmentTuple n r)) Dᶜ =
        μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹' Dᶜ) := by
      rw [Measure.map_apply hEnvironment hD.compl]
    _ ≤ μ Gᶜ := by
      apply measure_mono
      intro z hz hG
      exact hz (hsubset hG)
    _ ≤ _ := by
      simpa only [μ, G] using
        measure_initializationFrozenHiddenTaylorAdaptedGeneralWidthRawSufficientGoodEvent_compl_le
          kernelMesh M B A W H deviation tau x y sectionEpsilon cosineEpsilon
            hn hsourceMesh hsectionEpsilon hsineEpsilon

end

end MMNNTrain
