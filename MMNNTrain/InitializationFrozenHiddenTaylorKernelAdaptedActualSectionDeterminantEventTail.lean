import MMNNTrain.InitializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent
import MMNNTrain.InitializationFrozenHiddenTaylorCosineKernelAdaptedCompactifiedGramMeasurability
import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedActualSectionDeterminantTransfer

/-!
# Tail bound for the literal adapted compactified determinant event

The measurable determinant-threshold event lives on the non-amplitude environment space.
Its raw preimage contains the sufficient event assembled from frequency support, source-section
approximation, and the joint empirical reference comparison, so the latter's explicit failure
ledger bounds the pushforward complement.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The raw sufficient event is contained in the preimage of the literal actual-section
adapted-Gram determinant threshold. -/
theorem initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent_subset_preimage_detEvent
    {t N sectionN : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    (hcenter : 1 ≤ ((t : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError t t M H ≤ 1)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t N tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t N tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent
        t t sectionN N M t B A W H deviation tau x y sectionEpsilon
          cosineEpsilon sineEpsilon ⊆
      (nonAmplitudeEnvironmentTuple t t) ⁻¹'
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := t) (r := t) (M := M) x y (d / (2 * 3 ^ 5)) trigonometricFiveTests := by
  intro z hz
  change d / (2 * 3 ^ 5) ≤
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
      (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
        (nonAmplitudeEnvironmentTuple t t z))
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
        (nonAmplitudeEnvironmentTuple t t z)) trigonometricFiveTests).det
  exact frozenHiddenTaylorCosineKernelAdaptedActualSectionGram_det_half_lower_of_mem
    ht M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
      hcenter hsmall ((mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hz.1.1)
      hz.1.2 hz.2 hdet (by simpa only using hbudget)

/-- The complement probability of the measurable literal actual-section determinant event is
bounded by the explicit source, cosine-image, and weighted-sine raw failure ledger. -/
theorem measure_map_actualSectionAdaptedGramCompactifiedDetEvent_compl_le
    {t N sectionN : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    (hsectionN : 0 < sectionN) (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon)
    (hcenter : 1 ≤ ((t : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError t t M H ≤ 1)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t N tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t N tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    ((initializationProbabilitySpace t t :
        Measure (InitializationCoordinate t t → ℝ)).map
      (nonAmplitudeEnvironmentTuple t t))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := t) (r := t) (M := M) x y (d / (2 * 3 ^ 5)) trigonometricFiveTests)ᶜ ≤
      ENNReal.ofReal (((sectionN + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((t : ℝ) * sectionEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          t t N M B A W H deviation tau cosineEpsilon)ᶜ +
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin t,
            boundedIntervalSubgaussianVariance 0 ((t : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate t t → ℝ) := initializationProbabilitySpace t t
  let D := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
    (n := t) (r := t) (M := M) x y (d / (2 * 3 ^ 5)) trigonometricFiveTests
  let R := initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent
    t t sectionN N M t B A W H deviation tau x y sectionEpsilon
      cosineEpsilon sineEpsilon
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple t t) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate t t)
  have hD : MeasurableSet D := by
    dsimp only [D]
    exact
      measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        x y (d / (2 * 3 ^ 5)) trigonometricFiveTests
  have hsubset : R ⊆ (nonAmplitudeEnvironmentTuple t t) ⁻¹' D := by
    dsimp only [R, D]
    exact
      initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent_subset_preimage_detEvent
        ht M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
          hcenter hsmall hdet hbudget
  calc
    (μ.map (nonAmplitudeEnvironmentTuple t t)) Dᶜ =
        μ ((nonAmplitudeEnvironmentTuple t t) ⁻¹' Dᶜ) := by
      rw [Measure.map_apply hEnvironment hD.compl]
    _ ≤ μ Rᶜ := by
      apply measure_mono
      intro z hz hR
      exact hz (hsubset hR)
    _ ≤ _ := by
      simpa only [μ, R] using
        (measure_initializationFrozenHiddenTaylorAdaptedRawSufficientGoodEvent_compl_le
          N M t B A W H deviation tau x y sectionEpsilon cosineEpsilon ht hsectionN
            hsectionEpsilon hsineEpsilon)

end

end MMNNTrain
