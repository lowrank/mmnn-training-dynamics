import MMNNTrain.InitializationEnvironmentCompactifiedChordCompactSection
import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedCompactSectionPerturbation
import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedGramReferenceComparison
import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedSectionCongruence

/-!
# Actual compactified section versus the finite triple reference

This inserts the environment-dependent compactified chord section into the
kernel-adapted Gram comparison.  The only new loss is the sharp compact-section
multiplier perturbation `2 * sectionError / 3`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem ae_normalizedIntervalMeasure_mem_sourceIcc :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- On the section-tail complement and the stochastic kernel comparison
event, the literal environment-dependent adapted Gram is entrywise close to
the scaled deterministic finite triple-kernel matrix. -/
theorem
    abs_frozenHiddenTaylorCosineKernelAdaptedActualSectionGram_sub_third_triple_le_of_mem
    {t N sectionN : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon : ℝ)
    {z : InitializationCoordinate t t → ℝ}
    (hcenter : 1 ≤ ((t : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError t t M H ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple t t z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent t t)
    (hsection : z ∉
      initializationCompactifiedChordSourceUniformTailEvent
        t t sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
      t t N M t B A W H deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon)
    (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
          (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
            (nonAmplitudeEnvironmentTuple t t z))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
            (nonAmplitudeEnvironmentTuple t t z))
          trigonometricFiveTests i j -
        (1 / 3 : ℝ) * initializationGaussianChordReferenceTripleKernelFiveTestMatrix
          t (uniformSineFeatureLimitCompactifiedChordCompactSection x y) i j| ≤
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
                  t t N tau)))) / 3 := by
  let e := nonAmplitudeEnvironmentTuple t t z
  let v := nonAmplitudeEnvironmentCompactifiedChordCompactSection t t x y e
  let w := uniformSineFeatureLimitCompactifiedChordCompactSection x y
  let sectionError := sectionEpsilon + 4 / (sectionN : ℝ)
  let rho :=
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
  have hv : ‖v‖ ≤ 1 := by
    exact norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_le_one
      ht e hfrequency x y
  have hw : ‖w‖ ≤ 1 := by
    exact norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y
  have hvw : ‖v - w‖ ≤ sectionError := by
    exact
      norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_sub_limit_le_of_not_mem
        x y sectionEpsilon z hsection
  have hsectionError : 0 ≤ sectionError := (norm_nonneg (v - w)).trans hvw
  have hae :
      nonAmplitudeEnvironmentCompactifiedChordSection t t x y e =ᵐ[
        normalizedIntervalMeasure] uniformSineFeatureCompactDensityExtension v := by
    filter_upwards [ae_normalizedIntervalMeasure_mem_sourceIcc] with s hs
    exact (uniformSineFeatureCompactDensityExtension_environmentCompactifiedChord_eq
      t t x y e s hs).symm
  have hactualEq :
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := t) (r := t) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection t t x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y e)
          trigonometricFiveTests =
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := t) (r := t) (M := M) e
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v)
          trigonometricFiveTests :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_eq_of_ae_eq
      e _ _ _ _ hae trigonometricFiveTests
  have hphi : ∀ q : Fin 5, ‖trigonometricFiveTests q‖ ≤ 1 := by
    intro q
    simpa only [trigonometricFiveTests] using
      (orthonormal_trigonometricFiveTests.norm_eq_one q).le
  have hsectionCompare :
      |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := t) (r := t) (M := M) e
            (uniformSineFeatureCompactDensityExtension v)
            (continuous_uniformSineFeatureCompactDensityExtension v)
            trigonometricFiveTests i j -
          frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := t) (r := t) (M := M) e
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w)
            trigonometricFiveTests i j| ≤ 2 * sectionError / 3 := by
    exact
      (abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_le_section
        ht e v w hv hw trigonometricFiveTests hphi i j).trans (by
          gcongr)
  have href :
      |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := t) (r := t) (M := M) e
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w)
            trigonometricFiveTests i j -
          (1 / 3 : ℝ) * initializationGaussianChordReferenceTripleKernelFiveTestMatrix
            t w i j| ≤ rho := by
    exact
      abs_frozenHiddenTaylorCosineKernelAdaptedAnalysisGram_sub_third_triple_le_of_mem
        ht M B A W H deviation tau w hw cosineEpsilon sineEpsilon
          hcenter hsmall hgood i j
  rw [hactualEq]
  exact (abs_sub_le _ _ _).trans (add_le_add hsectionCompare href)

end

end MMNNTrain
