import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScaledFactorialAdaptedGramComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthActualSectionMargin

/-!
# Calibrated adapted Gram on the literal compactified section

The section perturbation is independent of the factorial calibration. This
module combines it with the scaled-event general-width Gram comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal adapted Gram is entrywise close to one third of the finite
triple-kernel reference under the calibrated event. -/
theorem abs_scaledFactorialActualSectionGram_sub_third_triple_le_of_mem
    {n r N sectionN : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon : ℝ)
    {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉ initializationCompactifiedChordSourceUniformTailEvent
      n r sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
      n r N M B A W H L deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon)
    (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))
          trigonometricFiveTests i j -
        (1 / 3 : ℝ) *
          initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
            (uniformSineFeatureLimitCompactifiedChordCompactSection x y) i j| ≤
      2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
        (2 * (cosineEpsilon + 2 *
            (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau))) +
          (sineEpsilon +
            (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau)))) / 3 := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let v := nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y e
  let w := uniformSineFeatureLimitCompactifiedChordCompactSection x y
  let sectionError := sectionEpsilon + 4 / (sectionN : ℝ)
  let rho :=
    (2 * (cosineEpsilon + 2 *
        (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau))) +
      (sineEpsilon +
        (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau)))) / 3
  have hv : ‖v‖ ≤ 1 :=
    norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_le_one
      hn e hfrequency x y
  have hw : ‖w‖ ≤ 1 :=
    norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y
  have hvw : ‖v - w‖ ≤ sectionError :=
    norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_sub_limit_le_of_not_mem
      x y sectionEpsilon z hsection
  have hsectionError : 0 ≤ sectionError := (norm_nonneg (v - w)).trans hvw
  have haeSource : ∀ᵐ s ∂normalizedIntervalMeasure, s ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hae :
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y e =ᵐ[
        normalizedIntervalMeasure] uniformSineFeatureCompactDensityExtension v := by
    filter_upwards [haeSource] with s hs
    exact (uniformSineFeatureCompactDensityExtension_environmentCompactifiedChord_eq
      n r x y e s hs).symm
  have hactualEq :
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          trigonometricFiveTests =
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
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
            (n := n) (r := r) (M := M) e
            (uniformSineFeatureCompactDensityExtension v)
            (continuous_uniformSineFeatureCompactDensityExtension v)
            trigonometricFiveTests i j -
          frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := n) (r := r) (M := M) e
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w)
            trigonometricFiveTests i j| ≤ 2 * sectionError / 3 := by
    exact
      (abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_le_section
        hn e v w hv hw trigonometricFiveTests hphi i j).trans (by gcongr)
  have href :
      |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := n) (r := r) (M := M) e
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w)
            trigonometricFiveTests i j -
          (1 / 3 : ℝ) *
            initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
              n r w i j| ≤ rho :=
    abs_frozenHiddenTaylorAdaptedGram_sub_generalTriple_le_of_scaledGoodEvent
      hn M B A W H deviation tau w hw cosineEpsilon sineEpsilon
        hL hcenter hsmall hgood i j
  rw [hactualEq]
  exact (abs_sub_le _ _ _).trans (add_le_add hsectionCompare href)

/-- A reusable determinant transfer from any entrywise approximation to the
general finite triple-kernel reference. -/
theorem generalTripleReference_det_lower_of_entrywise_close
    (n r : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (G : Matrix (Fin 5) (Fin 5) ℝ) {d rho : ℝ}
    (hdet : d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
      n r v).det)
    (hclose : ∀ i j : Fin 5,
      |G i j - (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j| ≤
        rho) :
    d / 3 ^ 5 - 600 * rho * (1 + rho) ^ 4 ≤ G.det := by
  let T := initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v
  let R : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • T
  have hcloseR (i j : Fin 5) : |G i j - R i j| ≤ rho := hclose i j
  have hrho : 0 ≤ rho :=
    (abs_nonneg (G 0 0 - R 0 0)).trans (hcloseR 0 0)
  have hRone (i j : Fin 5) : |R i j| ≤ 1 := by
    have hrefNorm (q : Fin 5) :
        ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q‖ ≤ 1 :=
      norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2General_le_one
        n r v hv q
    have hop :
        ‖initializationGaussianChordReferenceKernelOperator n r
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i)‖ ≤
          1 := by
      calc
        _ ≤ ‖initializationGaussianChordReferenceKernelOperator n r‖ *
              ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i‖ :=
          (initializationGaussianChordReferenceKernelOperator n r).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul
          (initializationGaussianChordReferenceKernelOperator_norm_le n r)
          (hrefNorm i) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hinner :
        |inner ℝ
            (initializationGaussianChordReferenceKernelOperator n r
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j)| ≤
          1 := by
      calc
        _ ≤ ‖initializationGaussianChordReferenceKernelOperator n r
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i)‖ *
              ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hop (hrefNorm j) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have heq :
        inner ℝ
            (initializationGaussianChordReferenceKernelOperator n r
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j) =
          T i j := by
      have h :=
        third_inner_initializationGaussianChordReferenceKernelOperator_generalWeighted_eq
          n r v i j
      dsimp only [T]
      linarith
    change |(1 / 3 : ℝ) * T i j| ≤ 1
    rw [← heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    nlinarith [abs_nonneg (inner ℝ
      (initializationGaussianChordReferenceKernelOperator n r
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i))
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j))]
  have hR (i j : Fin 5) : |R i j| ≤ 1 + rho :=
    (hRone i j).trans (by linarith)
  have hG (i j : Fin 5) : |G i j| ≤ 1 + rho := by
    calc
      |G i j| = |(G i j - R i j) + R i j| := by ring_nf
      _ ≤ |G i j - R i j| + |R i j| := abs_add_le _ _
      _ ≤ rho + 1 := add_le_add (hcloseR i j) (hRone i j)
      _ = 1 + rho := by ring
  have hdetR : d / 3 ^ 5 ≤ R.det := by
    dsimp only [R]
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin]
    dsimp only [T] at hdet ⊢
    norm_num at hdet ⊢
    linarith
  exact det_lower_of_entrywise_abs_le R G (by linarith) hrho hR hG hcloseR hdetR

/-- The calibrated event transfers the general finite-reference determinant
floor to the literal environment-dependent section. -/
theorem scaledFactorialActualSectionGram_det_lower_of_mem
    {n r N sectionN : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉ initializationCompactifiedChordSourceUniformTailEvent
      n r sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
      n r N M B A W H L deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det) :
    let rho :=
      2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
        (2 * (cosineEpsilon + 2 *
            (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau))) +
          (sineEpsilon +
            (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau)))) / 3
    d / 3 ^ 5 - 600 * rho * (1 + rho) ^ 4 ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        trigonometricFiveTests).det := by
  dsimp only
  let v := uniformSineFeatureLimitCompactifiedChordCompactSection x y
  let G := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r z))
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r z))
    trigonometricFiveTests
  let rho :=
    2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
      (2 * (cosineEpsilon + 2 *
          (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau))) +
        (sineEpsilon +
          (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau)))) / 3
  have hv : ‖v‖ ≤ 1 :=
    norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y
  have hclose (i j : Fin 5) :
      |G i j - (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j| ≤
        rho := by
    dsimp only [G, v, rho]
    exact abs_scaledFactorialActualSectionGram_sub_third_triple_le_of_mem
      hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon
        hL hcenter hsmall hfrequency hsection hgood i j
  exact generalTripleReference_det_lower_of_entrywise_close n r v hv G hdet hclose

/-- If the calibrated error uses at most half the finite-reference margin,
the literal actual-section Gram retains the other half. -/
theorem scaledFactorialActualSectionGram_det_half_lower_of_mem
    {n r N sectionN : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉ initializationCompactifiedChordSourceUniformTailEvent
      n r sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
      n r N M B A W H L deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r N tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r N tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    d / (2 * 3 ^ 5) ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        trigonometricFiveTests).det := by
  have htransfer := scaledFactorialActualSectionGram_det_lower_of_mem
    hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
      hL hcenter hsmall hfrequency hsection hgood hdet
  dsimp only at htransfer hbudget
  linarith

end

end MMNNTrain
