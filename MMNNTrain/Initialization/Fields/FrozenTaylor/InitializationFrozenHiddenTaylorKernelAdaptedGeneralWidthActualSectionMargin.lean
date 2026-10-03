import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentCompactifiedChordCompactSection
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedCompactSectionPerturbation
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthReferenceComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGramDeterminantTransfer
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedSectionCongruence
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedQuantitativeMargin

/-!
# General-width margin for the actual compactified section

This transfers the independent-width finite triple-kernel reference margin to
the literal environment-dependent compactified section.  It combines the
section perturbation, the general `n,r` stochastic comparison, five-by-five
determinant stability, and the determinant-to-fifth-singular-value bridge.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem ae_normalizedIntervalMeasure_mem_sourceIcc_generalWidth :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- The literal section Gram is entrywise close to one third of the general
finite triple-kernel reference matrix. -/
theorem
    abs_frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionGram_sub_third_triple_le_of_mem
    {n r N sectionN : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉
      initializationCompactifiedChordSourceUniformTailEvent
        n r sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r N M B A W H deviation tau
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
          initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
            n r (uniformSineFeatureLimitCompactifiedChordCompactSection x y) i j| ≤
      2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
        (2 * (cosineEpsilon + 2 *
            (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau))) +
          (sineEpsilon +
            (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau)))) / 3 := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let v := nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y e
  let w := uniformSineFeatureLimitCompactifiedChordCompactSection x y
  let sectionError := sectionEpsilon + 4 / (sectionN : ℝ)
  let rho :=
    (2 * (cosineEpsilon + 2 *
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau))) +
      (sineEpsilon +
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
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
  have hae :
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y e =ᵐ[
        normalizedIntervalMeasure] uniformSineFeatureCompactDensityExtension v := by
    filter_upwards [ae_normalizedIntervalMeasure_mem_sourceIcc_generalWidth] with s hs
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
              n r w i j| ≤ rho := by
    exact
      abs_frozenHiddenTaylorKernelAdaptedGram_sub_generalTriple_le_of_mem
        hn M B A W H deviation tau w hw cosineEpsilon sineEpsilon
          hcenter hsmall hgood i j
  rw [hactualEq]
  exact (abs_sub_le _ _ _).trans (add_le_add hsectionCompare href)

/-- Determinant stability transfers a general finite-reference determinant
floor to the actual compactified-section Gram. -/
theorem frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionGram_det_lower_of_mem
    {n r N sectionN : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉
      initializationCompactifiedChordSourceUniformTailEvent
        n r sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r N M B A W H deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det) :
    let rho :=
      2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
        (2 * (cosineEpsilon + 2 *
            (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau))) +
          (sineEpsilon +
            (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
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
  let T := initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v
  let R : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • T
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
          (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau))) +
        (sineEpsilon +
          (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau)))) / 3
  have hclose (i j : Fin 5) : |G i j - R i j| ≤ rho := by
    dsimp only [G, R, T, v, rho]
    change |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        trigonometricFiveTests i j -
      (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
          (uniformSineFeatureLimitCompactifiedChordCompactSection x y) i j| ≤ _
    exact
      abs_frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionGram_sub_third_triple_le_of_mem
        hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon
          hcenter hsmall hfrequency hsection hgood i j
  have hrho : 0 ≤ rho :=
    (abs_nonneg (G 0 0 - R 0 0)).trans (hclose 0 0)
  have hv : ‖v‖ ≤ 1 :=
    norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y
  have hRone (i j : Fin 5) : |R i j| ≤ 1 := by
    have hrefNorm (q : Fin 5) :
        ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q‖ ≤ 1 :=
      norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2General_le_one
        n r v hv q
    have hop :
        ‖initializationGaussianChordReferenceKernelOperator n r
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v i)‖ ≤ 1 := by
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
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v j)| ≤ 1 := by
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
      _ ≤ rho + 1 := add_le_add (hclose i j) (hRone i j)
      _ = 1 + rho := by ring
  have hdetR : d / 3 ^ 5 ≤ R.det := by
    dsimp only [R]
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin]
    dsimp only [T, v] at hdet ⊢
    norm_num at hdet ⊢
    linarith
  change d / 3 ^ 5 - 600 * rho * (1 + rho) ^ 4 ≤ G.det
  exact det_lower_of_entrywise_abs_le R G (by linarith) hrho hR hG hclose hdetR

/-- Under the explicit half-margin budget, the actual Gram retains half of
the scaled finite-reference determinant floor. -/
theorem frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionGram_det_half_lower_of_mem
    {n r N sectionN : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉ initializationCompactifiedChordSourceUniformTailEvent
      n r sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r N M B A W H deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r N tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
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
  have htransfer :=
    frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionGram_det_lower_of_mem
      hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
        hcenter hsmall hfrequency hsection hgood hdet
  dsimp only at htransfer hbudget
  linarith

/-- The determinant half-margin and an explicit `sigma ^ 2` budget give the
fifth singular-value lower bound for the literal general-width section. -/
theorem
    frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionAnalysisMap_singularValue_four_lower
    {n r N sectionN : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d sigma : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hd : 0 < d)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hsection : z ∉ initializationCompactifiedChordSourceUniformTailEvent
      n r sectionN x y sectionEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r N M B A W H deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r N tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r N tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ (d / (2 * 3 ^ 5)) / 5 ^ 4) :
    sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        trigonometricFiveTests) 4 := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let v := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  let hv := continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  have hdetActual :
      d / (2 * 3 ^ 5) ≤
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e v hv trigonometricFiveTests).det :=
    frozenHiddenTaylorCosineKernelAdaptedGeneralWidthActualSectionGram_det_half_lower_of_mem
      hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
        hcenter hsmall hfrequency hsection hgood hdet hbudget
  have hsectionUnit : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |v s| ≤ 1 := by
    intro s _hs
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
      hn e hfrequency x y s
  have hdelta : 0 < d / (2 * 3 ^ 5) := div_pos hd (by norm_num)
  exact
    frozenHiddenTaylorConditionalCosineKernelAdaptedFiveAnalysisMap_singularValue_four_lower_of_det
      hn e v hv hsectionUnit hdelta hdetActual hsigma hsigmaSq

end

end MMNNTrain
