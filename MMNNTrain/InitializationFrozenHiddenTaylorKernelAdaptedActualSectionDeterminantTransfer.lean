import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedActualSectionReferenceComparison
import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedGramDeterminantTransfer

/-!
# Determinant transfer for the actual compactified section

The actual environment-dependent compactified chord contributes the additional
entry error `2 * (sectionEpsilon + 4 / sectionN) / 3`.  Adding this to the
existing empirical-to-reference error and applying five-by-five determinant
stability preserves the exact initialized-amplitude scaling `3 ^ 5`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Entrywise comparison with the scaled finite triple reference transfers a
determinant floor to the actual environment-dependent compactified-section
Gram. -/
theorem frozenHiddenTaylorCosineKernelAdaptedActualSectionGram_det_lower_of_mem
    {t N sectionN : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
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
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det) :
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
    d / 3 ^ 5 - 600 * rho * (1 + rho) ^ 4 ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
        (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        trigonometricFiveTests).det := by
  dsimp only
  let v := uniformSineFeatureLimitCompactifiedChordCompactSection x y
  let T := initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v
  let R : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • T
  let G := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
    (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
      (nonAmplitudeEnvironmentTuple t t z))
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
      (nonAmplitudeEnvironmentTuple t t z))
    trigonometricFiveTests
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
  have hclose (i j : Fin 5) : |G i j - R i j| ≤ rho := by
    dsimp only [G, R, T, v, rho]
    change |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (nonAmplitudeEnvironmentTuple t t z)
        (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        trigonometricFiveTests i j -
      (1 / 3 : ℝ) * initializationGaussianChordReferenceTripleKernelFiveTestMatrix
        t (uniformSineFeatureLimitCompactifiedChordCompactSection x y) i j| ≤ _
    exact
      abs_frozenHiddenTaylorCosineKernelAdaptedActualSectionGram_sub_third_triple_le_of_mem
        ht M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon
          hcenter hsmall hfrequency hsection hgood i j
  have hrho : 0 ≤ rho :=
    (abs_nonneg (G 0 0 - R 0 0)).trans (hclose 0 0)
  have hv : ‖v‖ ≤ 1 := by
    exact norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y
  have hRone (i j : Fin 5) : |R i j| ≤ 1 := by
    have hrefNorm (q : Fin 5) :
        ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v q‖ ≤ 1 :=
      norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2_le_one t v hv q
    have hop :
        ‖initializationGaussianChordReferenceKernelOperator t t
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)‖ ≤ 1 := by
      calc
        ‖initializationGaussianChordReferenceKernelOperator t t
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)‖ ≤
            ‖initializationGaussianChordReferenceKernelOperator t t‖ *
              ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i‖ :=
          (initializationGaussianChordReferenceKernelOperator t t).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul
          (initializationGaussianChordReferenceKernelOperator_norm_le t t)
          (hrefNorm i) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hinner :
        |inner ℝ
            (initializationGaussianChordReferenceKernelOperator t t
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j)| ≤ 1 := by
      calc
        |inner ℝ
            (initializationGaussianChordReferenceKernelOperator t t
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j)| ≤
            ‖initializationGaussianChordReferenceKernelOperator t t
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)‖ *
              ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hop (hrefNorm j) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have heq :
        inner ℝ
            (initializationGaussianChordReferenceKernelOperator t t
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j) =
          T i j := by
      have h :=
        third_inner_initializationGaussianChordReferenceKernelOperator_weightedFiveTest_eq
          t v i j
      dsimp only [T]
      linarith
    change |(1 / 3 : ℝ) * T i j| ≤ 1
    rw [← heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    nlinarith [abs_nonneg (inner ℝ
      (initializationGaussianChordReferenceKernelOperator t t
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j))]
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

/-- If the determinant-stability loss, including the compactified-section
error, consumes at most half of the scaled finite reference margin, the
actual adapted Gram retains the other half. -/
theorem frozenHiddenTaylorCosineKernelAdaptedActualSectionGram_det_half_lower_of_mem
    {t N sectionN : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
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
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      600 *
        (2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t N tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    t t N tau)))) / 3) *
        (1 +
          (2 * (sectionEpsilon + 4 / (sectionN : ℝ)) / 3 +
            (2 * (cosineEpsilon + 2 *
                (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                  (deviation +
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                      t t N tau))) +
              (sineEpsilon +
                (initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
                  (deviation +
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                      t t N tau)))) / 3)) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    d / (2 * 3 ^ 5) ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
        (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        trigonometricFiveTests).det := by
  have htransfer :=
    frozenHiddenTaylorCosineKernelAdaptedActualSectionGram_det_lower_of_mem
      ht M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
        hcenter hsmall hfrequency hsection hgood hdet
  dsimp only at htransfer
  linarith

end

end MMNNTrain
