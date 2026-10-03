import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGramReferenceComparison
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrixUniformMargin

/-!
# Determinant transfer for the empirical kernel-adapted Gram

The entrywise empirical-to-reference comparison transfers the uniform finite
triple-kernel determinant margin to the literal adapted Gram.  The factor
`3 ^ 5` is the determinant scaling contributed by the initialized-amplitude
factor `1 / 3` in each of the five rows.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

/-- The uniform finite triple-kernel determinant margin, after applying the
initialized-amplitude factor `1 / 3` entrywise. -/
theorem exists_pos_eventually_uniform_third_compactifiedTripleKernelFiveTestMatrix_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d / 3 ^ 5 ≤
          ((1 / 3 : ℝ) • initializationGaussianChordReferenceTripleKernelFiveTestMatrix t
            (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  obtain ⟨d, hd, hmargin⟩ :=
    exists_pos_eventually_uniform_compactifiedTripleKernelFiveTestMatrix_det_lower
  refine ⟨d, hd, ?_⟩
  filter_upwards [hmargin] with t ht
  intro xy
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin]
  norm_num
  nlinarith [ht xy]

/-- An entrywise error `rho` transfers a determinant floor `d` for the finite
triple reference to the empirical adapted Gram, with the exact `3 ^ 5`
reference scaling and the standard five-by-five determinant stability loss. -/
theorem frozenHiddenTaylorCosineKernelAdaptedAnalysisGram_det_lower_of_mem
    {t N : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (cosineEpsilon sineEpsilon d : ℝ)
    {z : InitializationCoordinate t t → ℝ}
    (hcenter : 1 ≤ ((t : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError t t M H ≤ 1)
    (hgood : z ∈ initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
      t t N M t B A W H deviation tau v cosineEpsilon sineEpsilon)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v).det) :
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
    d / 3 ^ 5 - 600 * rho * (1 + rho) ^ 4 ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
        (uniformSineFeatureCompactDensityExtension v)
        (continuous_uniformSineFeatureCompactDensityExtension v)
        trigonometricFiveTests).det := by
  dsimp only
  let T := initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v
  let R : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • T
  let G := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
    (uniformSineFeatureCompactDensityExtension v)
    (continuous_uniformSineFeatureCompactDensityExtension v)
    trigonometricFiveTests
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
  have hclose (i j : Fin 5) : |G i j - R i j| ≤ rho := by
    dsimp only [G, R, T, rho]
    change |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (nonAmplitudeEnvironmentTuple t t z)
        (uniformSineFeatureCompactDensityExtension v)
        (continuous_uniformSineFeatureCompactDensityExtension v)
        trigonometricFiveTests i j -
      (1 / 3 : ℝ) * initializationGaussianChordReferenceTripleKernelFiveTestMatrix
        t v i j| ≤ _
    exact
      abs_frozenHiddenTaylorCosineKernelAdaptedAnalysisGram_sub_third_triple_le_of_mem
        ht M B A W H deviation tau v hv cosineEpsilon sineEpsilon hcenter hsmall hgood i j
  have hrho : 0 ≤ rho :=
    (abs_nonneg (G 0 0 - R 0 0)).trans (hclose 0 0)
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
        _ ≤ (1 * 1) := mul_le_mul hop (hrefNorm j) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hthird : |(1 / 3 : ℝ) * T i j| ≤ 1 := by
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
      rw [← heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      nlinarith [abs_nonneg (inner ℝ
        (initializationGaussianChordReferenceKernelOperator t t
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j))]
    change |(1 / 3 : ℝ) * T i j| ≤ 1
    exact hthird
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
    dsimp only [T] at hdet ⊢
    norm_num at hdet ⊢
    linarith
  change d / 3 ^ 5 - 600 * rho * (1 + rho) ^ 4 ≤ G.det
  exact det_lower_of_entrywise_abs_le R G (by linarith) hrho hR hG hclose hdetR

/-- If the determinant-stability loss uses at most half of the scaled finite
reference margin, the empirical adapted Gram retains half of that margin. -/
theorem frozenHiddenTaylorCosineKernelAdaptedAnalysisGram_det_half_lower_of_mem
    {t N : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (cosineEpsilon sineEpsilon d : ℝ)
    {z : InitializationCoordinate t t → ℝ}
    (hcenter : 1 ≤ ((t : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError t t M H ≤ 1)
    (hgood : z ∈ initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
      t t N M t B A W H deviation tau v cosineEpsilon sineEpsilon)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v).det)
    (hbudget :
      600 *
        ((2 * (cosineEpsilon + 2 *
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
          ((2 * (cosineEpsilon + 2 *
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
        (uniformSineFeatureCompactDensityExtension v)
        (continuous_uniformSineFeatureCompactDensityExtension v)
        trigonometricFiveTests).det := by
  have htransfer :=
    frozenHiddenTaylorCosineKernelAdaptedAnalysisGram_det_lower_of_mem
      ht M B A W H deviation tau v hv cosineEpsilon sineEpsilon d hcenter hsmall hgood hdet
  dsimp only at htransfer
  linarith

end

end MMNNTrain
