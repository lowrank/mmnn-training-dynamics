import MMNNTrain.Initialization.Fields.Score.InitializationPointKernelConditionalEnergyDeterminantBridge
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScaledFactorialAdaptedGramComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPointChartReferenceMarginSchedule
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialBudgetSlack
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialExplicitBudget
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialChargeReal
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialScheduledTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyRescaledTail
import MMNNTrain.Paper.SurrogateFiveNondegeneracy

/-!
# Scaled-factorial margin event for the literal point chart

The point-score route needs the literal point section, whose finite-width
kernel contains a `1 / n` bias and whose norm is at most two.  This module
keeps that term in the transfer estimate, but replaces the unschedulable
unscaled cosine-image event by the existing `q / 8` scaled-factorial event.
The only grid-dependent charge left in the shared-event ledger is the finite
weighted-sine union.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

private theorem abs_third_inner_contraction_sub_le_delta
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1)
    (a a' b b' : E) {delta : ℝ} (hdelta : 0 ≤ delta)
    (ha : ‖a‖ ≤ 2) (hb' : ‖b'‖ ≤ 1)
    (haa' : ‖a - a'‖ ≤ delta) (hbb' : ‖b - b'‖ ≤ delta) :
    |(1 / 3 : ℝ) * inner ℝ (K a) b - (1 / 3 : ℝ) * inner ℝ (K a') b'| ≤ delta := by
  have hfirst : |inner ℝ (K a) (b - b')| ≤ 2 * delta := by
    calc
      |inner ℝ (K a) (b - b')| ≤ ‖K a‖ * ‖b - b'‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a‖) * ‖b - b'‖ := by gcongr; exact K.le_opNorm a
      _ ≤ (1 * 2) * delta := by gcongr
      _ = 2 * delta := by ring
  have hsecond : |inner ℝ (K (a - a')) b'| ≤ delta := by
    calc
      |inner ℝ (K (a - a')) b'| ≤ ‖K (a - a')‖ * ‖b'‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a - a'‖) * ‖b'‖ := by gcongr; exact K.le_opNorm _
      _ ≤ (1 * delta) * 1 := by gcongr
      _ = delta := by ring
  have hsum : |inner ℝ (K a) b - inner ℝ (K a') b'| ≤ 3 * delta := by
    calc
      _ = |inner ℝ (K a) (b - b') + inner ℝ (K (a - a')) b'| := by
        rw [map_sub, inner_sub_left, inner_sub_right]
        ring
      _ ≤ |inner ℝ (K a) (b - b')| + |inner ℝ (K (a - a')) b'| := abs_add_le _ _
      _ ≤ 2 * delta + delta := add_le_add hfirst hsecond
      _ = 3 * delta := by ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  nlinarith

/-- Changing a literal point section to its unit-norm limit changes one
normalized adapted-Gram entry by at most the section error.  The asymmetric
norm bounds (actual section `≤ 2`, limit section `≤ 1`) are essential here. -/
private theorem abs_pointAdaptedGram_sub_le_sectionDistance
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 1) {delta : ℝ}
    (hdelta : 0 ≤ delta) (hvw : ‖v - w‖ ≤ delta) (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v)
          trigonometricFiveTests i j -
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w)
          trigonometricFiveTests i j| ≤ delta := by
  let K := frozenHiddenTaylorConditionalSineCovariance n r M e
  let a (q : Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
      (trigonometricFiveTests q)
  let b (q : Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e w
      (trigonometricFiveTests q)
  have hphi (q : Fin 5) : ‖trigonometricFiveTests q‖ ≤ 1 := by
    simpa only [trigonometricFiveTests] using
      (orthonormal_trigonometricFiveTests.norm_eq_one q).le
  have hmultiplier (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
      ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf u)‖ ≤ ‖u‖ := by
    exact (sourceL2Multiplication_norm_le _).trans
      (norm_uniformSineFeatureCompactDensityLInf_le u)
  have ha (q : Fin 5) : ‖a q‖ ≤ 2 := by
    dsimp [a, frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage]
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ ‖v‖ * (1 * 1) := by
        gcongr
        · exact hmultiplier v
        · calc
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                (trigonometricFiveTests q)‖ ≤
                ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                  ‖trigonometricFiveTests q‖ :=
              (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
            _ ≤ 1 * 1 := mul_le_mul
              (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
              (hphi q) (norm_nonneg _) zero_le_one
      _ ≤ 2 := by simpa using hv
  have hb (q : Fin 5) : ‖b q‖ ≤ 1 := by
    dsimp [b, frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage]
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)).le_opNorm _
      _ ≤ ‖w‖ * (1 * 1) := by
        gcongr
        · exact hmultiplier w
        · calc
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                (trigonometricFiveTests q)‖ ≤
                ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                  ‖trigonometricFiveTests q‖ :=
              (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
            _ ≤ 1 * 1 := mul_le_mul
              (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
              (hphi q) (norm_nonneg _) zero_le_one
      _ ≤ 1 := by simpa using hw
  have hab (q : Fin 5) : ‖a q - b q‖ ≤ delta := by
    dsimp [a, b]
    calc
      _ ≤ ‖v - w‖ * ‖trigonometricFiveTests q‖ :=
        norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le
          hn e v w (trigonometricFiveTests q)
      _ ≤ delta * 1 := mul_le_mul hvw (hphi q) (norm_nonneg _) hdelta
      _ = delta := by ring
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator,
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator]
  exact abs_third_inner_contraction_sub_le_delta K
    (norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e)
    (a i) (b i) (a j) (b j) hdelta (ha i) (hb j) (hab i) (hab j)

/-- Literal point sections are close to the general finite triple reference
under the calibrated factorial/sine event.  The `1 / n` bias is retained. -/
theorem abs_frozenHiddenTaylorPointAdaptedGram_sub_third_triple_le_of_scaledMem
    {n r N M sourceN : ℕ} (hn : n ≠ 0) (hsourceN : 0 < sourceN)
    (B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ)
    (hxEpsilon : 0 ≤ xEpsilon)
    {z : InitializationCoordinate n r → ℝ} (x : ℝ)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hsection : z ∉ initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon)
    (hL : 1 ≤ L)
    (hgood : z ∈ initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
      n r N M B A W H L deviation tau
        (uniformSineFeatureLimitPointCompactSection x) cosineEpsilon sineEpsilon)
    (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x
              (nonAmplitudeEnvironmentTuple n r z)))
          (continuous_uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x
              (nonAmplitudeEnvironmentTuple n r z)))
          trigonometricFiveTests i j -
        (1 / 3 : ℝ) *
          initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
            (uniformSineFeatureLimitPointCompactSection x) i j| ≤
      xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ) +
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
  let v := nonAmplitudeEnvironmentPointKernelCompactSection n r x e
  let w := uniformSineFeatureLimitPointCompactSection x
  let sectionError := xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ)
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
  have hv : ‖v‖ ≤ 2 := norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e x
  have hw : ‖w‖ ≤ 1 := norm_uniformSineFeatureLimitPointCompactSection_le_one x
  have hvw : ‖v - w‖ ≤ sectionError :=
    norm_nonAmplitudeEnvironmentPointKernelCompactSection_sub_limit_le_of_not_mem
      hn hsourceN xEpsilon hxEpsilon z hx hsection
  have hdelta : 0 ≤ sectionError := by dsimp [sectionError]; positivity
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
            trigonometricFiveTests i j| ≤ sectionError := by
    exact abs_pointAdaptedGram_sub_le_sectionDistance hn e v w hv hw hdelta hvw i j
  have href :
      |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := n) (r := r) (M := M) e
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w)
            trigonometricFiveTests i j -
        (1 / 3 : ℝ) *
          initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i j| ≤ rho :=
    abs_frozenHiddenTaylorAdaptedGram_sub_generalTriple_le_of_scaledGoodEvent
      hn M B A W H deviation tau w hw cosineEpsilon sineEpsilon hL hcenter
      hsmall hgood i j
  change |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e
      (uniformSineFeatureCompactDensityExtension v)
      (continuous_uniformSineFeatureCompactDensityExtension v)
      trigonometricFiveTests i j - _| ≤ _
  calc
    _ ≤ sectionError + rho := (abs_sub_le _ _ _).trans
      (add_le_add hsectionCompare href)
    _ = _ := by dsimp [sectionError, rho]

/-- Scalar point-margin error, including the literal kernel bias and the
scaled-factorial cosine/sine comparison. -/
def initializationPointKernelScaledActualMarginError
    (n r sourceN referenceN M : ℕ)
    (H L deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ) : ℝ :=
  xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ) +
    (2 * (cosineEpsilon + 2 *
        (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r referenceN tau))) +
      (sineEpsilon +
        (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r referenceN tau)))) / 3

/-- Common event for a finite literal point-score grid.  The scaled cosine
event is paid once, while the weighted-sine charge is retained per score node. -/
def initializationPointKernelScaledActualMarginGoodEvent
    (n r sourceN referenceN M : ℕ)
    (B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ)
    {m : ℕ} (grid : Fin m → ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  allInnerFrequencyUnitEvent n r ∩
    ((initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon)ᶜ ∩
      (initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
        n r referenceN M B A W H L deviation tau cosineEpsilon ∩
        (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
            n r M (uniformSineFeatureLimitPointCompactSection (grid j)) sineEpsilon)ᶜ))

/-- Failure ledger for the shared point-grid margin event: source-square tail,
one scaled cosine/factorial event, and the explicit finite score-grid sine sum. -/
theorem measure_initializationPointKernelScaledActualMarginGoodEvent_compl_le
    {n r sourceN referenceN M m : ℕ} (hn : n ≠ 0)
    (B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ)
    (hsourceN : 0 < sourceN) (hxEpsilon : 0 ≤ xEpsilon)
    (hcosineEpsilon : 0 < cosineEpsilon) (hsineEpsilon : 0 ≤ sineEpsilon)
    (grid : Fin m → ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPointKernelScaledActualMarginGoodEvent n r sourceN referenceN M
        B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon grid)ᶜ ≤
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
          n r referenceN M B A W H L deviation tau cosineEpsilon)ᶜ +
      ∑ j : Fin m, ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := allInnerFrequencyUnitEvent n r
  let P := initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon
  let C := initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
    n r referenceN M B A W H L deviation tau cosineEpsilon
  let bad (j : Fin m) :=
    initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
      n r M (uniformSineFeatureLimitPointCompactSection (grid j)) sineEpsilon
  let Q := ⋃ j ∈ (Finset.univ : Finset (Fin m)), bad j
  let sineCharge := ∑ _ij : Fin 5 × Fin 5,
    4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))
  have hfrequency : μ Fᶜ = 0 := ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hpoint : μ P ≤ ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
      (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)))) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (initializationPointKernelSquareUniformTailEvent_measureReal_le
        hn hsourceN xEpsilon hxEpsilon)
  have hsine (j : Fin m) : μ (bad j) ≤ ENNReal.ofReal sineCharge := by
    dsimp [bad, sineCharge]
    exact measure_initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent_le
      M (uniformSineFeatureLimitPointCompactSection (grid j))
      (norm_uniformSineFeatureLimitPointCompactSection_le_one (grid j)) hsineEpsilon
  have hQ : μ Q ≤ ∑ j : Fin m, ENNReal.ofReal sineCharge := by
    calc
      μ Q ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), μ (bad j) := by
        simpa only [Q, bad] using measure_biUnion_finset_le
          (Finset.univ : Finset (Fin m)) bad
      _ ≤ ∑ j : Fin m, ENNReal.ofReal sineCharge := by
        exact Finset.sum_le_sum fun j _ ↦ hsine j
  have hPCQ : μ (P ∪ (Cᶜ ∪ Q)) ≤ μ P + (μ Cᶜ + μ Q) := by
    calc
      μ (P ∪ (Cᶜ ∪ Q)) ≤ μ P + μ (Cᶜ ∪ Q) :=
        measure_union_le (μ := μ) P (Cᶜ ∪ Q)
      _ ≤ μ P + (μ Cᶜ + μ Q) :=
        add_le_add_right (measure_union_le (μ := μ) Cᶜ Q) (μ P)
  change μ (F ∩ (Pᶜ ∩ (C ∩ Qᶜ)))ᶜ ≤ _
  rw [compl_inter, compl_inter, compl_inter, compl_compl, compl_compl]
  calc
    μ (Fᶜ ∪ (P ∪ (Cᶜ ∪ Q))) ≤ μ Fᶜ + μ (P ∪ (Cᶜ ∪ Q)) :=
      measure_union_le (μ := μ) _ _
    _ = μ (P ∪ (Cᶜ ∪ Q)) := by rw [hfrequency]; simp
    _ ≤ μ P + (μ Cᶜ + μ Q) := hPCQ
    _ ≤ ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
          (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
            (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
              boundedIntervalSubgaussianVariance (-1) 1)))) +
        (μ Cᶜ + ∑ j : Fin m, ENNReal.ofReal sineCharge) := by
      exact add_le_add hpoint (add_le_add_right hQ (μ Cᶜ))
    _ = _ := by rw [add_assoc]

/-- The common event implies the determinant-environment margin consumed by
the literal point-score conditional-energy route. -/
theorem initializationPointKernelScaledActualMarginGoodEvent_subset_preimage_detEnvironmentGoodSet
    {n r m sourceN referenceN M : ℕ}
    (hn : n ≠ 0) (hsourceN : 0 < sourceN)
    (B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon d biasCap : ℝ)
    (hxEpsilon : 0 ≤ xEpsilon) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L ≤ 1)
    (hL : 1 ≤ L) (hd : 0 < d)
    (hdetRef : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitPointCompactSection x)).det)
    (hbudget : 600 * initializationPointKernelScaledActualMarginError n r sourceN
        referenceN M H L deviation tau xEpsilon cosineEpsilon sineEpsilon *
      (1 + initializationPointKernelScaledActualMarginError n r sourceN referenceN M H L
        deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hBcap : B ≤ biasCap) (grid : Fin m → ℝ)
    (hgridIcc : ∀ j, grid j ∈ Set.Icc (-1 : ℝ) 1) :
      initializationPointKernelScaledActualMarginGoodEvent n r sourceN referenceN M
        B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon grid ⊆
    (nonAmplitudeEnvironmentTuple n r) ⁻¹'
      initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
        (n := n) (r := r) (m := m) (M := M)
        grid biasCap (d / (2 * 3 ^ 5)) := by
  intro z hz
  have hfrequencyRaw : z ∈ allInnerFrequencyUnitEvent n r := hz.1
  have htail : z ∉ initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon :=
    hz.2.1
  have hcosine : z ∈ initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
      n r referenceN M B A W H L deviation tau cosineEpsilon := hz.2.2.1
  have hnoSine (j : Fin m) : z ∉
      initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
        n r M (uniformSineFeatureLimitPointCompactSection (grid j)) sineEpsilon := by
    intro hbad
    exact hz.2.2.2 (Set.mem_iUnion.mpr ⟨j,
      Set.mem_iUnion.mpr ⟨Finset.mem_univ j, hbad⟩⟩)
  have hfullEntry : z ∈ fullEntryEvent n r B A W H := by
    rcases hcosine with ⟨hreference, _⟩
    rcases hreference with ⟨hfactorial, _⟩
    exact hfactorial.1
  have hbias : |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))| ≤ biasCap := by
    rw [outerWeightMatrixEnvironmentOutputBias_nonAmplitudeLift_eq_raw]
    have hdecoded : |(decodeInitialization z).2.outputBias| ≤ B :=
      (fullEntryEvent_decoded_outputBlock_bounds B A W H z hfullEntry).1
    rw [decodeInitialization_outputBias] at hdecoded
    exact hdecoded.trans hBcap
  have hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hfrequencyRaw
  have hdetAt (j : Fin m) : d / (2 * 3 ^ 5) ≤
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M
        (nonAmplitudeEnvironmentTuple n r z) (grid j)).det := by
    let w := uniformSineFeatureLimitPointCompactSection (grid j)
    let G := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M
      (nonAmplitudeEnvironmentTuple n r z) (grid j)
    have hnotSine : z ∉
        initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
          n r M w sineEpsilon := by
      simpa only [w] using hnoSine j
    have hjoint : z ∈ initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
        n r referenceN M B A W H L deviation tau w cosineEpsilon sineEpsilon := by
      change z ∈ initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
          n r referenceN M B A W H L deviation tau cosineEpsilon ∩
        (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
          n r M w sineEpsilon)ᶜ
      exact ⟨hcosine, hnotSine⟩
    have hclose (i k : Fin 5) : |G i k - (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i k| ≤
        initializationPointKernelScaledActualMarginError n r sourceN referenceN M H L
          deviation tau xEpsilon cosineEpsilon sineEpsilon := by
      have hpoint := abs_frozenHiddenTaylorPointAdaptedGram_sub_third_triple_le_of_scaledMem
        (n := n) (r := r) (N := referenceN) (M := M) (sourceN := sourceN)
        hn hsourceN B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon hxEpsilon
        (z := z) (grid j) hcenter hsmall hfrequency (hgridIcc j) htail hL hjoint i k
      simpa [G, w, initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram,
        initializationPointKernelScaledActualMarginError] using hpoint
    have hdetRefAt : d ≤
        (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w).det :=
      hdetRef (grid j) (hgridIcc j)
    have htransfer := generalTripleReference_det_lower_of_entrywise_close n r w
      (norm_uniformSineFeatureLimitPointCompactSection_le_one (grid j)) G hdetRefAt hclose
    have hbudget' : 600 * initializationPointKernelScaledActualMarginError n r sourceN
        referenceN M H L deviation tau xEpsilon cosineEpsilon sineEpsilon *
      (1 + initializationPointKernelScaledActualMarginError n r sourceN referenceN M H L
        deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5) := hbudget
    have hhalf : d / 3 ^ 5 - d / (2 * 3 ^ 5) = d / (2 * 3 ^ 5) := by ring
    rw [← hhalf]
    calc
      d / 3 ^ 5 - d / (2 * 3 ^ 5) ≤
          d / 3 ^ 5 - 600 * initializationPointKernelScaledActualMarginError n r
            sourceN referenceN M H L deviation tau xEpsilon cosineEpsilon sineEpsilon *
            (1 + initializationPointKernelScaledActualMarginError n r sourceN referenceN M H L
              deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 := by
        linarith [hbudget']
      _ ≤ G.det := by simpa only [G, w] using htransfer
  exact ⟨hbias, hdetAt⟩

/-- The pushed-forward bad determinant environment is controlled by the
scaled point-chart common-event ledger.  No per-row unscaled factorial tail
is present; only the finite score-grid sine sum remains node-dependent. -/
theorem measure_map_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet_compl_le_scaled
    {n r m sourceN referenceN M : ℕ}
    (hn : n ≠ 0) (hsourceN : 0 < sourceN)
    (B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon d biasCap : ℝ)
    (hxEpsilon : 0 ≤ xEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L ≤ 1)
    (hL : 1 ≤ L) (hd : 0 < d)
    (hdetRef : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitPointCompactSection x)).det)
    (hbudget : 600 * initializationPointKernelScaledActualMarginError n r sourceN
        referenceN M H L deviation tau xEpsilon cosineEpsilon sineEpsilon *
      (1 + initializationPointKernelScaledActualMarginError n r sourceN referenceN M H L
        deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hBcap : B ≤ biasCap) (grid : Fin m → ℝ)
    (hgridIcc : ∀ j, grid j ∈ Set.Icc (-1 : ℝ) 1) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
        (initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
          (n := n) (r := r) (m := m) (M := M)
          grid biasCap (d / (2 * 3 ^ 5)))ᶜ ≤
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
          n r referenceN M B A W H L deviation tau cosineEpsilon)ᶜ +
      ∑ j : Fin m, ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let C := initializationPointKernelScaledActualMarginGoodEvent n r sourceN referenceN M
    B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon grid
  let Dset := initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
    (n := n) (r := r) (m := m) (M := M) grid biasCap (d / (2 * 3 ^ 5))
  have hD : MeasurableSet Dset := by
    exact measurableSet_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
      (n := n) (r := r) (m := m) (M := M) grid biasCap _
  have hsubset : C ⊆ X ⁻¹' Dset := by
    exact initializationPointKernelScaledActualMarginGoodEvent_subset_preimage_detEnvironmentGoodSet
      hn hsourceN B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon d biasCap
      hxEpsilon hcenter hsmall hL hd hdetRef hbudget hBcap grid hgridIcc
  let hcond := initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  have hX : AEMeasurable X μ := hcond.aemeasurable_fst
  have hmap : μ (X ⁻¹' Dsetᶜ) = (μ.map X) Dsetᶜ := by
    rw [← Measure.map_apply_of_aemeasurable hX hD.compl]
  have hbadSubset : X ⁻¹' Dsetᶜ ⊆ Cᶜ := by
    intro z hz hC
    exact hz (hsubset hC)
  calc
    (μ.map X) Dsetᶜ = μ (X ⁻¹' Dsetᶜ) := hmap.symm
    _ ≤ μ Cᶜ := measure_mono hbadSubset
    _ ≤ _ := measure_initializationPointKernelScaledActualMarginGoodEvent_compl_le
      hn B A W H L deviation tau xEpsilon cosineEpsilon sineEpsilon
      hsourceN hxEpsilon hcosineEpsilon hsineEpsilon grid

/-- Direct manuscript-scale ledger for the pushed-forward determinant
environment.  This is the point-chart margin charge expected by the literal
point-score finite-grid splice. -/
theorem measure_map_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet_compl_le_relativeBand
    {n r sourceN referenceN M m : ℕ} (k : Fin n)
    (B A W H delta eta tau xEpsilon cosineEpsilon d biasCap : ℝ)
    (grid : Fin m → ℝ) {sineEpsilon q : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hsourceN : 0 < sourceN)
    (hrefN : 0 < referenceN) (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hxEpsilon : 0 ≤ xEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H
      (factorialCauchyAllOrderCalibrationAmplitude r (q / 8)) ≤ 1)
    (hL : 1 ≤ factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
    (hd : 0 < d)
    (hdetRef : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitPointCompactSection x)).det)
    (hbudget : 600 * initializationPointKernelScaledActualMarginError n r sourceN
        referenceN M H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta) tau xEpsilon cosineEpsilon sineEpsilon *
      (1 + initializationPointKernelScaledActualMarginError n r sourceN referenceN M H
        (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta) tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hBcap : B ≤ biasCap) (hgridIcc : ∀ j, grid j ∈ Set.Icc (-1 : ℝ) 1) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
        (initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
          (n := n) (r := r) (m := m) (M := M)
          grid biasCap (d / (2 * 3 ^ 5)))ᶜ ≤
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
        ENNReal.ofReal
          ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta) +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))) +
      ∑ j : Fin m, ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let C := initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
    n r referenceN M B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau cosineEpsilon
  have hmap := measure_map_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet_compl_le_scaled
    (n := n) (r := r) (m := m) (sourceN := sourceN)
    (referenceN := referenceN) (M := M)
    hn hsourceN B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau xEpsilon cosineEpsilon sineEpsilon d biasCap hxEpsilon
      hcosineEpsilon hsineEpsilon hcenter hsmall hL hd hdetRef hbudget hBcap grid hgridIcc
  have hcosine := measure_scaledFactorialCosineImageGoodEvent_compl_le_relativeBand
    (n := n) (r := r) (N := referenceN) (M := M) (q := q)
    k B A W H delta eta tau cosineEpsilon hn hr hrefN hq hq_le_one
      hB hA hW hH hdelta hdelta_lt_one hdelta_rank heta htau hcosineEpsilon
  calc
    _ ≤ ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)))) + μ Cᶜ +
        ∑ j : Fin m, ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
      simpa only [add_assoc] using hmap
    _ ≤ ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
          ENNReal.ofReal
            ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
                initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                  n r delta eta) +
              2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
          ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))) +
        ∑ j : Fin m, ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
      have hcosine' := hcosine
      exact add_le_add_left (add_le_add_right hcosine' _) _
    _ = _ := by simp

/-- Manuscript-calibrated point-grid ledger.  The cosine contribution is the
existing scaled-factorial relative-band bound, including its explicit
full-entry, `q / 8`, reference-tail, upper-energy, and cosine-image charges. -/
theorem measure_initializationPointKernelScaledActualMarginGoodEvent_compl_le_relativeBand
    {n r sourceN referenceN M m : ℕ} (k : Fin n)
    (B A W H delta eta tau xEpsilon cosineEpsilon : ℝ)
    (grid : Fin m → ℝ) {sineEpsilon q : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hsourceN : 0 < sourceN)
    (hrefN : 0 < referenceN) (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hxEpsilon : 0 ≤ xEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPointKernelScaledActualMarginGoodEvent n r sourceN referenceN M
        B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta) tau xEpsilon cosineEpsilon sineEpsilon grid)ᶜ ≤
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
        ENNReal.ofReal
          ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta) +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))) +
      ∑ j : Fin m, ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let C := initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
    n r referenceN M B A W H
      (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau cosineEpsilon
  let sineCharge := ∑ _ij : Fin 5 × Fin 5,
    4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))
  let pointCharge := ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
    (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
      (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1))))
  let cosineCharge := ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
    ENNReal.ofReal
      ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta) +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
    ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))
  have hscaled := measure_scaledFactorialCosineImageGoodEvent_compl_le_relativeBand
    (n := n) (r := r) (N := referenceN) (M := M) (q := q)
    k B A W H delta eta tau cosineEpsilon hn hr hrefN hq hq_le_one
      hB hA hW hH hdelta hdelta_lt_one hdelta_rank heta htau hcosineEpsilon
  have hgeneric := measure_initializationPointKernelScaledActualMarginGoodEvent_compl_le
    (n := n) (r := r) (sourceN := sourceN) (referenceN := referenceN)
    (M := M) (m := m)
    hn B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau xEpsilon cosineEpsilon sineEpsilon hsourceN hxEpsilon
      hcosineEpsilon hsineEpsilon grid
  have hscaled' : μ Cᶜ ≤ cosineCharge := by
    simpa [C, cosineCharge, add_assoc] using hscaled
  calc
    _ ≤ pointCharge + μ Cᶜ +
        ∑ j : Fin m, ENNReal.ofReal sineCharge := by
      simpa [pointCharge, sineCharge, C, add_assoc] using hgeneric
    _ ≤ pointCharge + cosineCharge +
        ∑ j : Fin m, ENNReal.ofReal sineCharge := by
      exact add_le_add_left (add_le_add_right hscaled' pointCharge) _
    _ = _ := by simp [pointCharge, cosineCharge, sineCharge]

/-- A fixed positive literal-point square-tail tolerance beats `q / 8` at the
manuscript inverse-log scale.  This reuses the point-square tail theorem and
the existing inverse-width-versus-logarithmic-rate lemma. -/
theorem eventually_measure_initializationPointKernelSquareUniformTailEvent_le_eighth_logarithmicTolerance
    (rank : ℕ → ℕ) {sourceN : ℕ} (hsourceN : 0 < sourceN)
    {xEpsilon D : ℝ} (hxEpsilon : 0 < xEpsilon) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (rank n) :
        Measure (InitializationCoordinate n (rank n) → ℝ))
          (initializationPointKernelSquareUniformTailEvent n (rank n) sourceN xEpsilon) ≤
        ENNReal.ofReal (logarithmicTailTolerance n (D + 1) / 8) := by
  have hpoint := eventually_initializationPointKernelSquareUniformTailEvent_measureReal_lt_inv_pow
    rank hsourceN hxEpsilon 1
  have hrate := eventually_const_div_width_lt_logarithmicTailTolerance 8 (D + 1)
  filter_upwards [hpoint, hrate, eventually_gt_atTop 1] with n hpoint hrate hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hpoint' :
      (initializationProbabilitySpace n (rank n) :
        Measure (InitializationCoordinate n (rank n) → ℝ)).real
          (initializationPointKernelSquareUniformTailEvent n (rank n) sourceN xEpsilon) <
        1 / (n : ℝ) := by
    simpa only [pow_one, one_div] using hpoint
  have hrate' : 8 / (n : ℝ) < logarithmicTailTolerance n (D + 1) := hrate
  have hsmall : 1 / (n : ℝ) < logarithmicTailTolerance n (D + 1) / 8 := by
    have hmul : 8 * (1 / (n : ℝ)) < logarithmicTailTolerance n (D + 1) := by
      calc
        8 * (1 / (n : ℝ)) = 8 / (n : ℝ) := by ring
        _ < logarithmicTailTolerance n (D + 1) := hrate'
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
    calc
      1 / (n : ℝ) * 8 = 8 * (1 / (n : ℝ)) := by ring
      _ < logarithmicTailTolerance n (D + 1) := hmul
  have hreal := hpoint'.trans hsmall
  rw [← MeasureTheory.ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal.le

/-- The existing point determinant floor and quarter-rank scaled-factorial
budget schedule simultaneously calibrate the literal point-chart error.
At the selected scales, the point section error is eventually at most `a/4`,
whereas the existing determinant budget reserves at least `a/3` for it. -/
theorem exists_eventually_pointKernelScaledActualMarginDeterminantBudget_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d delta rho : ℝ,
      ∃ sourceN : ℕ,
        0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
        ∀ᶠ n : ℕ in atTop,
          0 < n ∧
          2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
          (∀ x : Set.Icc (-1 : ℝ) 1,
            d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
              n (logarithmicHiddenRank R n)
              (uniformSineFeatureLimitPointCompactSection x)).det) ∧
          ∃ M : ℕ,
            let r := logarithmicHiddenRank R n
            let q := logarithmicTailTolerance n (D + 1)
            let a := min 1 (d / 10000000000)
            let referenceN :=
              initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
                n r (n : ℝ) a
            let H := fullEntryGaussianTrainableThreshold n r q
            let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
            let deviation :=
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
                n delta (9 * rho * (n : ℝ))
            M = r / 4 ∧
            2 * (M + 3) < r ∧
            0 < referenceN ∧
            1 ≤ L ∧
            1 ≤ ((n : ℝ) + 1) * H ∧
            initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L ≤ 1 ∧
            600 * initializationPointKernelScaledActualMarginError n r sourceN referenceN M
              H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2) *
              (1 + initializationPointKernelScaledActualMarginError n r sourceN referenceN M
                H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2)) ^ 4 ≤ d / (2 * 3 ^ 5) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨d, hd, hpointRef⟩ :=
    exists_pos_eventually_uniform_pointLogRankGeneralTripleKernelFiveTestMatrix_det_lower hRpos
  let a : ℝ := min 1 (d / 10000000000)
  have ha : 0 < a := by
    dsimp only [a]
    exact lt_min (by norm_num) (by positivity)
  let sourceMeshN : ℕ := scaledFactorialAdaptedDetSourceMeshChoice (a / 16)
  have hsourceMeshN : 0 < sourceMeshN :=
    scaledFactorialAdaptedDetSourceMeshChoice_pos (a / 16)
  have haOne : a ≤ 1 := min_le_left _ _
  have haD : a ≤ d / 10000000000 := min_le_right _ _
  obtain ⟨delta, rho, hdelta, hdeltaOne, hrho, hscaledBudget⟩ :=
    exists_eventually_scaledFactorialAdaptedDetBudget_logarithmicRank_quarterRank
      hR hD hd
  have hAdm := eventually_sharedGaussianQuantiles_adaptedGrid_admissible hRpos
    (by linarith : 0 < D + 1)
  have hInv : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < a / 16 := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [one_div] using hinv.eventually (Iio_mem_nhds (by positivity))
  have hsourceChoice : 128 / a ≤ (sourceMeshN : ℝ) := by
    dsimp only [sourceMeshN, scaledFactorialAdaptedDetSourceMeshChoice]
    calc
      128 / a = 8 / (a / 16) := by field_simp [ha.ne'] <;> norm_num
      _ ≤ (Nat.ceil (8 / (a / 16)) : ℝ) := Nat.le_ceil _
      _ ≤ ((Nat.ceil (8 / (a / 16)) + 1 : ℕ) : ℝ) := by norm_num
  have hsourceBound : 4 / (sourceMeshN : ℝ) ≤ a / 16 := by
    have hscaled : 128 ≤ (sourceMeshN : ℝ) * a := (div_le_iff₀ ha).mp hsourceChoice
    have hNreal : 0 < (sourceMeshN : ℝ) := by exact_mod_cast hsourceMeshN
    apply (div_le_iff₀ hNreal).2
    nlinarith
  refine ⟨d, delta, rho, sourceMeshN, hd, hsourceMeshN,
    hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hpointRef, hscaledBudget, hAdm, hInv, eventually_gt_atTop 1]
    with n hpointRef hscaledBudget hAdm hInv hn1
  have hn : 0 < n := Nat.zero_lt_of_lt hn1
  have hdetRef : ∀ x : Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
        n (logarithmicHiddenRank R n)
        (uniformSineFeatureLimitPointCompactSection x)).det := by
    intro x
    simpa using hpointRef x
  dsimp only at hAdm hscaledBudget
  rcases hAdm with ⟨_hnAdm, hr, hq, hqle, hHnonneg, _hW, hcenter⟩
  rcases hscaledBudget with ⟨hdeltaRank, M, hM, hwidth, hsmall, hdetBudget⟩
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 1)
  let referenceN :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a
  let H := fullEntryGaussianTrainableThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta (9 * rho * (n : ℝ))
  let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
  let meshError :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      n r referenceN (n : ℝ)
  let scaledError := initializationFrozenHiddenTaylorScaledGaussianChordUniformError
    n r M H L
  let scaledRho :=
    (2 * (a / 2 + 2 * (scaledError + (deviation + meshError))) +
      (a / 2 + (scaledError + (deviation + meshError)))) / 3
  let rhoBudget := 2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 + scaledRho
  have hqsmall : q / 8 ≤ 20 * (r : ℝ) := by
    have hrreal : 1 ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
    have hqle' : q ≤ 1 := by simpa [q] using hqle
    have hqdiv : q / 8 ≤ 1 / 8 :=
      (div_le_div_of_nonneg_right hqle' (by norm_num : (0 : ℝ) ≤ 8))
    nlinarith
  have hL : 1 ≤ L := by
    dsimp [L]
    exact one_le_factorialCauchyAllOrderCalibrationAmplitude hr.ne'
      (by simpa [q] using (div_pos hq (by norm_num : (0 : ℝ) < 8))) hqsmall
  have hReferenceN : 0 < referenceN :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n r (n : ℝ) a
  have hsourceError : 8 / (sourceMeshN : ℝ) ≤ a / 8 := by
    have hNreal : 0 < (sourceMeshN : ℝ) := by exact_mod_cast hsourceMeshN
    have h := hsourceBound
    have htwice := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * (4 / (sourceMeshN : ℝ)) = 8 / (sourceMeshN : ℝ) := by ring
    have heq' : 2 * (a / 16) = a / 8 := by ring
    rw [heq, heq'] at htwice
    exact htwice
  have hsectionError :
      a / 16 + 8 / (sourceMeshN : ℝ) + 1 / (n : ℝ) ≤ a / 4 := by
    have hInv' : 1 / (n : ℝ) ≤ a / 16 := hInv.le
    calc
      a / 16 + 8 / (sourceMeshN : ℝ) + 1 / (n : ℝ) ≤
          a / 16 + a / 8 + a / 16 := by
        calc
          (a / 16 + 8 / (sourceMeshN : ℝ)) + 1 / (n : ℝ) ≤
          (a / 16 + a / 8) + a / 16 :=
            add_le_add (add_le_add_right hsourceError (a / 16)) hInv'
          _ = a / 16 + a / 8 + a / 16 := rfl
      _ = a / 4 := by ring
  have hbase : a / 4 ≤ 2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 := by
    have hsourceMesh : 0 < sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice_pos a
    have hsourceMeshReal : 0 < (sourceMesh : ℝ) := by exact_mod_cast hsourceMesh
    have hnonneg : 0 ≤ 4 / (sourceMesh : ℝ) := by positivity
    have haQuarter : a / 4 ≤ a / 3 := by linarith
    have hsum : a / 2 ≤ a / 2 + 4 / (sourceMesh : ℝ) :=
      le_add_of_nonneg_right hnonneg
    have hscaled := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
    have hbase' : a / 3 ≤ 2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 := by
      calc
        a / 3 = (2 * (a / 2)) / 3 := by ring
        _ ≤ (2 * (a / 2 + 4 / (sourceMesh : ℝ))) / 3 :=
          div_le_div_of_nonneg_right hscaled (by norm_num : (0 : ℝ) ≤ 3)
        _ = 2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 := rfl
    exact haQuarter.trans hbase'
  have hpointErrorLe :
      initializationPointKernelScaledActualMarginError n r sourceMeshN referenceN M
        H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2) ≤ rhoBudget := by
    have herror :
        initializationPointKernelScaledActualMarginError n r sourceMeshN referenceN M
          H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2) =
          (a / 16 + 8 / (sourceMeshN : ℝ) + 1 / (n : ℝ)) + scaledRho := by
      dsimp only [initializationPointKernelScaledActualMarginError, scaledRho,
        scaledError, meshError]
    rw [herror]
    change (a / 16 + 8 / (sourceMeshN : ℝ) + 1 / (n : ℝ)) + scaledRho ≤
      2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 + scaledRho
    calc
      (a / 16 + 8 / (sourceMeshN : ℝ) + 1 / (n : ℝ)) + scaledRho ≤
          a / 4 + scaledRho := add_le_add_left hsectionError scaledRho
      _ ≤ 2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 + scaledRho :=
        add_le_add_left hbase scaledRho
  have hscaledErrorNonneg : 0 ≤ scaledError := by
    unfold scaledError initializationFrozenHiddenTaylorScaledGaussianChordUniformError
    rw [outerWeightVariance_coe]
    unfold initializationFrozenHiddenTaylorScaledUniformRemainder
      initializationFrozenHiddenTaylorUniformRemainder
    positivity
  have hdeviationNonneg : 0 ≤ deviation := by
    dsimp [deviation]
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    positivity
  have hmeshNonneg : 0 ≤ meshError := by
    dsimp [meshError]
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    positivity
  have hscaledRhoNonneg : 0 ≤ scaledRho := by
    dsimp [scaledRho]
    positivity
  have hrhoBudgetNonneg : 0 ≤ rhoBudget := by
    dsimp [rhoBudget]
    positivity
  have hpointErrorNonneg :
      0 ≤ initializationPointKernelScaledActualMarginError n r sourceMeshN referenceN M
        H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2) := by
    rw [show initializationPointKernelScaledActualMarginError n r sourceMeshN referenceN M
        H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2) =
      (a / 16 + 8 / (sourceMeshN : ℝ) + 1 / (n : ℝ)) + scaledRho by
        dsimp [initializationPointKernelScaledActualMarginError, scaledRho,
          scaledError, meshError]]
    positivity
  have hdetBudgetSchedule : 600 * rhoBudget * (1 + rhoBudget) ^ 4 ≤ d / (2 * 3 ^ 5) := by
    simpa [rhoBudget, scaledRho, scaledError, meshError, sourceMesh, referenceN,
      deviation, H, L, q, r, a] using hdetBudget
  have hpoly :
      (1 + initializationPointKernelScaledActualMarginError n r sourceMeshN referenceN M
        H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2)) ^ 4 ≤
      (1 + rhoBudget) ^ 4 := by
    gcongr
  have hbudgetPoint :
      600 * initializationPointKernelScaledActualMarginError n r sourceMeshN referenceN M
        H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2) *
        (1 + initializationPointKernelScaledActualMarginError n r sourceMeshN referenceN M
          H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2)) ^ 4 ≤ d / (2 * 3 ^ 5) := by
    calc
      _ ≤ 600 * initializationPointKernelScaledActualMarginError n r sourceMeshN
          referenceN M H L deviation (n : ℝ) (a / 16) (a / 2) (a / 2) *
          (1 + rhoBudget) ^ 4 := by
        exact mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ 600 * rhoBudget * (1 + rhoBudget) ^ 4 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpointErrorLe (by norm_num)) (by positivity)
      _ ≤ d / (2 * 3 ^ 5) := hdetBudgetSchedule
  refine ⟨hn, hdeltaRank, hdetRef, M, ?_⟩
  dsimp only [r, q, referenceN, H, L, deviation]
  exact ⟨hM, hwidth, hReferenceN, hL, hcenter, hsmall, hbudgetPoint⟩

end

end MMNNTrain
