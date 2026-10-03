import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScaledFactorialReferenceGoodEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthReferenceComparison

/-!
# Adapted Gram comparison on the calibrated factorial event

The finite triple-kernel reference comparison is unchanged. Only the
frozen-to-reference kernel error and the five-image event are replaced by
their budget-calibrated forms.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Joint calibrated cosine-image and weighted-sine event. -/
def initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
    (n r N M : ℕ) (B A W H L deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (cosineEpsilon sineEpsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
      n r N M B A W H L deviation tau cosineEpsilon ∩
    (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
      n r M v sineEpsilon)ᶜ

/-- The joint calibrated event costs its cosine-image failure plus the
existing finite weighted-sine Hoeffding charge. -/
theorem measure_scaledReferenceWeightedJointGoodEvent_compl_le
    {n r N : ℕ} (M : ℕ) (B A W H L deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (cosineEpsilon : ℝ) {sineEpsilon : ℝ} (hsineEpsilon : 0 ≤ sineEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
        n r N M B A W H L deviation tau v cosineEpsilon sineEpsilon)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
          n r N M B A W H L deviation tau cosineEpsilon)ᶜ +
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  rw [initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent,
    compl_inter, compl_compl]
  exact (measure_union_le _ _).trans
    (add_le_add_right
      (measure_initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent_le
        M v hv hsineEpsilon) _)

/-- Fully calibrated joint-event failure ledger. The factorial contribution
is `q / 8`, while the reference term uses the rank-relative band. -/
theorem measure_scaledReferenceWeightedJointGoodEvent_compl_le_relativeBand
    {n r N M : ℕ} (k : Fin n) (B A W H delta eta tau cosineEpsilon : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    {sineEpsilon q : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hcosineEpsilon : 0 < cosineEpsilon) (hsineEpsilon : 0 ≤ sineEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
        n r N M B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta) tau v cosineEpsilon sineEpsilon)ᶜ ≤
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
        ENNReal.ofReal
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))) +
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  exact (measure_scaledReferenceWeightedJointGoodEvent_compl_le
    M B A W H _ _ _ v hv cosineEpsilon hsineEpsilon).trans
    (add_le_add
      (measure_scaledFactorialCosineImageGoodEvent_compl_le_relativeBand
        k B A W H delta eta tau cosineEpsilon hn hr hN hq hq_le_one
          hB hA hW hH hdelta hdelta_lt_one hdelta_rank heta htau hcosineEpsilon)
      le_rfl)

/-- The empirical adapted Gram is close to the general finite triple-kernel
reference under the calibrated factorial event. -/
theorem abs_frozenHiddenTaylorAdaptedGram_sub_generalTriple_le_of_scaledGoodEvent
    {n r N : ℕ} (hn : n ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (cosineEpsilon sineEpsilon : ℝ)
    {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hgood : z ∈ initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
      n r N M B A W H L deviation tau v cosineEpsilon sineEpsilon)
    (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v)
          trigonometricFiveTests i j -
        (1 / 3 : ℝ) *
          initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r v i j| ≤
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
  let E := initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
    (deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau)
  let delta := cosineEpsilon + 2 * E
  let eta := sineEpsilon + E
  rcases hgood with ⟨hcosine, hsine⟩
  have hreference := hcosine.1
  have happrox : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ E :=
    abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_scaledGoodEvent
      B A W H hL hcenter M hsmall hreference
  have hE : 0 ≤ E :=
    (abs_nonneg _).trans (happrox 0 (by norm_num) 0 (by norm_num))
  have hmultiplier : ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ ≤ 1 :=
    (sourceL2Multiplication_norm_le _).trans
      ((norm_uniformSineFeatureCompactDensityLInf_le v).trans hv)
  have houter (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
            (trigonometricFiveTests q) -
          initializationGaussianChordReferenceKernelOperator n r
            (trigonometricFiveTests q)‖ ≤ delta := by
    change ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
            (trigonometricFiveTestL2 q) -
          initializationGaussianChordReferenceKernelOperator n r
            (trigonometricFiveTestL2 q)‖ ≤ delta
    rw [initializationGaussianChordReferenceKernelOperator_fiveTest]
    exact norm_frozenHiddenTaylorCosineFiveImage_sub_reference_le_of_scaledGoodEvent
      hn B A W H hL hcenter M cosineEpsilon hsmall hcosine q
  have hweighted (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
            (trigonometricFiveTests q) -
          initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q‖ ≤
        delta := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
      initializationGaussianChordReferenceKernelWeightedFiveTestL2General
    rw [← map_sub]
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
          ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q) -
            initializationGaussianChordReferenceKernelOperator n r
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ 1 * delta := by gcongr; exact houter q
      _ = delta := one_mul _
  have hactual (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
        (trigonometricFiveTests q)‖ ≤ 1 := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ 1 * (1 * 1) := by
        gcongr
        calc
          _ ≤ ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                ‖trigonometricFiveTests q‖ :=
            (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
          _ ≤ 1 * 1 := by
            gcongr
            · exact norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e
            · simpa only [trigonometricFiveTests] using
                (orthonormal_trigonometricFiveTests.norm_eq_one q).le
      _ = 1 := by ring
  have hreferenceNorm (q : Fin 5) :
      ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q‖ ≤ 1 :=
    norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2General_le_one n r v hv q
  have hdelta : 0 ≤ delta :=
    (norm_nonneg
      (frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
          (trigonometricFiveTests 0) -
        initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v 0)).trans
      (hweighted 0)
  have hmiddle (q s : Fin 5) :
      |inner ℝ
            (frozenHiddenTaylorConditionalSineCovariance n r M e
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v s) -
          inner ℝ
            (initializationGaussianChordReferenceKernelOperator n r
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v q))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v s)| ≤
        eta :=
    abs_generalReferenceWeighted_sineCovariance_sub_referenceOperator_le
      hn M v hv hE hsine happrox q s
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator]
  rw [← third_inner_initializationGaussianChordReferenceKernelOperator_generalWeighted_eq]
  exact abs_third_inner_two_contractions_family_sub_le
    (frozenHiddenTaylorConditionalSineCovariance n r M e)
    (initializationGaussianChordReferenceKernelOperator n r)
    (norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e)
    (fun q ↦ frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
      (trigonometricFiveTests q))
    (initializationGaussianChordReferenceKernelWeightedFiveTestL2General n r v)
    hdelta hactual hreferenceNorm hweighted hmiddle i j

end

end MMNNTrain
