import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorReferenceWeightedSineCovarianceReferenceComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedOperatorForm

/-!
# Empirical kernel-adapted Gram versus the finite triple reference

On the joint strong-cosine-image and weighted-sine-covariance event, the
literal empirical adapted Gram is entrywise close to the deterministic finite
triple-kernel matrix.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The diagonal-width empirical adapted Gram is entrywise close to one third
of the deterministic finite triple-kernel matrix. -/
theorem abs_frozenHiddenTaylorCosineKernelAdaptedAnalysisGram_sub_third_triple_le_of_mem
    {t N : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (cosineEpsilon sineEpsilon : ℝ)
    {z : InitializationCoordinate t t → ℝ}
    (hcenter : 1 ≤ ((t : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError t t M H ≤ 1)
    (hgood : z ∈ initializationFrozenHiddenTaylorReferenceWeightedJointGoodEvent
      t t N M t B A W H deviation tau v cosineEpsilon sineEpsilon)
    (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v)
          trigonometricFiveTests i j -
        (1 / 3 : ℝ) * initializationGaussianChordReferenceTripleKernelFiveTestMatrix
          t v i j| ≤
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
  let E := initializationFrozenHiddenTaylorGaussianChordUniformError t t M H +
    (deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N tau)
  let delta := cosineEpsilon + 2 * E
  let eta := sineEpsilon + E
  rcases hgood with ⟨hcosine, hsine⟩
  have hfactorial := hcosine.1.1
  have htail := hcosine.1.2
  have happrox : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple t t z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y| ≤ E := by
    exact
      abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_mem_and_not_mem_tail
        B A W H hcenter hfactorial M hsmall htail
  have hE : 0 ≤ E :=
    (abs_nonneg _).trans (happrox 0 (by norm_num) 0 (by norm_num))
  have hmultiplier : ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ ≤ 1 :=
    (sourceL2Multiplication_norm_le _).trans
      ((norm_uniformSineFeatureCompactDensityLInf_le v).trans hv)
  have houter (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineCovariance t t M e
            (trigonometricFiveTests q) -
          initializationGaussianChordReferenceKernelOperator t t
            (trigonometricFiveTests q)‖ ≤ delta := by
    change ‖frozenHiddenTaylorConditionalCosineCovariance t t M e
            (trigonometricFiveTestL2 q) -
          initializationGaussianChordReferenceKernelOperator t t
            (trigonometricFiveTestL2 q)‖ ≤ delta
    rw [initializationGaussianChordReferenceKernelOperator_fiveTest]
    exact
      norm_frozenHiddenTaylorConditionalCosineCovariance_fiveTest_sub_referenceAction_le_of_mem
        ht B A W H hcenter M cosineEpsilon hsmall hcosine q
  have hweighted (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
            (trigonometricFiveTests q) -
          initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v q‖ ≤ delta := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
      initializationGaussianChordReferenceKernelWeightedFiveTestL2
    rw [← map_sub]
    calc
      ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)
          (frozenHiddenTaylorConditionalCosineCovariance t t M e
              (trigonometricFiveTests q) -
            initializationGaussianChordReferenceKernelOperator t t
              (trigonometricFiveTests q))‖ ≤
          ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance t t M e
                (trigonometricFiveTests q) -
              initializationGaussianChordReferenceKernelOperator t t
                (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ 1 * delta := by gcongr; exact houter q
      _ = delta := one_mul _
  have hactual (q : Fin 5) :
      ‖frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
        (trigonometricFiveTests q)‖ ≤ 1 := by
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage
    calc
      ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)
          (frozenHiddenTaylorConditionalCosineCovariance t t M e
            (trigonometricFiveTests q))‖ ≤
          ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance t t M e
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ 1 * (1 * 1) := by
        gcongr
        calc
          ‖frozenHiddenTaylorConditionalCosineCovariance t t M e
              (trigonometricFiveTests q)‖ ≤
              ‖frozenHiddenTaylorConditionalCosineCovariance t t M e‖ *
                ‖trigonometricFiveTests q‖ :=
            (frozenHiddenTaylorConditionalCosineCovariance t t M e).le_opNorm _
          _ ≤ 1 * 1 := by
            gcongr
            · exact norm_frozenHiddenTaylorConditionalCosineCovariance_le_one ht t M e
            · simpa only [trigonometricFiveTests] using
                (orthonormal_trigonometricFiveTests.norm_eq_one q).le
      _ = 1 := by ring
  have hreference (q : Fin 5) :
      ‖initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v q‖ ≤ 1 :=
    norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2_le_one t v hv q
  have hdelta : 0 ≤ delta :=
    (norm_nonneg
      (frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
          (trigonometricFiveTests 0) -
        initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v 0)).trans
      (hweighted 0)
  have hmiddle (q s : Fin 5) :
      |inner ℝ
            (frozenHiddenTaylorConditionalSineCovariance t t M e
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v q))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v s) -
          inner ℝ
            (initializationGaussianChordReferenceKernelOperator t t
              (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v q))
            (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v s)| ≤ eta := by
    exact
      abs_inner_frozenHiddenTaylorConditionalSineCovariance_referenceWeighted_sub_referenceOperator_le
        ht M t v hv hE hsine happrox q s
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator]
  rw [← third_inner_initializationGaussianChordReferenceKernelOperator_weightedFiveTest_eq
    t v i j]
  exact abs_third_inner_two_contractions_family_sub_le
    (frozenHiddenTaylorConditionalSineCovariance t t M e)
    (initializationGaussianChordReferenceKernelOperator t t)
    (norm_frozenHiddenTaylorConditionalSineCovariance_le_one ht t M e)
    (fun q ↦ frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
      (trigonometricFiveTests q))
    (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v)
    hdelta hactual hreference hweighted hmiddle i j

end

end MMNNTrain
