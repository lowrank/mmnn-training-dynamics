import MMNNTrain.InitializationFrozenHiddenTaylorKernelAdaptedActualSectionDeterminantTransfer
import MMNNTrain.InitializationFrozenHiddenTaylorCosineKernelAdaptedQuantitativeMargin

/-!
# Fifth singular-value margin for the actual compactified section

The positive determinant half-margin for the literal environment-dependent
compactified section, together with its frequency-event unit bound, gives the
quantitative fifth singular-value lower bound required by the small-ball step.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The determinant perturbation budget and the explicit `sigma ^ 2` budget
transfer the uniform finite-reference margin to the fifth singular value of
the literal environment-dependent kernel-adapted analysis map. -/
theorem
    frozenHiddenTaylorCosineKernelAdaptedActualSectionAnalysisMap_singularValue_four_lower
    {t N sectionN : ℕ} (ht : t ≠ 0) (M : ℕ) (B A W H deviation tau : ℝ)
    (x y sectionEpsilon cosineEpsilon sineEpsilon d sigma : ℝ)
    {z : InitializationCoordinate t t → ℝ}
    (hd : 0 < d)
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
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ (d / (2 * 3 ^ 5)) / 5 ^ 4) :
    sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := t) (r := t) (M := M) (nonAmplitudeEnvironmentTuple t t z)
        (nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y
          (nonAmplitudeEnvironmentTuple t t z))
        trigonometricFiveTests) 4 := by
  let e := nonAmplitudeEnvironmentTuple t t z
  let v := nonAmplitudeEnvironmentCompactifiedChordSection t t x y e
  let hv := continuous_nonAmplitudeEnvironmentCompactifiedChordSection t t x y e
  have hdetActual :
      d / (2 * 3 ^ 5) ≤
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := t) (r := t) (M := M) e v hv trigonometricFiveTests).det := by
    exact
      frozenHiddenTaylorCosineKernelAdaptedActualSectionGram_det_half_lower_of_mem
        ht M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
          hcenter hsmall hfrequency hsection hgood hdet (by
            simpa only using hbudget)
  have hsectionUnit : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |v s| ≤ 1 := by
    intro s _hs
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
      ht e hfrequency x y s
  have hdelta : 0 < d / (2 * 3 ^ 5) := div_pos hd (by norm_num)
  exact
    frozenHiddenTaylorConditionalCosineKernelAdaptedFiveAnalysisMap_singularValue_four_lower_of_det
      ht e v hv hsectionUnit hdelta hdetActual hsigma hsigmaSq

end

end MMNNTrain
