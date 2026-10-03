import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScaledFactorialActualSectionComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthActualSectionDeterminantEventTail

/-!
# Calibrated actual-section determinant tail

The deterministic determinant margin is transferred through the raw
frequency, source-section, cosine-image, and weighted-sine event. The source
and sine charges are unchanged; the factorial charge is now calibratable.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Raw sufficient event for the actual-section determinant at one endpoint
pair, with a scaled all-order factorial threshold. -/
def initializationScaledFactorialActualSectionRawGoodEvent
    (n r sourceMesh kernelMesh M : ℕ)
    (B A W H L deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  allInnerFrequencyUnitEvent n r ∩
    (initializationCompactifiedChordSourceUniformTailEvent
      n r sourceMesh x y sectionEpsilon)ᶜ ∩
    initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
      n r kernelMesh M B A W H L deviation tau
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
        cosineEpsilon sineEpsilon

/-- The raw event fails only through source-section concentration or the
calibrated cosine/sine joint event; unit-frequency support costs zero. -/
theorem measure_initializationScaledFactorialActualSectionRawGoodEvent_compl_le
    {n r sourceMesh : ℕ} (kernelMesh M : ℕ)
    (B A W H L deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon : ℝ)
    (hn : n ≠ 0) (hsourceMesh : 0 < sourceMesh)
    (hsectionEpsilon : 0 ≤ sectionEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationScaledFactorialActualSectionRawGoodEvent
        n r sourceMesh kernelMesh M B A W H L deviation tau x y
          sectionEpsilon cosineEpsilon sineEpsilon)ᶜ ≤
      ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
          n r kernelMesh M B A W H L deviation tau
            (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
            cosineEpsilon sineEpsilon)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := allInnerFrequencyUnitEvent n r
  let S := initializationCompactifiedChordSourceUniformTailEvent
    n r sourceMesh x y sectionEpsilon
  let J := initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
    n r kernelMesh M B A W H L deviation tau
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
      cosineEpsilon sineEpsilon
  have hfrequency : μ Fᶜ = 0 := ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hsource : μ S ≤ ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
      (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)))) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (initializationCompactifiedChordSourceUniformTailEvent_measureReal_le
        (Nat.pos_of_ne_zero hn) hsourceMesh x y sectionEpsilon hsectionEpsilon)
  change μ ((F ∩ Sᶜ ∩ J)ᶜ) ≤ _
  rw [compl_inter, compl_inter, compl_compl]
  calc
    μ (Fᶜ ∪ S ∪ Jᶜ) ≤ (μ Fᶜ + μ S) + μ Jᶜ :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by
      rw [hfrequency, zero_add]
      exact add_le_add hsource le_rfl

/-- Every raw-good initialization maps into the literal actual-section
determinant event at the half-reference threshold. -/
theorem initializationScaledFactorialActualSectionRawGoodEvent_subset_preimage_detEvent
    {n r kernelMesh sourceMesh : ℕ} (hn : n ≠ 0) (M : ℕ)
    (B A W H L deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    initializationScaledFactorialActualSectionRawGoodEvent
        n r sourceMesh kernelMesh M B A W H L deviation tau x y
          sectionEpsilon cosineEpsilon sineEpsilon ⊆
      (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5))
            trigonometricFiveTests := by
  intro z hz
  rcases hz with ⟨⟨hfrequencyRaw, hsection⟩, hgood⟩
  have hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hfrequencyRaw
  exact scaledFactorialActualSectionGram_det_half_lower_of_mem
    hn M B A W H deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
      hL hcenter hsmall hfrequency hsection hgood hdet hbudget

/-- Fixed-endpoint probability bound for the literal determinant event on
the scaled-factorial ledger. -/
theorem measure_map_scaledFactorialActualSectionDetEvent_compl_le
    {n r kernelMesh sourceMesh : ℕ} (hn : n ≠ 0) (M : ℕ)
    (B A W H L deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    (hsourceMesh : 0 < sourceMesh) (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5))
          trigonometricFiveTests)ᶜ ≤
      ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorScaledReferenceWeightedJointGoodEvent
          n r kernelMesh M B A W H L deviation tau
            (uniformSineFeatureLimitCompactifiedChordCompactSection x y)
            cosineEpsilon sineEpsilon)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let D := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
    (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5)) trigonometricFiveTests
  let G := initializationScaledFactorialActualSectionRawGoodEvent
    n r sourceMesh kernelMesh M B A W H L deviation tau x y sectionEpsilon
      cosineEpsilon sineEpsilon
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hD : MeasurableSet D := by
    dsimp only [D]
    exact
      measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        x y (d / (2 * 3 ^ 5)) trigonometricFiveTests
  have hsubset : G ⊆ (nonAmplitudeEnvironmentTuple n r) ⁻¹' D := by
    dsimp only [G, D]
    exact initializationScaledFactorialActualSectionRawGoodEvent_subset_preimage_detEvent
      hn M B A W H L deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
        hL hcenter hsmall hdet hbudget
  calc
    (μ.map (nonAmplitudeEnvironmentTuple n r)) Dᶜ =
        μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹' Dᶜ) := by
      rw [Measure.map_apply hEnvironment hD.compl]
    _ ≤ μ Gᶜ := by
      apply measure_mono
      intro z hz hG
      exact hz (hsubset hG)
    _ ≤ _ := by
      simpa only [μ, G] using
        measure_initializationScaledFactorialActualSectionRawGoodEvent_compl_le
          kernelMesh M B A W H L deviation tau x y sectionEpsilon
            cosineEpsilon sineEpsilon hn hsourceMesh hsectionEpsilon

/-- The fixed-node determinant failure charge after substituting the
calibrated factorial, relative-band, image, source, and sine estimates. -/
theorem measure_map_scaledFactorialActualSectionDetEvent_compl_le_relativeBand
    {n r kernelMesh sourceMesh : ℕ} (k : Fin n) (hn : n ≠ 0)
    (hr : r ≠ 0) (hkernelMesh : 0 < kernelMesh) (M : ℕ)
    (B A W H delta eta tau x y sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    {q : ℝ} (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hsourceMesh : 0 < sourceMesh) (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8)) ≤ 1)
    (hdet : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det)
    (hbudget :
      let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
      let deviation :=
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta
      let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3
      600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        (n := n) (r := r) (M := M) x y (d / (2 * 3 ^ 5))
          trigonometricFiveTests)ᶜ ≤
      ENNReal.ofReal (((sourceMesh + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      ((ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
        ENNReal.ofReal
          (((kernelMesh + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        ENNReal.ofReal (20 / ((n : ℝ) * cosineEpsilon ^ 2))) +
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2))))) := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta eta
  have hL : 1 ≤ L :=
    one_le_factorialCauchyAllOrderCalibrationAmplitude hr (by positivity)
      (eighthFailureBudget_le_twenty_mul_hiddenWidth hr hq_le_one)
  have hnode := measure_map_scaledFactorialActualSectionDetEvent_compl_le
    hn M B A W H L deviation tau x y sectionEpsilon cosineEpsilon sineEpsilon d
      hsourceMesh hsectionEpsilon hL hcenter hsmall hdet hbudget
  have hv : ‖uniformSineFeatureLimitCompactifiedChordCompactSection x y‖ ≤ 1 :=
    norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y
  have hjoint := measure_scaledReferenceWeightedJointGoodEvent_compl_le_relativeBand
    (M := M)
    k B A W H delta eta tau cosineEpsilon
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y) hv
      hn hr hkernelMesh hq hq_le_one hB hA hW hH
      hdelta hdelta_lt_one hdelta_rank heta htau hcosineEpsilon hsineEpsilon
  exact hnode.trans (add_le_add le_rfl hjoint)

end

end MMNNTrain
