import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentCompactifiedChordCompactSection
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedCompactSectionPerturbation
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedSectionCongruence
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChordEndpointMesh
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedQuantitativeMargin
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantLipschitz

/-!
# Endpoint modulus of the literal kernel-adapted five-Gram

The adapted Gram changes by at most two thirds of the endpoint `ℓ¹`
distance, uniformly over every unit-frequency non-amplitude environment.
This is the quantitative grid-to-continuum ingredient for the manuscript's
uniform fifth singular margin.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

private theorem ae_sourceIcc_for_adaptedChordGram :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- The compact source section is one-Lipschitz in its two chord endpoints
under unit inner-frequency support. -/
theorem norm_sub_nonAmplitudeEnvironmentCompactifiedChordCompactSection_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (x y x' y' : ℝ) :
    ‖nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y e -
      nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x' y' e‖ ≤
      |x - x'| + |y - y'| := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)))
  have hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    change (∀ j : Fin n,
      |(nonAmplitudeEnvironmentLift n r e) (.innerFrequency j)| ≤ 1) at he
    change |(nonAmplitudeEnvironmentLift n r e) (.innerFrequency j)| ≤ 1
    exact he j
  apply (ContinuousMap.norm_le _ (add_nonneg (abs_nonneg _) (abs_nonneg _))).2
  intro s
  rw [Real.norm_eq_abs]
  change |innerKernelCompactifiedChord fixed x y s -
    innerKernelCompactifiedChord fixed x' y' s| ≤ _
  exact abs_innerKernelCompactifiedChord_sub_le_of_abs_innerFrequency_le_one
    fixed (Nat.pos_of_ne_zero hn) x y x' y' s hfrequency

/-- Every trigonometric-five entry of the actual adapted Gram is Lipschitz
in the two chord endpoints, with constant `2/3`. -/
theorem abs_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_sub_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (x y x' y' : ℝ) (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        trigonometricFiveTests i j -
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e)
        trigonometricFiveTests i j| ≤
      2 * (|x - x'| + |y - y'|) / 3 := by
  let v := nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y e
  let w := nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x' y' e
  have hv : ‖v‖ ≤ 1 := norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_le_one
    hn e he x y
  have hw : ‖w‖ ≤ 1 := norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_le_one
    hn e he x' y'
  have hphi : ∀ q : Fin 5, ‖trigonometricFiveTests q‖ ≤ 1 := by
    intro q
    simpa only [trigonometricFiveTests] using
      (orthonormal_trigonometricFiveTests.norm_eq_one q).le
  have hveq : nonAmplitudeEnvironmentCompactifiedChordSection n r x y e =ᵐ[
      normalizedIntervalMeasure] uniformSineFeatureCompactDensityExtension v := by
    filter_upwards [ae_sourceIcc_for_adaptedChordGram] with s hs
    exact (uniformSineFeatureCompactDensityExtension_environmentCompactifiedChord_eq
      n r x y e s hs).symm
  have hweq : nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e =ᵐ[
      normalizedIntervalMeasure] uniformSineFeatureCompactDensityExtension w := by
    filter_upwards [ae_sourceIcc_for_adaptedChordGram] with s hs
    exact (uniformSineFeatureCompactDensityExtension_environmentCompactifiedChord_eq
      n r x' y' e s hs).symm
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_eq_of_ae_eq
    e _ _ _ _ hveq trigonometricFiveTests,
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_eq_of_ae_eq
      e _ _ _ _ hweq trigonometricFiveTests]
  have hdist : ‖v - w‖ ≤ |x - x'| + |y - y'| :=
    norm_sub_nonAmplitudeEnvironmentCompactifiedChordCompactSection_le hn e he x y x' y'
  exact (abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_le_section
    hn e v w hv hw trigonometricFiveTests hphi i j).trans (by gcongr)

/-- Every entry of the actual trigonometric-five adapted Gram is at most one
in absolute value on the unit-frequency environment event. -/
theorem abs_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_le_one
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (x y : ℝ) (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      trigonometricFiveTests i j| ≤ 1 := by
  let v := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  let hv := continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  let A := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
    (n := n) (r := r) (M := M) e v hv trigonometricFiveTests
  have hphi : ∀ q : Fin 5, ‖trigonometricFiveTests q‖ ≤ 1 := by
    intro q
    simpa only [trigonometricFiveTests] using
      (orthonormal_trigonometricFiveTests.norm_eq_one q).le
  have hsection : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |v s| ≤ 1 := by
    intro s _
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
      hn e he x y s
  have hentry (q : Fin 5) (k : Fin n) : |A q k| ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    exact abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_le_inv_sqrt
      hn e v hv trigonometricFiveTests hphi hsection q k
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hterm (k : Fin n) : |A i k * A j k| ≤ (n : ℝ)⁻¹ := by
    rw [abs_mul]
    calc
      |A i k| * |A j k| ≤ (Real.sqrt (n : ℝ))⁻¹ *
          (Real.sqrt (n : ℝ))⁻¹ := by
        gcongr
        · exact hentry i k
        · exact hentry j k
      _ = (n : ℝ)⁻¹ := by
        rw [← pow_two, inv_pow, Real.sq_sqrt hnpos.le]
  change |∑ k : Fin n, A i k * A j k| ≤ 1
  calc
    |∑ k : Fin n, A i k * A j k| ≤ ∑ k : Fin n, |A i k * A j k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (n : ℝ)⁻¹ := Finset.sum_le_sum (fun k _ ↦ hterm k)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hnpos.ne'

/-- The literal adapted five-Gram determinant is `400`-Lipschitz in the
compactified endpoint `ℓ¹` distance. -/
theorem abs_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_det_sub_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (x y x' y' : ℝ) :
    |(frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        trigonometricFiveTests).det -
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e)
        trigonometricFiveTests).det| ≤
      400 * (|x - x'| + |y - y'|) := by
  let G := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    (n := n) (r := r) (M := M) e
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e)
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x' y' e)
    trigonometricFiveTests
  let H := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    (n := n) (r := r) (M := M) e
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
    trigonometricFiveTests
  have hdist : 0 ≤ |x - x'| + |y - y'| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h := abs_det_sub_det_le_of_entrywise_abs_le G H
    (C := 1) (rho := 2 * (|x - x'| + |y - y'|) / 3)
    (by norm_num) (by positivity)
    (fun i j ↦ abs_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_le_one
      hn e he x' y' i j)
    (fun i j ↦ abs_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_le_one
      hn e he x y i j)
    (fun i j ↦ abs_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_sub_le
      hn e he x y x' y' i j)
  simpa only [G, H] using (by convert h using 1; ring)

end

end MMNNTrain
