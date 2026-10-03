import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetCoefficientEnergy
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord
import MMNNTrain.Model.Initialization.InitializationNormalizedCosineSinc

/-!
# Chart-integrated frozen chord-jet coefficient energy

The pointwise ten-component coefficient estimate integrates over the normalized
product chart.  Measurability of the chart energy is an explicit hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A frozen row coefficient is continuous as both chart endpoints move. -/
theorem continuous_frozenHiddenTaylorChordJetCoefficient_chart
    {n r M : ℕ} (fixed : FixedParameters n r)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (j : Fin 10) (k : Fin n) :
    Continuous (fun p : ℝ × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p z ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target z *
      innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j z *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k z
  have hjet : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      innerKernelCompactifiedChordEndpointJetTest fixed q.1.1 q.1.2 j q.2) :=
    (continuous_innerKernelCompactifiedChordEndpointJetTest_joint fixed j).comp
      (by fun_prop : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)))
  have hF : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1 q.2) :=
    (((continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
      n r M e A htarget).comp continuous_snd).mul hjet).mul
      ((continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
        n r M e A k).comp continuous_snd)
  have hInt : Continuous (fun p : ℝ × ℝ ↦
      ∫ z in Set.Icc (-1 : ℝ) 1, F p z ∂volume) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  have hscaled : Continuous (fun p : ℝ × ℝ ↦
      outerWeightMatrixEnvironmentOutputAmplitude n r e k *
        ((1 / 2 : ℝ) * ∫ z in Set.Icc (-1 : ℝ) 1, F p z ∂volume)) :=
    continuous_const.mul (continuous_const.mul hInt)
  apply hscaled.congr
  intro p
  simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient, F]
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

/-- The integrated coefficient energy has the Borel measurability needed
for its chart integral. -/
theorem measurable_frozenHiddenTaylorChordJetCoefficientEnergy_chart
    {n r M : ℕ} (fixed : FixedParameters n r)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    Measurable (fun p : ℝ × ℝ ↦
      ∑ j : Fin 10, ∑ k : Fin n,
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
          (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k) ^ 2) := by
  exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
    ((continuous_frozenHiddenTaylorChordJetCoefficient_chart
      fixed e A target htarget j k).measurable).pow_const 2

/-- Integrating the width-free coefficient-energy cap over the normalized
two-endpoint chart preserves its constant. -/
theorem integral_frozenHiddenTaylorChordJetCoefficient_energy_le
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (hmeas : Measurable (fun p : ℝ × ℝ ↦
      ∑ j : Fin 10, ∑ k : Fin n,
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
          (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k) ^ 2)) :
    (∫ p : ℝ × ℝ, ∑ j : Fin 10, ∑ k : Fin n,
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k) ^ 2
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure) ≤
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
          target (fun _ ↦ 1) htarget continuous_const‖ ^ 2) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure
  let C := (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
    (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
      target (fun _ ↦ 1) htarget continuous_const‖ ^ 2)
  let F : ℝ × ℝ → ℝ := fun p ↦ ∑ j : Fin 10, ∑ k : Fin n,
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k) ^ 2
  have hμ : μ Set.univ = 1 := by
    dsimp [μ]
    rw [← Set.univ_prod_univ, Measure.prod_prod, normalizedIntervalMeasure_univ]
    norm_num
  have hfinite : IsFiniteMeasure μ := ⟨by rw [hμ]; norm_num⟩
  let _ : IsFiniteMeasure μ := hfinite
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound (p : ℝ × ℝ) : F p ≤ C :=
    frozenHiddenTaylorChordJetCoefficient_energy_le fixed hn hfrequency e A target htarget
      p.1 p.2
  have hint : Integrable F μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg p)]
    exact hbound p
  change (∫ p, F p ∂μ) ≤ C
  calc
    (∫ p, F p ∂μ) ≤ ∫ _p : ℝ × ℝ, C ∂μ :=
      integral_mono hint (integrable_const _) hbound
    _ = C := by simp [integral_const, measureReal_def, hμ]

#print axioms integral_frozenHiddenTaylorChordJetCoefficient_energy_le

/-- The concrete chord-jet coefficient budget integrates over the full chart
without any separate regularity hypothesis. -/
theorem integral_frozenHiddenTaylorChordJetCoefficient_energy_le_of_frequency
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    (∫ p : ℝ × ℝ, ∑ j : Fin 10, ∑ k : Fin n,
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k) ^ 2
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure) ≤
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
          target (fun _ ↦ 1) htarget continuous_const‖ ^ 2) := by
  exact integral_frozenHiddenTaylorChordJetCoefficient_energy_le fixed hn hfrequency
    e A target htarget
    (measurable_frozenHiddenTaylorChordJetCoefficientEnergy_chart fixed e A target htarget)

#print axioms integral_frozenHiddenTaylorChordJetCoefficient_energy_le_of_frequency

end

end MMNNTrain
