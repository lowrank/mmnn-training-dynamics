import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetChartIntegratedEnergy
import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport

/-!
# Integrated coefficient energy for the selected compactified chord chart

The deterministic chart estimate is specialized to the fixed block exposed
by the outer-weight environment, and then to an initialized sample on its
frequency-support event.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The conditional fiber's actual endpoint-jet coefficients obey the
width-free integrated chart-energy budget. -/
theorem integral_outerWeightMatrixEnvironmentCompactifiedChordEndpointJet_energy_le
    {n r M : ℕ} (hn : 0 < n)
    (e : OuterWeightMatrixEnvironment n r)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target) :
    (∫ p : ℝ × ℝ, ∑ j : Fin 10, ∑ k : Fin n,
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
          n r p.1 p.2 e j) k) ^ 2
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure) ≤
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
          target (fun _ ↦ 1) htarget continuous_const‖ ^ 2) := by
  exact integral_frozenHiddenTaylorChordJetCoefficient_energy_le_of_frequency
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
    hn hfrequency e A target htarget

#print axioms integral_outerWeightMatrixEnvironmentCompactifiedChordEndpointJet_energy_le

/-- On the initialization frequency-support event, the realized exposed
environment satisfies the same integrated chart-energy budget. -/
theorem integral_initializationCompactifiedChordEndpointJet_energy_le_of_frequencyEvent
    {n r M : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ allInnerFrequencyUnitEvent n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target) :
    (∫ p : ℝ × ℝ, ∑ j : Fin 10, ∑ k : Fin n,
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
        (outerWeightMatrixEnvironmentTuple n r z) A target
        (outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
          n r p.1 p.2 (outerWeightMatrixEnvironmentTuple n r z) j) k) ^ 2
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure) ≤
      (∑ k : Fin n,
        (outerWeightMatrixEnvironmentOutputAmplitude n r
          (outerWeightMatrixEnvironmentTuple n r z) k) ^ 2) *
        (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
          (outerWeightMatrixEnvironmentTuple n r z) A target
          (fun _ ↦ 1) htarget continuous_const‖ ^ 2) := by
  have hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1 := by
    intro j
    change |z (.innerFrequency j)| ≤ 1
    exact hz j
  exact integral_outerWeightMatrixEnvironmentCompactifiedChordEndpointJet_energy_le
    hn (outerWeightMatrixEnvironmentTuple n r z) hfrequency A target htarget

#print axioms integral_initializationCompactifiedChordEndpointJet_energy_le_of_frequencyEvent

/-- The conditional covariance trace of the selected ten-component chart
jet at a chart point. -/
def outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (outerWeightMatrixNormalResponseCovarianceMatrix n r M (r * 10)
    (outerWeightNormalJetRowCoefficients (fun j k ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
          n r p.1 p.2 e j) k))
    (outerWeightNormalJetCoordinateCovectors r 10) (e, A)).trace

/-- The selected chart covariance trace varies continuously with both
endpoints, so its chart integral is measurable. -/
theorem continuous_outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target) :
    Continuous (outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace
      n r M e A target) := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
  let d : ℝ × ℝ → Fin 10 → Fin n → ℝ := fun p j k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k
  let u := outerWeightNormalJetCoordinateCovectors r 10
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  have hd (j : Fin 10) (k : Fin n) : Continuous (fun p ↦ d p j k) :=
    continuous_frozenHiddenTaylorChordJetCoefficient_chart fixed e A target htarget j k
  have hsum (i : Fin (r * 10)) :
      Continuous (fun p : ℝ × ℝ ↦
        ∑ k : Fin n, (d p (finProdFinEquiv.symm i).2 k) ^ 2) :=
    continuous_finsetSum Finset.univ fun k _ ↦ (hd _ k).pow 2
  have hright : Continuous (fun p : ℝ × ℝ ↦
      ∑ i : Fin (r * 10), (outerWeightVariance r : ℝ) *
        (∑ k : Fin n, (d p (finProdFinEquiv.symm i).2 k) ^ 2) *
        ‖outerWeightNormalProjection r V
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_const.mul (hsum i)).mul continuous_const
  apply hright.congr
  intro p
  simpa only [outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace,
    outerWeightNormalJetRowCoefficients, d, u, fixed, V,
    outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest] using
      (outerWeightMatrixNormalResponseCovarianceMatrix_trace_eq n r M (r * 10)
        (outerWeightNormalJetRowCoefficients (d p)) u (e, A)).symm

#print axioms continuous_outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace

/-- The selected normal-field covariance trace has the same width-free
integrated budget as its deterministic ten-component coefficient energy. -/
theorem integral_outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace_le
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : OuterWeightMatrixEnvironment n r)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target) :
    (∫ p : ℝ × ℝ,
      outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace n r M e A target p
      ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure) ≤
      (1 / 3 : ℝ) *
        ((∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
          (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
            target (fun _ ↦ 1) htarget continuous_const‖ ^ 2)) := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
  let d : ℝ × ℝ → Fin 10 → Fin n → ℝ := fun p j k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k
  let E : ℝ × ℝ → ℝ := fun p ↦ ∑ j : Fin 10, ∑ k : Fin n, (d p j k) ^ 2
  let T := outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace n r M e A target
  let C := (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
    (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
      target (fun _ ↦ 1) htarget continuous_const‖ ^ 2)
  let μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure
  have hfinite : IsFiniteMeasure μ := by
    let _ : IsFiniteMeasure normalizedIntervalMeasure :=
      ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
    infer_instance
  let _ : IsFiniteMeasure μ := hfinite
  have hEcont : Continuous E := by
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_finsetSum Finset.univ fun k _ ↦
        (continuous_frozenHiddenTaylorChordJetCoefficient_chart
          fixed e A target htarget j k).pow 2
  have hTcont : Continuous T :=
    continuous_outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace
      e A target htarget
  have hEnonneg (p : ℝ × ℝ) : 0 ≤ E p :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hEbound (p : ℝ × ℝ) : E p ≤ C :=
    frozenHiddenTaylorChordJetCoefficient_energy_le fixed hn hfrequency
      e A target htarget p.1 p.2
  have hTbound (p : ℝ × ℝ) : T p ≤ (1 / 3 : ℝ) * E p := by
    simpa only [T, E, d, fixed,
      outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace,
      outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest] using
      (outerWeightMatrixNormalResponseCovarianceMatrix_jetTrace_le hr M (d p) (e, A))
  have hTnonneg (p : ℝ × ℝ) : 0 ≤ T p := by
    rw [show T p = (outerWeightMatrixNormalResponseCovarianceMatrix n r M (r * 10)
      (outerWeightNormalJetRowCoefficients (d p))
      (outerWeightNormalJetCoordinateCovectors r 10) (e, A)).trace by rfl,
      outerWeightMatrixNormalResponseCovarianceMatrix_trace_eq]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg
        (mul_nonneg NNReal.zero_le_coe
          (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
        (sq_nonneg _)
  have hEint : Integrable E μ := by
    refine Integrable.of_bound hEcont.measurable.aestronglyMeasurable C ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (hEnonneg p)]
    exact hEbound p
  have hTint : Integrable T μ := by
    refine Integrable.of_bound hTcont.measurable.aestronglyMeasurable ((1 / 3 : ℝ) * C) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (hTnonneg p)]
    exact (hTbound p).trans
      (mul_le_mul_of_nonneg_left (hEbound p) (by norm_num))
  change (∫ p, T p ∂μ) ≤ (1 / 3 : ℝ) * C
  calc
    (∫ p, T p ∂μ) ≤ ∫ p, (1 / 3 : ℝ) * E p ∂μ :=
      integral_mono hTint (hEint.const_mul _) hTbound
    _ = (1 / 3 : ℝ) * ∫ p, E p ∂μ := integral_const_mul _ _
    _ ≤ (1 / 3 : ℝ) * C := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact integral_outerWeightMatrixEnvironmentCompactifiedChordEndpointJet_energy_le
        hn e hfrequency A target htarget

#print axioms integral_outerWeightMatrixEnvironmentCompactifiedChordJetCovarianceTrace_le

end

end MMNNTrain
