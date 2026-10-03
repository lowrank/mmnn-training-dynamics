import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientUpperEnergy
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseMatrixCovariance
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection

/-!
# Frozen coefficient energy for the concrete compactified-chord endpoint jet

The ten chart tests through order three are uniformly bounded by one. Hence
each residual-weighted source section is an `L²` contraction of the unweighted
frozen residual, and the whole coefficient jet costs at most ten copies of
the output-amplitude energy times residual `L²` energy.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A bounded endpoint-jet test cannot increase the frozen residual's source
`L²` norm. -/
theorem norm_frozenHiddenTaylorChordJetResidualSectionL2_le_residualL2
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ) (j : Fin 10) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
      (innerKernelCompactifiedChordEndpointJetTest fixed x y j) htarget
      (continuous_innerKernelCompactifiedChordEndpointJetTest fixed x y j)‖ ≤
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
      (fun _ ↦ 1) htarget continuous_const‖ := by
  conv_rhs => rw [← one_mul
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
      (fun _ ↦ 1) htarget continuous_const‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M e A target (innerKernelCompactifiedChordEndpointJetTest fixed x y j) htarget
      (continuous_innerKernelCompactifiedChordEndpointJetTest fixed x y j),
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M e A target (fun _ ↦ 1) htarget continuous_const] with z hj hone
  rw [hj, hone]
  change ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target z *
      innerKernelCompactifiedChordEndpointJetTest fixed x y j z‖ ≤
    1 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target z * 1‖
  simp only [mul_one, one_mul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (abs_innerKernelCompactifiedChordEndpointJetTest_le_one fixed hn hfrequency x y j z)
    (abs_nonneg _)).trans_eq (mul_one _)

#print axioms norm_frozenHiddenTaylorChordJetResidualSectionL2_le_residualL2

/-- The full ten-component chord endpoint jet has width-free frozen coefficient
energy bounded by output-amplitude energy times ten residual-energy copies. -/
theorem frozenHiddenTaylorChordJetCoefficient_energy_le
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ) :
    (∑ j : Fin 10, ∑ k : Fin n,
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y j) k) ^ 2) ≤
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
          target (fun _ ↦ 1) htarget continuous_const‖ ^ 2) := by
  let R := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
    target (fun _ ↦ 1) htarget continuous_const
  have hv (j : Fin 10) :
      Continuous (innerKernelCompactifiedChordEndpointJetTest fixed x y j) :=
    continuous_innerKernelCompactifiedChordEndpointJetTest fixed x y j
  have hsection :
      (∑ j : Fin 10,
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
          target (innerKernelCompactifiedChordEndpointJetTest fixed x y j)
          htarget (hv j)‖ ^ 2) ≤ 10 * ‖R‖ ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin 10, ‖R‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_frozenHiddenTaylorChordJetResidualSectionL2_le_residualL2
            fixed hn hfrequency e A target htarget x y j) 2
      _ = 10 * ‖R‖ ^ 2 := by simp
  calc
    _ ≤ (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
          ∑ j : Fin 10,
            ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
              target (innerKernelCompactifiedChordEndpointJetTest fixed x y j)
              htarget (hv j)‖ ^ 2 :=
      frozenHiddenTaylorCoefficient_jetEnergy_le_amplitudeEnergy_mul_sectionEnergy
        n r M e A target htarget
        (innerKernelCompactifiedChordEndpointJetTest fixed x y) hv
    _ ≤ (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
          (10 * ‖R‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsection (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    _ = _ := rfl

#print axioms frozenHiddenTaylorChordJetCoefficient_energy_le

/-- The actual flattened normal-response covariance trace of the chord jet
is controlled by output-amplitude energy and the frozen residual `L²` energy,
without an output-width factor. -/
theorem frozenHiddenTaylorChordJetNormalResponse_trace_le
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ) :
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M (r * 10)
      (outerWeightNormalJetRowCoefficients (fun j k ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
          (innerKernelCompactifiedChordEndpointJetTest fixed x y j) k))
      (outerWeightNormalJetCoordinateCovectors r 10) (e, A)).trace ≤
      (10 / 3 : ℝ) *
        (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
          (fun _ ↦ 1) htarget continuous_const‖ ^ 2 := by
  let d : Fin 10 → Fin n → ℝ := fun j k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (innerKernelCompactifiedChordEndpointJetTest fixed x y j) k
  change (outerWeightMatrixNormalResponseCovarianceMatrix n r M (r * 10)
    (outerWeightNormalJetRowCoefficients d)
    (outerWeightNormalJetCoordinateCovectors r 10) (e, A)).trace ≤ _
  calc
    _ ≤ (1 / 3 : ℝ) * ∑ j : Fin 10, ∑ k : Fin n, d j k ^ 2 :=
      outerWeightMatrixNormalResponseCovarianceMatrix_jetTrace_le hr M d (e, A)
    _ ≤ (1 / 3 : ℝ) *
        ((∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
          (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
            n r M e A target (fun _ ↦ 1) htarget continuous_const‖ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (frozenHiddenTaylorChordJetCoefficient_energy_le fixed hn hfrequency
          e A target htarget x y) (by norm_num)
    _ = _ := by ring

#print axioms frozenHiddenTaylorChordJetNormalResponse_trace_le

/-- The endpoint jet selected by the actual exposed outer-weight environment. -/
def outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
    (n r : ℕ) (x y : ℝ) (e : OuterWeightMatrixEnvironment n r)
    (j : Fin 10) : ℝ → ℝ :=
  innerKernelCompactifiedChordEndpointJetTest
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) x y j

/-- The zeroth environment-selected jet test is the literal compactified chord section. -/
theorem outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest_zero
    (n r : ℕ) (x y : ℝ) (e : OuterWeightMatrixEnvironment n r) :
    outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest n r x y e 0 =
      outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e := by
  funext z
  simp [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
    innerKernelCompactifiedChordEndpointJetTest,
    outerWeightMatrixEnvironmentCompactifiedChordSection]

#print axioms outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest_zero

/-- The conditional covariance trace bound for the literal environment-selected
compactified-chord endpoint jet. -/
theorem outerWeightMatrixEnvironmentCompactifiedChordEndpointJet_trace_le
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : OuterWeightMatrixEnvironment n r)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (x y : ℝ) :
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M (r * 10)
      (outerWeightNormalJetRowCoefficients (fun j k ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
          (outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest n r x y e j) k))
      (outerWeightNormalJetCoordinateCovectors r 10) (e, A)).trace ≤
      (10 / 3 : ℝ) *
        (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
          (fun _ ↦ 1) htarget continuous_const‖ ^ 2 := by
  exact frozenHiddenTaylorChordJetNormalResponse_trace_le
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
    hn hr hfrequency e A target htarget x y

#print axioms outerWeightMatrixEnvironmentCompactifiedChordEndpointJet_trace_le

end

end MMNNTrain
