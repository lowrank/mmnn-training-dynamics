import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffEnergy

/-!
# Upper energy of the frozen normal-response coefficients

The frozen coefficient vector is the row of pairings between a residual
section and amplitude-weighted cosine features. Cauchy--Schwarz and the
normalized cosine-row bound give the energy estimate needed for the
normal-field covariance trace, without a factor of the sample width.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Each frozen coefficient is bounded by its output amplitude times the
`L²` norm of the residual-times-section test. -/
theorem frozenHiddenTaylorCoefficient_sq_le_amplitude_sq_mul_residualSection_norm_sq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) (k : Fin n) :
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k) ^ 2 ≤
      (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2 *
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v
          htarget hv‖ ^ 2 := by
  let f := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
    target v htarget hv
  let φ := outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2 n r M e A k
  let a := outerWeightMatrixEnvironmentOutputAmplitude n r e k
  have hφ : ‖φ‖ ≤ |a| := by
    change ‖a • outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k‖ ≤ |a|
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (frozenCosineFeatureL2_norm_le_one n r M e A k)
        (abs_nonneg a)
  have hinner : inner ℝ φ f =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k :=
    inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_eq_coefficient
      n r M e A target v htarget hv k
  calc
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k) ^ 2 =
        |inner ℝ φ f| ^ 2 := by rw [hinner, sq_abs]
    _ ≤ (‖φ‖ * ‖f‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm φ f) 2
    _ ≤ (|a| * ‖f‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hφ (norm_nonneg f)) 2
    _ = a ^ 2 * ‖f‖ ^ 2 := by rw [mul_pow, sq_abs]

/-- The full frozen coefficient vector costs only output-amplitude energy
times the squared residual-section `L²` norm. -/
theorem frozenHiddenTaylorCoefficient_energy_le_amplitudeEnergy_mul_residualSection_norm_sq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) :
    (∑ k : Fin n,
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k) ^ 2) ≤
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v
          htarget hv‖ ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦
    frozenHiddenTaylorCoefficient_sq_le_amplitude_sq_mul_residualSection_norm_sq
      n r M e A target v htarget hv k

#print axioms frozenHiddenTaylorCoefficient_energy_le_amplitudeEnergy_mul_residualSection_norm_sq

/-- A finite family of chart tests inherits the same width-free coefficient
energy bound, ready for the flattened normal-response jet trace theorem. -/
theorem frozenHiddenTaylorCoefficient_jetEnergy_le_amplitudeEnergy_mul_sectionEnergy
    {J : ℕ} (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (v : Fin J → ℝ → ℝ) (hv : ∀ j, Continuous (v j)) :
    (∑ j : Fin J, ∑ k : Fin n,
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (v j) k) ^ 2) ≤
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
        ∑ j : Fin J,
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
            target (v j) htarget (hv j)‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    frozenHiddenTaylorCoefficient_energy_le_amplitudeEnergy_mul_residualSection_norm_sq
      n r M e A target (v j) htarget (hv j)

#print axioms frozenHiddenTaylorCoefficient_jetEnergy_le_amplitudeEnergy_mul_sectionEnergy

end

end MMNNTrain
