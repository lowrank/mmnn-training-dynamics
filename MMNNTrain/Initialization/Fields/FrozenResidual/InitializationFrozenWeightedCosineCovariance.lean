import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorWeightedCosineEnergy

/-!
The exact `R_ξ` covariance from the frozen cosine rows.

For a physical amplitude vector `a`, the manuscript's standardized coordinates are
`ξ = √n a`.  This module records that the resulting normalized covariance is exactly the
already-defined amplitude-weighted frozen cosine energy.  It contains no concentration estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized frozen cosine covariance with standardized amplitude coefficients.  At
`ξ = √n a`, this is the manuscript's `R_ξ = n⁻¹ ∑ ξₖ² cₖ ⊗ cₖ`. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) (ξ : Fin n → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (n : ℝ)⁻¹ • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (fun k ↦ ξ k • outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k)

/-- The standardized frozen cosine covariance has the displayed finite weighted quadratic
form. -/
theorem inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (ξ : Fin n → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A ξ f)
      f =
      (n : ℝ)⁻¹ * ∑ k,
        (ξ k * inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance
  rw [smul_apply, inner_smul_left, inner_finiteRankL2EnergyOperator_apply]
  simp only [starRingEnd_apply, star_trivial, inner_smul_left]

/-- At positive width, replacing physical amplitudes by `ξ = √n a` identifies the normalized
standardized covariance exactly with the amplitude-weighted frozen cosine energy. -/
theorem inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_sqrt_apply
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
        (fun k ↦ Real.sqrt (n : ℝ) * outerWeightMatrixEnvironmentOutputAmplitude n r e k) f)
      f =
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator n r M e A f)
        f := by
  rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator
  rw [inner_finiteRankL2EnergyOperator_apply]
  simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2,
    inner_smul_left, starRingEnd_apply, star_trivial]
  have hn_real : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  calc
    (n : ℝ)⁻¹ * ∑ k,
        (Real.sqrt (n : ℝ) * outerWeightMatrixEnvironmentOutputAmplitude n r e k *
          inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 =
        (n : ℝ)⁻¹ * ((n : ℝ) * ∑ k,
          (outerWeightMatrixEnvironmentOutputAmplitude n r e k *
            inner ℝ
              (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2) := by
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        (Real.sqrt (n : ℝ) * outerWeightMatrixEnvironmentOutputAmplitude n r e k *
          inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 =
          Real.sqrt (n : ℝ) ^ 2 *
            (outerWeightMatrixEnvironmentOutputAmplitude n r e k *
              inner ℝ
                (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
            ring
        _ = _ := by rw [hsqrt_sq]
    _ = ∑ k,
        (outerWeightMatrixEnvironmentOutputAmplitude n r e k *
          inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hn_real, one_mul]

end

end MMNNTrain
