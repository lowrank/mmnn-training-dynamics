import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovariance
import MMNNTrain.Model.Operators.OuterCovarianceUpperBound

/-!
The elementary contraction of the output coordinate of the initialized source
map. This is finite-dimensional normalization bookkeeping only: it makes no
lower covariance, ridge, or dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At nonzero width, the normalized output coordinate of the initialized
source map is contractive. -/
theorem norm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e ξ‖ ≤ ‖ξ‖ := by
  let a : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ ξ
  let φ : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k => outerFeatureL2
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k
  have hn_real : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have htri : ‖∑ k, a k • φ k‖ ≤ ∑ k, |a k| := by
    calc
      ‖∑ k, a k • φ k‖ ≤ ∑ k, ‖a k • φ k‖ := norm_sum_le _ _
      _ = ∑ k, |a k| * ‖φ k‖ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k, |a k| := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_of_le_one_right (abs_nonneg _) (norm_outerFeatureL2_le_one _ _ _)
  have hsq : (∑ k, |a k|) ^ 2 ≤ (n : ℝ) * ∑ k, a k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin n => |a k|)
      (fun _ => (1 : ℝ))
    simpa [pow_two, nsmul_eq_mul, mul_comm] using h
  have hnorm : (∑ k, a k ^ 2) = ‖ξ‖ ^ 2 := by
    dsimp [a]
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hscale_sq : ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k|) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    calc
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k|) ^ 2 =
          (n : ℝ)⁻¹ * (∑ k, |a k|) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hn_real.le]
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∑ k, a k ^ 2) := by
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ∑ k, a k ^ 2 := by field_simp
      _ = ‖ξ‖ ^ 2 := hnorm
  have hscale : (Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k| ≤ ‖ξ‖ := by
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hscale_sq
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_eq_outerFeatureSynthesis,
    outerFeatureSynthesis, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hn_real))]
  change (Real.sqrt (n : ℝ))⁻¹ * ‖∑ k, a k • φ k‖ ≤ ‖ξ‖
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans hscale

/-- At nonzero width, the output coordinate of the initialized source map
has operator norm at most one. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_le_one
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ξ
  simpa only [one_mul] using
    norm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_le hn e ξ

end

end MMNNTrain
