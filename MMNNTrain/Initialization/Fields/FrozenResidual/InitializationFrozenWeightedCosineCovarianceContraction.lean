import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffEnergy

/-!
A deterministic norm cap for the frozen standardized cosine covariance.

The bound uses only the normalized `L²` row bound and a uniform cap on the
standardized amplitudes.  It is deliberately separate from Gaussian events:
the latter must still supply a useful simultaneous amplitude cap.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- If every standardized amplitude has magnitude at most `B`, then the
frozen standardized cosine covariance has operator norm at most `B²`. -/
theorem frozenStandardizedCosineCovariance_norm_le_sq_of_abs_le
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (xi : Fin n → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hxi : ∀ k, |xi k| ≤ B) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance
      n r M e A xi‖ ≤ B ^ 2 := by
  let φ : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k
  have hφ (k : Fin n) : ‖φ k‖ ≤ 1 := by
    dsimp [φ]
    exact frozenCosineFeatureL2_norm_le_one n r M e A k
  have hrow (k : Fin n) : ‖xi k • φ k‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |xi k| * ‖φ k‖ ≤ B * ‖φ k‖ :=
        mul_le_mul_of_nonneg_right (hxi k) (norm_nonneg _)
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (hφ k) hB
      _ = B := by ring
  have hrank (k : Fin n) :
      ‖InnerProductSpace.rankOne ℝ (xi k • φ k) (xi k • φ k)‖ ≤ B ^ 2 := by
    rw [InnerProductSpace.norm_rankOne]
    calc
      ‖xi k • φ k‖ * ‖xi k • φ k‖ ≤ B * ‖xi k • φ k‖ :=
        mul_le_mul_of_nonneg_right (hrow k) (norm_nonneg _)
      _ ≤ B * B := mul_le_mul_of_nonneg_left (hrow k) hB
      _ = B ^ 2 := by ring
  have hsum :
      ‖finiteRankL2EnergyOperator normalizedIntervalMeasure (fun k ↦ xi k • φ k)‖ ≤
        (n : ℝ) * B ^ 2 := by
    unfold finiteRankL2EnergyOperator
    calc
      ‖∑ k, InnerProductSpace.rankOne ℝ (xi k • φ k) (xi k • φ k)‖ ≤
          ∑ k, ‖InnerProductSpace.rankOne ℝ (xi k • φ k) (xi k • φ k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, B ^ 2 := Finset.sum_le_sum fun k _ ↦ hrank k
      _ = (n : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_real : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  change ‖(n : ℝ)⁻¹ • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (fun k ↦ xi k • φ k)‖ ≤ B ^ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (n : ℝ)⁻¹ * ‖finiteRankL2EnergyOperator normalizedIntervalMeasure (fun k ↦ xi k • φ k)‖ ≤
        (n : ℝ)⁻¹ * ((n : ℝ) * B ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hn_real, one_mul]

end

end MMNNTrain
