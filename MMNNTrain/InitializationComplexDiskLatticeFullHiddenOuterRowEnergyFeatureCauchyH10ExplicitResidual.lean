import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyH10Factor
import MMNNTrain.InitializationFullEntryComplexEnvelopeAggregation
import MMNNTrain.InitializationSourceNormalizationCancellation

/-!
An explicit deterministic polynomial bound for the residual `H^10` envelope
of the full-hidden outer-row-energy Cauchy field.  It only simplifies the
already available finite envelope: it selects no degree and proves no event
probability, covariance ridge, or training statement.
-/

namespace MMNNTrain

noncomputable section

private def rowEnergyOutputH10Residual
    (n r N : ℕ) (energyBound ε σ : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11,
      (((2 : ℝ)⁻¹) ^ m.1 *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
          n r N energyBound ε σ *
        (M + 1).factorial / (M - m.1).factorial) ^ 2)

private def rowEnergyResponseH10Residual
    (n r N : ℕ) (energyBound ε σ : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11,
      (((2 : ℝ)⁻¹) ^ m.1 *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude
          n r N energyBound ε σ *
        (M + 1).factorial / (M - m.1).factorial) ^ 2)

private theorem rowEnergyResidualHSNorm_eq
    (n r N : ℕ) (energyBound ε σ : ℝ) (M : ℕ) :
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r N energyBound ε σ M =
      √((n : ℝ) * rowEnergyOutputH10Residual n r N energyBound ε σ M ^ 2 +
        (r : ℝ) * (n : ℝ) * rowEnergyResponseH10Residual n r N energyBound ε σ M ^ 2) := by
  unfold initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope,
    rowEnergyOutputH10Residual, rowEnergyResponseH10Residual,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  ring

private theorem rowEnergyH10Residual_le
    (n M : ℕ) (A : ℝ) (hA : 0 ≤ A) (hM : 10 ≤ M) :
    |(Real.sqrt (n : ℝ))⁻¹| *
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
      |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 := by
  have hP : 0 ≤ (M + 1 : ℝ) ^ 11 := by positivity
  have hAP : 0 ≤ A * (M + 1 : ℝ) ^ 11 := mul_nonneg hA hP
  have hterm : ∀ m : Fin 11,
      ((2 : ℝ)⁻¹) ^ m.1 * A * ((M + 1).factorial : ℝ) /
          (M - m.1).factorial ≤ A * (M + 1 : ℝ) ^ 11 := by
    intro m
    have hq : ((2 : ℝ)⁻¹) ^ m.1 ≤ 1 := by
      apply pow_le_one₀ <;> norm_num
    have hratio := factorial_ratio_le_pow_of_fin11 M hM m
    have hbase : (1 : ℝ) ≤ M + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
    have hmorder : m.1 + 1 ≤ 11 := by omega
    have hpower : (M + 1 : ℝ) ^ (m.1 + 1) ≤ (M + 1 : ℝ) ^ 11 := by
      exact pow_le_pow_right₀ hbase hmorder
    have hratio' : ((M + 1).factorial : ℝ) / (M - m.1).factorial ≤
        (M + 1 : ℝ) ^ 11 := hratio.trans hpower
    calc
      ((2 : ℝ)⁻¹) ^ m.1 * A * ((M + 1).factorial : ℝ) /
          (M - m.1).factorial ≤
          1 * A * ((M + 1).factorial : ℝ) / (M - m.1).factorial := by
            gcongr
      _ = A * (((M + 1).factorial : ℝ) / (M - m.1).factorial) := by ring
      _ ≤ A * (M + 1 : ℝ) ^ 11 := by gcongr
  have hsum :
      (∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
        (11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) ^ 2 := by
    calc
      (∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
          ∑ _m : Fin 11, (A * (M + 1 : ℝ) ^ 11) ^ 2 := by
            apply Finset.sum_le_sum
            intro m _
            exact (sq_le_sq₀ (by positivity) hAP).mpr (hterm m)
      _ = (11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) ^ 2 := by norm_num
  have hsqrt :
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
        √(11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) := by
    calc
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
          √((11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = √(11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (11 : ℝ)),
          Real.sqrt_sq_eq_abs, abs_of_nonneg hAP]
  calc
    |(Real.sqrt (n : ℝ))⁻¹| *
        √(∑ m : Fin 11,
          (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
            (M - m.1).factorial) ^ 2) ≤
        |(Real.sqrt (n : ℝ))⁻¹| *
          (√(11 : ℝ) * (A * (M + 1 : ℝ) ^ 11)) :=
      mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)
    _ = |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 := by ring

private theorem sqrt_output_response_commonFactor_sq
    (r W c A P : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A) (hP : 0 ≤ P) :
    √((c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2) =
      c * A * P * √(1 + (r : ℝ) * W ^ 2) := by
  have hcommon : 0 ≤ c * A * P := mul_nonneg (mul_nonneg hc hA) hP
  rw [show (c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2 =
      (c * A * P) ^ 2 * (1 + (r : ℝ) * W ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (c * A * P)), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hcommon]

/-- For nonempty source width, degree at least ten, and nonnegative variance
parameter `σ`, the row-energy Cauchy residual is bounded by its output
amplitude, the degree-eleven loss, and `sqrt(1 + r σ)`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (M : ℕ)
    (hn : n ≠ 0) (hM : 10 ≤ M) (hσ : 0 ≤ σ) :
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
      n r N energyBound ε σ M ≤
      √(11 : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
          n r N energyBound ε σ *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ) := by
  let A := initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
    n r N energyBound ε σ
  let W : ℝ := √σ
  let c : ℝ := |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ)
  let P : ℝ := (M + 1 : ℝ) ^ 11
  have hA : 0 ≤ A := by
    dsimp only [A, initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude]
    exact (Real.exp_pos _).le
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact Real.sqrt_nonneg _
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hP : 0 ≤ P := by
    dsimp only [P]
    positivity
  have hout : rowEnergyOutputH10Residual n r N energyBound ε σ M ≤ c * A * P := by
    dsimp only [rowEnergyOutputH10Residual, c, A, P]
    exact rowEnergyH10Residual_le n M _ hA hM
  have hresponse : rowEnergyResponseH10Residual n r N energyBound ε σ M ≤
      c * (W * A) * P := by
    have hWA : 0 ≤ W * A := mul_nonneg hW hA
    dsimp only [rowEnergyResponseH10Residual,
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude,
      W]
    exact rowEnergyH10Residual_le n M _ hWA hM
  have hout0 : 0 ≤ rowEnergyOutputH10Residual n r N energyBound ε σ M := by
    unfold rowEnergyOutputH10Residual
    positivity
  have hresponse0 : 0 ≤ rowEnergyResponseH10Residual n r N energyBound ε σ M := by
    unfold rowEnergyResponseH10Residual
    positivity
  have hUpperOut0 : 0 ≤ c * A * P := mul_nonneg (mul_nonneg hc hA) hP
  have hUpperResponse0 : 0 ≤ c * (W * A) * P :=
    mul_nonneg (mul_nonneg hc (mul_nonneg hW hA)) hP
  rw [rowEnergyResidualHSNorm_eq]
  calc
    √((n : ℝ) * rowEnergyOutputH10Residual n r N energyBound ε σ M ^ 2 +
      (r : ℝ) * (n : ℝ) * rowEnergyResponseH10Residual n r N energyBound ε σ M ^ 2) ≤
        √((n : ℝ) * (c * A * P) ^ 2 +
          (r : ℝ) * (n : ℝ) * (c * (W * A) * P) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hout0 hUpperOut0).mpr hout) (by positivity)
      · exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hresponse0 hUpperResponse0).mpr hresponse) (by positivity)
    _ = √(n : ℝ) *
        √((c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2) :=
      sqrt_nat_weighted_output_response_sq_sum_eq n r _ _
    _ = √(n : ℝ) * (c * A * P * √(1 + (r : ℝ) * W ^ 2)) := by
      rw [sqrt_output_response_commonFactor_sq r W c A P hc hA hP]
    _ = √(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ) := by
      dsimp only [c, P, W]
      rw [Real.sq_sqrt hσ]
      calc
        Real.sqrt (n : ℝ) *
            (|(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) * A *
              (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) =
            (Real.sqrt (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹|) *
              (√(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 *
                √(1 + (r : ℝ) * σ)) := by ring
        _ = _ := by
          rw [sourceNormalization_sqrt_mul_abs_inv_eq_one n hn]
          ring

end

end MMNNTrain
