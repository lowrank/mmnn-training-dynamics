import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10FactorialRatio
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexEnvelopeAmplitudeRelation

/-!
A finite polynomial bound for the output-column direct-Taylor `H^10`
residual envelope.  The degree-dependent geometric factor is deliberately
left to the separate exact factorization module.
-/

namespace MMNNTrain

noncomputable section

/-- At orders `0` through `10`, the explicit output residual envelope is at
most its positive complex-Cauchy amplitude times a fixed eleven-term
polynomial envelope. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope_le
    (n r : ℕ) (W H : ℝ) (M : ℕ) (hM : 10 ≤ M) :
    entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope n r W H M ≤
      |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
        entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        ((M + 1 : ℝ) ^ 11) := by
  have hA : 0 ≤ entryComplexOuterFeatureRadiusTwoEnvelope n r W H :=
    (entryComplexOuterFeatureRadiusTwoEnvelope_pos n r W H).le
  have hP : 0 ≤ (M + 1 : ℝ) ^ 11 := by positivity
  have hAP : 0 ≤ entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
      (M + 1 : ℝ) ^ 11 := mul_nonneg hA hP
  have hterm : ∀ m : Fin 11,
      ((2 : ℝ)⁻¹) ^ m.1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          ((M + 1).factorial : ℝ) / (M - m.1).factorial ≤
        entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11 := by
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
      ((2 : ℝ)⁻¹) ^ m.1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          ((M + 1).factorial : ℝ) / (M - m.1).factorial ≤
        1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          ((M + 1).factorial : ℝ) / (M - m.1).factorial := by
            gcongr
      _ = entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (((M + 1).factorial : ℝ) / (M - m.1).factorial) := by ring
      _ ≤ entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11 := by
        gcongr
  have hsum :
      (∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤
        (11 : ℝ) *
          (entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11) ^ 2 := by
    calc
      (∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤
        ∑ _m : Fin 11,
          (entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11) ^ 2 := by
            apply Finset.sum_le_sum
            intro m _
            exact (sq_le_sq₀ (by positivity) hAP).mpr (hterm m)
      _ = (11 : ℝ) *
          (entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11) ^ 2 := by
            norm_num
  have hsqrt :
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤
        √(11 : ℝ) *
          (entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11) := by
    calc
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤
          √((11 : ℝ) *
            (entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = √(11 : ℝ) *
          (entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11) := by
            rw [Real.sqrt_mul (by norm_num : 0 ≤ (11 : ℝ)),
              Real.sqrt_sq_eq_abs, abs_of_nonneg hAP]
  unfold entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
  calc
    |(Real.sqrt (n : ℝ))⁻¹| *
        √(∑ m : Fin 11,
          (((2 : ℝ)⁻¹) ^ m.1 * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
            (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤
        |(Real.sqrt (n : ℝ))⁻¹| *
          (√(11 : ℝ) *
            (entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11)) :=
          mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)
    _ = |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
        entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11 := by ring

end

end MMNNTrain
