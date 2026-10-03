import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10FactorialRatio
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexEnvelopeAmplitudeRelation

/-!
Finite eleven-derivative bound for the response residual part of the
full-entry complex Cauchy envelope. The literal response amplitude is kept.
-/

namespace MMNNTrain

noncomputable section

/-- For degree at least ten, the response residual envelope is bounded by
the eleven-coordinate square-sum factor times its actual response amplitude.
No degree schedule is chosen. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope_le
    (n r : ℕ) (W H : ℝ) (M : ℕ) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
      n r W H M ≤
      |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
        entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H *
        (M + 1 : ℝ) ^ 11 := by
  let A := entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H
  let C := A * (M + 1 : ℝ) ^ 11
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope_nonneg n r W H hW
  have hbase : 1 ≤ (M + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
  have hC : 0 ≤ C := mul_nonneg hA (by positivity)
  have hterm : ∀ m : Fin 11,
      (2 : ℝ)⁻¹ ^ m.1 * A * (M + 1).factorial / (M - m.1).factorial ≤ C := by
    intro m
    have hratio : (0 : ℝ) ≤ (M + 1).factorial / (M - m.1).factorial := by positivity
    have hratio_le : ((M + 1).factorial : ℝ) / (M - m.1).factorial ≤
        (M + 1 : ℝ) ^ (m.1 + 1) :=
      factorial_ratio_le_pow_of_fin11 M hM m
    have hmle : m.1 + 1 ≤ 11 := by omega
    have hpow : (M + 1 : ℝ) ^ (m.1 + 1) ≤ (M + 1 : ℝ) ^ 11 :=
      pow_le_pow_right₀ hbase hmle
    calc
      (2 : ℝ)⁻¹ ^ m.1 * A * (M + 1).factorial / (M - m.1).factorial =
          (2 : ℝ)⁻¹ ^ m.1 *
            (A * (((M + 1).factorial : ℝ) / (M - m.1).factorial)) := by ring
      _ ≤ 1 * (A * (((M + 1).factorial : ℝ) / (M - m.1).factorial)) := by
        apply mul_le_mul_of_nonneg_right
        · exact pow_le_one₀ (by positivity) (by norm_num)
        · exact mul_nonneg hA hratio
      _ = A * (((M + 1).factorial : ℝ) / (M - m.1).factorial) := by ring
      _ ≤ A * (M + 1 : ℝ) ^ (m.1 + 1) :=
        mul_le_mul_of_nonneg_left hratio_le hA
      _ ≤ A * (M + 1 : ℝ) ^ 11 :=
        mul_le_mul_of_nonneg_left hpow hA
  have hterm0 : ∀ m : Fin 11,
      0 ≤ (2 : ℝ)⁻¹ ^ m.1 * A * (M + 1).factorial / (M - m.1).factorial := by
    intro m
    positivity
  have hsum :
      (∑ m : Fin 11,
        ((2 : ℝ)⁻¹ ^ m.1 * A * (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤
        ∑ _m : Fin 11, C ^ 2 := by
    apply Finset.sum_le_sum
    intro m _
    exact (sq_le_sq₀ (hterm0 m) hC).mpr (hterm m)
  unfold entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
  change |(Real.sqrt (n : ℝ))⁻¹| *
      √(∑ m : Fin 11,
        ((2 : ℝ)⁻¹ ^ m.1 * A * (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤ _
  calc
    |(Real.sqrt (n : ℝ))⁻¹| *
        √(∑ m : Fin 11,
          ((2 : ℝ)⁻¹ ^ m.1 * A * (M + 1).factorial / (M - m.1).factorial) ^ 2) ≤
        |(Real.sqrt (n : ℝ))⁻¹| * √(∑ _m : Fin 11, C ^ 2) := by
      gcongr
    _ = |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsqrt : √((11 : ℝ) * C ^ 2) = √(11 : ℝ) * C := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11), Real.sqrt_sq_eq_abs,
          abs_of_nonneg hC]
      norm_num only [Nat.cast_ofNat] at hsqrt ⊢
      rw [hsqrt]
      dsimp only [C]
      ring

end

end MMNNTrain
