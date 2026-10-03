import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticUpperChernoff

/-!
An exponentially small upper tail for the physical initial output-amplitude energy.

The amplitudes have variance `1/(3n)`, so their total energy is order one.
The exact positive quadratic Laplace transform gives an `exp(-n/4)` tail above one.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Physical and standardized output-amplitude energies differ by the width factor. -/
theorem initialization_standardizedOutputAmplitude_sq_sum_eq_width_mul_physical
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    (∑ k, initializationStandardizedOutputAmplitudeVector n r z k ^ 2) =
      (n : ℝ) * ∑ k, initializationOutputAmplitudeVector n r z k ^ 2 := by
  simp only [initializationStandardizedOutputAmplitudeVector,
    initialAmplitudeStandardizationContinuousLinearMap, smul_apply,
    ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.mul_sum]

/-- The physical output-amplitude energy exceeds one with exponentially small probability. -/
theorem initialization_outputAmplitude_sq_sum_one_le_exp_neg_width_div_four
    (n r : ℕ) (hn : n ≠ 0) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (1 : ℝ) ≤ ∑ k, initializationOutputAmplitudeVector n r z k ^ 2} ≤
      Real.exp (-(n : ℝ) / 4) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hchernoff :=
    initialization_standardizedOutputAmplitude_weighted_sq_measureReal_ge_chernoff
      n r hn (fun _ ↦ 1) (n : ℝ) (3 / 2) (by norm_num) (by intro; norm_num)
        (by intro; norm_num)
  have hset :
      {z | (1 : ℝ) ≤ ∑ k, initializationOutputAmplitudeVector n r z k ^ 2} =
        {z | (n : ℝ) ≤ ∑ k, (1 : ℝ) *
          initializationStandardizedOutputAmplitudeVector n r z k ^ 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, one_mul]
    rw [initialization_standardizedOutputAmplitude_sq_sum_eq_width_mul_physical]
    simpa only [mul_one] using
      ((mul_le_mul_iff_of_pos_left hnpos).symm :
        1 ≤ ∑ k, initializationOutputAmplitudeVector n r z k ^ 2 ↔
          (n : ℝ) * 1 ≤ (n : ℝ) *
            ∑ k, initializationOutputAmplitudeVector n r z k ^ 2)
  rw [hset]
  have hfactor : (Real.sqrt (1 - (3 / 2 : ℝ) * 1 * (1 / 3 : ℝ)))⁻¹ =
      Real.sqrt 2 := by
    norm_num
  have hsqrt : Real.sqrt 2 ≤ Real.exp (1 / 2 : ℝ) := by
    have hroot : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have he : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      convert Real.add_one_le_exp (1 / 2 : ℝ) using 1; norm_num
    exact hroot.trans he
  have hprod :
      (∏ _k : Fin n,
        (Real.sqrt (1 - (3 / 2 : ℝ) * 1 * (1 / 3 : ℝ)))⁻¹) ≤
      Real.exp ((n : ℝ) / 2) := by
    simp only [hfactor, Finset.prod_const, Finset.card_fin]
    calc
      (Real.sqrt 2) ^ n ≤ (Real.exp (1 / 2 : ℝ)) ^ n := pow_le_pow_left₀
        (Real.sqrt_nonneg _) hsqrt _
      _ = Real.exp ((n : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    μ.real {z | (n : ℝ) ≤ ∑ k, (1 : ℝ) *
        initializationStandardizedOutputAmplitudeVector n r z k ^ 2} ≤
      Real.exp (-((3 / 2 : ℝ) * (n : ℝ) / 2)) *
        ∏ _k : Fin n, (Real.sqrt (1 - (3 / 2 : ℝ) * 1 * (1 / 3 : ℝ)))⁻¹ :=
      hchernoff
    _ ≤ Real.exp (-((3 / 2 : ℝ) * (n : ℝ) / 2)) *
        Real.exp ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) / 4) := by rw [← Real.exp_add]; congr 1; ring

end

end MMNNTrain
