import MMNNTrain.InitializationFactorialCauchyFiniteEventCalibration
import MMNNTrain.InitializationUniformFixedHiddenTaylorDerivativeThresholdFamilyTail

/-!
Finite selected-positive-order factorial-Cauchy calibration.  The result is a
finite row/order initialization tail only; it makes no all-order, complex, or
outer-layer claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/- The finite selected-order threshold-family estimate in real measure.
This only converts the existing ENNReal finite union bound termwise. -/
set_option maxHeartbeats 800000 in
private theorem initialization_uniformFixedBlockHiddenTaylorDerivativeThresholdFamily_absTail_measureReal_le_four_pow_div_three
    (n r : ℕ) (orders : Finset ℕ) (τ : ℕ → ℝ) (hn : n ≠ 0)
    (horders : ∀ m ∈ orders, 0 < m) (hτ : ∀ m ∈ orders, 0 < τ m) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
        n r orders τ) ≤
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        2 * Real.exp (-τ m ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have htail :=
    initialization_uniformFixedBlockHiddenTaylorDerivativeThresholdFamily_absTail_measure_le_four_pow_div_three
      n r orders τ hn horders hτ
  change μ.real
      (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
        n r orders τ) ≤ _
  rw [Measure.real]
  have hleft : μ
      (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
        n r orders τ) ≠ ∞ :=
    MeasureTheory.measure_ne_top _ _
  have hright :
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders}, ENNReal.ofReal
        (2 * Real.exp (-τ m ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    apply ENNReal.sum_ne_top.mpr
    intro m _
    exact ENNReal.ofReal_ne_top
  have hinner : ∀ i : Fin r,
      (∑ m : {m // m ∈ orders}, ENNReal.ofReal
        (2 * Real.exp (-τ m ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) ≠ ∞ := by
    intro i
    apply ENNReal.sum_ne_top.mpr
    intro m _
    exact ENNReal.ofReal_ne_top
  calc
    (μ
      (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
        n r orders τ)).toReal ≤
        (∑ _ : Fin r, ∑ m : {m // m ∈ orders}, ENNReal.ofReal
          (2 * Real.exp (-τ m ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))).toReal :=
      (ENNReal.toReal_le_toReal hleft hright).2 htail
    _ = ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        2 * Real.exp (-τ m ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) := by
      rw [ENNReal.toReal_sum (fun i _ => hinner i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.toReal_sum (fun m _ => ENNReal.ofReal_ne_top)]
      apply Finset.sum_congr rfl
      intro m _
      rw [ENNReal.toReal_ofReal]
      positivity

/-- The calibrated factorial-Cauchy threshold makes each selected-order
Gaussian tail no larger than its equal finite failure share. -/
private theorem finiteFactorialCauchyCalibration_tail_le_failureShare
    (r : ℕ) (orders : Finset ℕ) (hr : r ≠ 0)
    (hordersNonempty : orders.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ < 2 * (r : ℝ) * (orders.card : ℝ)) (m : ℕ) :
    2 * Real.exp
      (-((factorialCauchyFiniteEventThreshold r orders.card δ m) ^ 2) /
        (2 * ((4 : ℝ) ^ m / 3))) ≤
      δ / ((r : ℝ) * (orders.card : ℝ)) := by
  have hrReal : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hcardReal : 0 < (orders.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hordersNonempty
  have hratioPos : 0 < 2 * (r : ℝ) * (orders.card : ℝ) / δ := by
    positivity
  have hcard : orders.card ≠ 0 :=
    Nat.ne_of_gt (Finset.card_pos.mpr hordersNonempty)
  have hexponent :=
    factorialCauchyFiniteEventThreshold_gaussian_exponent_ge_log
      r orders.card hr hcard hδ (le_of_lt hsmall) m
  calc
    2 * Real.exp
        (-((factorialCauchyFiniteEventThreshold r orders.card δ m) ^ 2) /
          (2 * ((4 : ℝ) ^ m / 3))) ≤
        2 * Real.exp (-Real.log
          (2 * (r : ℝ) * (orders.card : ℝ) / δ)) := by
      apply mul_le_mul_of_nonneg_left
      · apply Real.exp_le_exp.mpr
        simpa only [neg_div] using neg_le_neg hexponent
      · norm_num
    _ = δ / ((r : ℝ) * (orders.card : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hratioPos]
      field_simp

/- The factorial-Cauchy threshold family on a finite nonempty collection of
positive orders has initialization failure probability at most `δ`. -/
set_option maxHeartbeats 800000 in
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeThresholdFamily_factorialCauchyCalibration_measureReal_le
    (n r : ℕ) (orders : Finset ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    (hordersNonempty : orders.Nonempty) (horders : ∀ m ∈ orders, 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
        n r orders (fun m =>
          factorialCauchyFiniteEventThreshold r orders.card δ m)) ≤ δ := by
  by_cases hsmall : δ < 2 * (r : ℝ) * (orders.card : ℝ)
  · have hrReal : 0 < (r : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hr
    have hcardReal : 0 < (orders.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hordersNonempty
    have hratio : 1 < 2 * (r : ℝ) * (orders.card : ℝ) / δ := by
      apply (lt_div_iff₀ hδ).mpr
      nlinarith
    have hlog : 0 < Real.log (2 * (r : ℝ) * (orders.card : ℝ) / δ) :=
      Real.log_pos hratio
    have hApos : 0 < factorialCauchyFiniteEventAmplitude r orders.card δ := by
      unfold factorialCauchyFiniteEventAmplitude
      apply Real.sqrt_pos.2
      positivity
    have hτ : ∀ m ∈ orders, 0 <
        factorialCauchyFiniteEventThreshold r orders.card δ m := by
      intro m hm
      unfold factorialCauchyFiniteEventThreshold
      exact mul_pos hApos (factorialCauchyThreshold_pos (horders m hm))
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
            n r orders (fun m =>
              factorialCauchyFiniteEventThreshold r orders.card δ m)) ≤
          ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
            2 * Real.exp
              (-((factorialCauchyFiniteEventThreshold r orders.card δ m) ^ 2) /
                (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) :=
        initialization_uniformFixedBlockHiddenTaylorDerivativeThresholdFamily_absTail_measureReal_le_four_pow_div_three
          n r orders _ hn horders hτ
      _ ≤ ∑ _ : Fin r, ∑ _m : {m // m ∈ orders},
          δ / ((r : ℝ) * (orders.card : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro m _
        exact finiteFactorialCauchyCalibration_tail_le_failureShare
          r orders hr hordersNonempty hδ hsmall m
      _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        field_simp
  · have hlarge : 2 * (r : ℝ) * (orders.card : ℝ) ≤ δ := le_of_not_gt hsmall
    have hrOne : 1 ≤ (r : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have hcardOne : 1 ≤ (orders.card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt (Finset.card_pos.mpr hordersNonempty))
    have hprodOne : 1 ≤ (r : ℝ) * (orders.card : ℝ) :=
      one_le_mul_of_one_le_of_one_le hrOne hcardOne
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationUniformFixedBlockHiddenTaylorDerivativeThresholdFamilyAbsTailEvent
            n r orders (fun m =>
              factorialCauchyFiniteEventThreshold r orders.card δ m)) ≤ 1 :=
        measureReal_le_one
      _ ≤ δ := by nlinarith

end

end MMNNTrain
