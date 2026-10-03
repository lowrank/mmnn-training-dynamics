import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyExplicitTailBound
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyDimensionFreeExponent
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorDerivativeAllOrderTail

/-!
Quantitative all-order factorial-Cauchy tail calibration.

The fixed Cauchy threshold has a finite but non-small all-order failure sum.
This module rescales it by one common amplitude, keeping the geometric Taylor
ratio unchanged while making the finite-row union budget arbitrarily small.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The unscaled factorial-Cauchy numerical tail has total mass at most twenty.
The deliberately coarse constant avoids any need to optimize the finite prefix. -/
theorem tsum_factorialCauchyThresholdTail_le_twenty :
    (∑' m : ℕ, factorialCauchyThresholdTail m) ≤ 20 := by
  rw [show (fun m : ℕ => factorialCauchyThresholdTail m) =
      fun m : ℕ => (factorialCauchyThresholdTailNNReal m : ℝ≥0∞) from by
        funext m
        exact factorialCauchyThresholdTail_eq_coe m]
  rw [← ENNReal.coe_tsum summable_factorialCauchyThresholdTailNNReal]
  norm_cast
  rw [NNReal.sum_add_tsum_nat_add 9 summable_factorialCauchyThresholdTailNNReal]
  calc
    ∑ i ∈ Finset.range 9, factorialCauchyThresholdTailNNReal i +
        ∑' i : ℕ, factorialCauchyThresholdTailNNReal (i + 9) ≤ 18 + 2 := by
      apply add_le_add
      · calc
          (Finset.range 9).sum factorialCauchyThresholdTailNNReal ≤
              (Finset.range 9).sum (fun _ => (2 : NNReal)) := by
            apply Finset.sum_le_sum
            intro m _
            change Real.toNNReal (2 * Real.exp
              (-factorialCauchyThreshold m ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) ≤ 2
            rw [Real.toNNReal_le_iff_le_coe]
            · exact mul_le_of_le_one_right (by norm_num)
                (Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
                    (by positivity)))
          _ = 18 := by norm_num
      · rw [← ENNReal.coe_le_coe]
        rw [ENNReal.coe_tsum (NNReal.summable_nat_add
          factorialCauchyThresholdTailNNReal summable_factorialCauchyThresholdTailNNReal 9)]
        exact_mod_cast tsum_factorialCauchyThresholdTail_nat_add_nine_le_two
    _ = 20 := by norm_num

/-- A common amplitude rescaling of the factorial-Cauchy derivative threshold.
It leaves the geometric ratio `1 / 2` unchanged. -/
def factorialCauchyRescaledThreshold (L : ℝ) (m : ℕ) : ℝ :=
  L * factorialCauchyThreshold m

/-- The Gaussian union-bound summand associated with the rescaled threshold. -/
def factorialCauchyRescaledThresholdTail (L : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (2 * Real.exp
      (-factorialCauchyRescaledThreshold L m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))))

/-- Rescaling multiplies the normalized Gaussian exponent by the squared amplitude. -/
theorem factorialCauchyRescaledThreshold_gaussian_exponent (L : ℝ) (m : ℕ) :
    factorialCauchyRescaledThreshold L m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)) =
      L ^ 2 * ((3 / 2 : ℝ) * ((m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m)) := by
  unfold factorialCauchyRescaledThreshold
  rw [mul_pow, mul_div_assoc, factorialCauchyThreshold_gaussian_exponent]

/-- A rescaling at least one improves every factorial-Cauchy Gaussian tail by a common
exponential factor.  The coarse exponent `3 / 512` is uniform in the derivative order. -/
theorem factorialCauchyRescaledThresholdTail_le_common_factor
    {L : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    factorialCauchyRescaledThresholdTail L m ≤
      ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) *
        factorialCauchyThresholdTail m := by
  let a : ℝ := (3 / 2 : ℝ) * ((m.factorial : ℝ) ^ 2 / (16 : ℝ) ^ m)
  have ha : (3 / 512 : ℝ) ≤ a := by
    dsimp only [a]
    have hbase := factorialCauchyThreshold_gaussian_exponent_ge_three_div_512 m
    rw [factorialCauchyThreshold_gaussian_exponent] at hbase
    exact hbase
  have hLsq : 0 ≤ L ^ 2 - 1 := by
    nlinarith [sq_nonneg (L - 1), sq_nonneg (L + 1)]
  have hfactor : (L ^ 2 - 1) * (3 / 512 : ℝ) ≤ (L ^ 2 - 1) * a :=
    mul_le_mul_of_nonneg_left ha hLsq
  have hexp : Real.exp (-(L ^ 2 - 1) * a) ≤
      Real.exp (-(L ^ 2 - 1) * (3 / 512 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  unfold factorialCauchyRescaledThresholdTail factorialCauchyThresholdTail
  rw [show -factorialCauchyRescaledThreshold L m ^ 2 /
      (2 * ((4 : ℝ) ^ m / 3)) =
      -(factorialCauchyRescaledThreshold L m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))) by ring]
  rw [factorialCauchyRescaledThreshold_gaussian_exponent]
  rw [show -factorialCauchyThreshold m ^ 2 /
      (2 * ((4 : ℝ) ^ m / 3)) =
      -(factorialCauchyThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))) by ring]
  rw [factorialCauchyThreshold_gaussian_exponent]
  change ENNReal.ofReal (2 * Real.exp (-(L ^ 2 * a))) ≤
    ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) *
      ENNReal.ofReal (2 * Real.exp (-a))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(L ^ 2 * a) = -(L ^ 2 - 1) * a + -a by ring, Real.exp_add]
  calc
    2 * (Real.exp (-(L ^ 2 - 1) * a) * Real.exp (-a)) =
        Real.exp (-(L ^ 2 - 1) * a) * (2 * Real.exp (-a)) := by ring
    _ ≤ Real.exp (-(L ^ 2 - 1) * (3 / 512 : ℝ)) * (2 * Real.exp (-a)) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1)) * (2 * Real.exp (-a)) := by
      ring_nf

/-- The rescaled all-natural-order numerical tail has an explicit small bound. -/
theorem tsum_factorialCauchyRescaledThresholdTail_le
    {L : ℝ} (hL : 1 ≤ L) :
    (∑' m : ℕ, factorialCauchyRescaledThresholdTail L m) ≤
      ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) * 20 := by
  calc
    (∑' m : ℕ, factorialCauchyRescaledThresholdTail L m) ≤
        ∑' m : ℕ,
          ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) *
            factorialCauchyThresholdTail m :=
      ENNReal.tsum_le_tsum fun m ↦
        factorialCauchyRescaledThresholdTail_le_common_factor hL m
    _ = ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) *
        (∑' m : ℕ, factorialCauchyThresholdTail m) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) * 20 := by
      gcongr
      exact tsum_factorialCauchyThresholdTail_le_twenty

/-- Restricting to the positive derivative orders only improves the rescaled tail budget. -/
theorem tsum_positiveOrder_factorialCauchyRescaledThresholdTail_le
    {L : ℝ} (hL : 1 ≤ L) :
    (∑' m : {m : ℕ // 0 < m}, factorialCauchyRescaledThresholdTail L m) ≤
      ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) * 20 := by
  calc
    (∑' m : {m : ℕ // 0 < m}, factorialCauchyRescaledThresholdTail L m) ≤
        ∑' m : {m : ℕ // m ∈ Set.univ}, factorialCauchyRescaledThresholdTail L m := by
      exact ENNReal.tsum_mono_subtype
        (fun m : ℕ => factorialCauchyRescaledThresholdTail L m)
        (show {m : ℕ | 0 < m} ⊆ Set.univ by exact fun _ _ => Set.mem_univ _)
    _ = ∑' m : ℕ, factorialCauchyRescaledThresholdTail L m := by
      rw [tsum_subtype]
      simp
    _ ≤ _ := tsum_factorialCauchyRescaledThresholdTail_le hL

/-- The finite hidden-row union costs exactly one factor of the width. -/
theorem tsum_finiteRow_positiveOrder_factorialCauchyRescaledThresholdTail_le
    (r : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (∑' p : Fin r × {m : ℕ // 0 < m},
      factorialCauchyRescaledThresholdTail L p.2) ≤
      (r : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) * 20) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  calc
    ∑ i : Fin r, ∑' m : {m : ℕ // 0 < m},
        factorialCauchyRescaledThresholdTail L m ≤
        ∑ _i : Fin r,
          ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) * 20 := by
      apply Finset.sum_le_sum
      intro i _
      exact tsum_positiveOrder_factorialCauchyRescaledThresholdTail_le hL
    _ = (r : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) * 20) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Under the literal initialization law, the rescaled all-positive-order derivative event has
the explicit finite-row budget.  This is the probability half of the rescaled Cauchy event. -/
theorem initialization_allPositiveOrder_rescaledFactorialCauchy_absTail_measure_le
    (n r : ℕ) (hn : n ≠ 0) {L : ℝ} (hL : 1 ≤ L) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent n r
        (factorialCauchyRescaledThreshold L)) ≤
      (r : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (-(3 / 512 : ℝ) * (L ^ 2 - 1))) * 20) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent n r
          (factorialCauchyRescaledThreshold L)) ≤
        ∑' p : Fin r × {m : ℕ // 0 < m},
          factorialCauchyRescaledThresholdTail L p.2 := by
      simpa only [factorialCauchyRescaledThresholdTail] using
        (initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamily_absTail_measure_le_four_pow_div_three
          n r (factorialCauchyRescaledThreshold L) hn
          (fun m hm ↦ mul_pos hLpos (factorialCauchyThreshold_pos hm)))
    _ ≤ _ := tsum_finiteRow_positiveOrder_factorialCauchyRescaledThresholdTail_le r hL

/-- The common amplitude that allocates a total derivative-tail failure budget `δ` across
all positive orders and all `r` hidden rows. -/
def factorialCauchyAllOrderCalibrationAmplitude (r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (1 + (512 / 3 : ℝ) * Real.log (20 * (r : ℝ) / δ))

/-- The calibrated amplitude is at least one whenever the requested failure budget is in its
nontrivial range. -/
theorem one_le_factorialCauchyAllOrderCalibrationAmplitude
    {r : ℕ} {δ : ℝ} (hr : r ≠ 0) (hδ : 0 < δ) (hsmall : δ ≤ 20 * (r : ℝ)) :
    1 ≤ factorialCauchyAllOrderCalibrationAmplitude r δ := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hratio : 1 ≤ 20 * (r : ℝ) / δ :=
    (le_div_iff₀ hδ).mpr (by simpa using hsmall)
  have hlog : 0 ≤ Real.log (20 * (r : ℝ) / δ) := Real.log_nonneg hratio
  have harg : 0 ≤ 1 + (512 / 3 : ℝ) * Real.log (20 * (r : ℝ) / δ) := by positivity
  have hsq : factorialCauchyAllOrderCalibrationAmplitude r δ ^ 2 =
      1 + (512 / 3 : ℝ) * Real.log (20 * (r : ℝ) / δ) := by
    unfold factorialCauchyAllOrderCalibrationAmplitude
    exact Real.sq_sqrt harg
  have hnonneg : 0 ≤ factorialCauchyAllOrderCalibrationAmplitude r δ := by
    unfold factorialCauchyAllOrderCalibrationAmplitude
    exact Real.sqrt_nonneg _
  nlinarith

/-- The rescaled row budget evaluates exactly to the requested failure allocation. -/
theorem factorialCauchyAllOrderCalibration_rowBudget_eq
    {r : ℕ} {δ : ℝ} (hr : r ≠ 0) (hδ : 0 < δ) (hsmall : δ ≤ 20 * (r : ℝ)) :
    (r : ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp
        (-(3 / 512 : ℝ) * (factorialCauchyAllOrderCalibrationAmplitude r δ ^ 2 - 1))) * 20) =
      ENNReal.ofReal δ := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hratio : 1 ≤ 20 * (r : ℝ) / δ :=
    (le_div_iff₀ hδ).mpr (by simpa using hsmall)
  have hratioPos : 0 < 20 * (r : ℝ) / δ := by positivity
  have hlog : 0 ≤ Real.log (20 * (r : ℝ) / δ) := Real.log_nonneg hratio
  have harg : 0 ≤ 1 + (512 / 3 : ℝ) * Real.log (20 * (r : ℝ) / δ) := by positivity
  have hcalibration : (3 / 512 : ℝ) *
      (factorialCauchyAllOrderCalibrationAmplitude r δ ^ 2 - 1) =
      Real.log (20 * (r : ℝ) / δ) := by
    unfold factorialCauchyAllOrderCalibrationAmplitude
    rw [Real.sq_sqrt harg]
    ring
  have htwenty : (20 : ℝ≥0∞) = ENNReal.ofReal (20 : ℝ) := by norm_num
  rw [← ENNReal.ofReal_natCast r, htwenty]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
  congr 1
  rw [show -(3 / 512 : ℝ) *
      (factorialCauchyAllOrderCalibrationAmplitude r δ ^ 2 - 1) =
      -((3 / 512 : ℝ) *
        (factorialCauchyAllOrderCalibrationAmplitude r δ ^ 2 - 1)) by ring]
  rw [hcalibration, Real.exp_neg, Real.exp_log hratioPos]
  field_simp

/-- The literal all-order initialized hidden derivative event can be assigned any positive
budget `δ`, with a single row-aware Cauchy amplitude. -/
theorem initialization_allPositiveOrder_calibratedFactorialCauchy_absTail_measure_le
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 20 * (r : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent n r
        (factorialCauchyRescaledThreshold
          (factorialCauchyAllOrderCalibrationAmplitude r δ))) ≤
      ENNReal.ofReal δ := by
  have hscale := one_le_factorialCauchyAllOrderCalibrationAmplitude hr hδ hsmall
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent n r
          (factorialCauchyRescaledThreshold
            (factorialCauchyAllOrderCalibrationAmplitude r δ))) ≤
        (r : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp
            (-(3 / 512 : ℝ) * (factorialCauchyAllOrderCalibrationAmplitude r δ ^ 2 - 1))) * 20) :=
      initialization_allPositiveOrder_rescaledFactorialCauchy_absTail_measure_le n r hn hscale
    _ = ENNReal.ofReal δ := factorialCauchyAllOrderCalibration_rowBudget_eq hr hδ hsmall

end

end MMNNTrain
