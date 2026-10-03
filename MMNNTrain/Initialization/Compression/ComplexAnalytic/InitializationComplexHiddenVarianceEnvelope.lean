import MMNNTrain.Model.MathematicalAdapters.ComplexSineEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFixedPointTail

/-!
Deterministic variance envelopes for the real and imaginary parts of a
centered complex hidden coordinate.  The statements bound only the exact
fixed-point variance proxies; they carry no tail, conditioning, finite-net,
circle-supremum, or outer-layer assertion.
-/

namespace MMNNTrain

open scoped BigOperators NNReal

noncomputable section

/-- A bounded-frequency complex inner sine has an explicit squared envelope
at one point of a bounded disk. -/
theorem complexInnerFeature_norm_sq_le_exp_two_mul
    {n r : ℕ} (fixed : FixedParameters n r) (j : Fin n) (ζ : ℂ)
    {R Ω : ℝ} (hΩ : 0 ≤ Ω) (hζ : ‖ζ‖ ≤ R)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω) :
    ‖complexInnerFeature fixed j ζ‖ ^ 2 ≤ Real.exp (2 * Ω * R) := by
  have hphase : |fixed.innerFrequency j * ζ.im| ≤ Ω * R := by
    calc
      |fixed.innerFrequency j * ζ.im| = |fixed.innerFrequency j| * |ζ.im| :=
        abs_mul _ _
      _ ≤ Ω * R := mul_le_mul (hfrequency j)
        (le_trans (Complex.abs_im_le_norm ζ) hζ) (abs_nonneg _) hΩ
  have hnorm : ‖complexInnerFeature fixed j ζ‖ ≤ Real.exp (Ω * R) := by
    calc
      ‖complexInnerFeature fixed j ζ‖ ≤
          Real.exp |((fixed.innerFrequency j : ℂ) * ζ + fixed.innerPhase j).im| := by
        simpa [complexInnerFeature] using
          norm_complex_sin_le_exp_abs_im
            ((fixed.innerFrequency j : ℂ) * ζ + fixed.innerPhase j)
      _ = Real.exp |fixed.innerFrequency j * ζ.im| := by simp [Complex.mul_im]
      _ ≤ Real.exp (Ω * R) := Real.exp_le_exp.mpr hphase
  calc
    ‖complexInnerFeature fixed j ζ‖ ^ 2 ≤ (Real.exp (Ω * R)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = Real.exp (2 * Ω * R) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

/-- The real coordinate of a complex inner sine obeys the same squared
envelope. -/
theorem complexInnerFeature_re_sq_le_exp_two_mul
    {n r : ℕ} (fixed : FixedParameters n r) (j : Fin n) (ζ : ℂ)
    {R Ω : ℝ} (hΩ : 0 ≤ Ω) (hζ : ‖ζ‖ ≤ R)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω) :
    (complexInnerFeature fixed j ζ).re ^ 2 ≤ Real.exp (2 * Ω * R) := by
  calc
    (complexInnerFeature fixed j ζ).re ^ 2 =
        (complexInnerFeature fixed j ζ).re * (complexInnerFeature fixed j ζ).re := by ring
    _ ≤ Complex.normSq (complexInnerFeature fixed j ζ) :=
      Complex.re_sq_le_normSq _
    _ = ‖complexInnerFeature fixed j ζ‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
    _ ≤ Real.exp (2 * Ω * R) :=
      complexInnerFeature_norm_sq_le_exp_two_mul fixed j ζ hΩ hζ hfrequency

/-- The imaginary coordinate of a complex inner sine obeys the same squared
envelope. -/
theorem complexInnerFeature_im_sq_le_exp_two_mul
    {n r : ℕ} (fixed : FixedParameters n r) (j : Fin n) (ζ : ℂ)
    {R Ω : ℝ} (hΩ : 0 ≤ Ω) (hζ : ‖ζ‖ ≤ R)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω) :
    (complexInnerFeature fixed j ζ).im ^ 2 ≤ Real.exp (2 * Ω * R) := by
  calc
    (complexInnerFeature fixed j ζ).im ^ 2 =
        (complexInnerFeature fixed j ζ).im * (complexInnerFeature fixed j ζ).im := by ring
    _ ≤ Complex.normSq (complexInnerFeature fixed j ζ) :=
      Complex.im_sq_le_normSq _
    _ = ‖complexInnerFeature fixed j ζ‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
    _ ≤ Real.exp (2 * Ω * R) :=
      complexInnerFeature_norm_sq_le_exp_two_mul fixed j ζ hΩ hζ hfrequency

/-- On a bounded complex disk, the real-part hidden-row variance proxy is at
most the squared complex-sine envelope divided by three. -/
theorem complexHiddenRealVarianceProxy_le_exp_two_mul_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (ζ : ℂ) (hn : n ≠ 0)
    {R Ω : ℝ} (hΩ : 0 ≤ Ω) (hζ : ‖ζ‖ ≤ R)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω) :
    (complexHiddenRealVarianceProxy fixed ζ : ℝ) ≤ Real.exp (2 * Ω * R) / 3 := by
  unfold complexHiddenRealVarianceProxy hiddenWeightRowLinearVarianceProxy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [trainableVariance_coe, ← Finset.sum_mul]
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ j, (complexInnerFeature fixed j ζ).re ^ 2 ≤
      (n : ℝ) * Real.exp (2 * Ω * R) := by
    calc
      ∑ j, (complexInnerFeature fixed j ζ).re ^ 2 ≤
          ∑ _j : Fin n, Real.exp (2 * Ω * R) := by
        exact Finset.sum_le_sum fun j _ =>
          complexInnerFeature_re_sq_le_exp_two_mul fixed j ζ hΩ hζ hfrequency
      _ = (n : ℝ) * Real.exp (2 * Ω * R) := by simp
  calc
    (∑ j, (complexInnerFeature fixed j ζ).re ^ 2) * (1 / (3 * (n : ℝ))) =
        1 / (3 * (n : ℝ)) * ∑ j, (complexInnerFeature fixed j ζ).re ^ 2 := by ring
    _ ≤
        1 / (3 * (n : ℝ)) * ((n : ℝ) * Real.exp (2 * Ω * R)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp (2 * Ω * R) / 3 := by field_simp

/-- On a bounded complex disk, the imaginary-part hidden-row variance proxy
is at most the squared complex-sine envelope divided by three. -/
theorem complexHiddenImagVarianceProxy_le_exp_two_mul_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (ζ : ℂ) (hn : n ≠ 0)
    {R Ω : ℝ} (hΩ : 0 ≤ Ω) (hζ : ‖ζ‖ ≤ R)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω) :
    (complexHiddenImagVarianceProxy fixed ζ : ℝ) ≤ Real.exp (2 * Ω * R) / 3 := by
  unfold complexHiddenImagVarianceProxy hiddenWeightRowLinearVarianceProxy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [trainableVariance_coe, ← Finset.sum_mul]
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ j, (complexInnerFeature fixed j ζ).im ^ 2 ≤
      (n : ℝ) * Real.exp (2 * Ω * R) := by
    calc
      ∑ j, (complexInnerFeature fixed j ζ).im ^ 2 ≤
          ∑ _j : Fin n, Real.exp (2 * Ω * R) := by
        exact Finset.sum_le_sum fun j _ =>
          complexInnerFeature_im_sq_le_exp_two_mul fixed j ζ hΩ hζ hfrequency
      _ = (n : ℝ) * Real.exp (2 * Ω * R) := by simp
  calc
    (∑ j, (complexInnerFeature fixed j ζ).im ^ 2) * (1 / (3 * (n : ℝ))) =
        1 / (3 * (n : ℝ)) * ∑ j, (complexInnerFeature fixed j ζ).im ^ 2 := by ring
    _ ≤
        1 / (3 * (n : ℝ)) * ((n : ℝ) * Real.exp (2 * Ω * R)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp (2 * Ω * R) / 3 := by field_simp

end

end MMNNTrain
