import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The sphere-net projected-row threshold at the sample-covariance scale

The half-domain Gaussian moment-generating factor contributes at most `7n/20`
to the threshold logarithm. Thus a mesh/failure log charge of at most `n/40`
gives an explicit `n/(2r)` net threshold. This scalar lemma does not use the
row-energy truncation from the older uniformization argument.
-/

namespace MMNNTrain

noncomputable section

/-- Exact half-domain MGF logarithm for the initialized outer weights. -/
private theorem projectedRow_halfMgf_log_eq (n r : ℕ) (hr : 0 < r) :
    Real.log (initializationOuterWeightProjectedEnergyHalfMgfFactor n r) =
      (n : ℝ) * Real.log 2 / 2 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hvariance :
      (3 * (r : ℝ) / 2) * (outerWeightVariance r : ℝ) = 1 / 2 := by
    rw [outerWeightVariance_coe]
    field_simp [ne_of_gt hrpos]
  unfold initializationOuterWeightProjectedEnergyHalfMgfFactor
  rw [hvariance, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [Real.log_pow, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- If the finite-net and failure-budget logarithm costs at most one fortieth
of the sample count, its threshold is at most half the covariance scale. -/
theorem initializationOuterWeightProjectedEnergyNetThreshold_le_half_div
    (n r : ℕ) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    (hmesh : Real.log ((((8 * r + 1) ^ r : ℕ) : ℝ) / δ) ≤ (n : ℝ) / 40) :
    initializationOuterWeightProjectedEnergyNetThreshold n r δ ≤
      (n : ℝ) / (2 * (r : ℝ)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hFpos : 0 < initializationOuterWeightProjectedEnergyHalfMgfFactor n r := by
    unfold initializationOuterWeightProjectedEnergyHalfMgfFactor
    have hvariance :
        (3 * (r : ℝ) / 2) * (outerWeightVariance r : ℝ) = 1 / 2 := by
      rw [outerWeightVariance_coe]
      field_simp [ne_of_gt hrpos]
    rw [hvariance]
    positivity
  have hNpos : 0 < (((8 * r + 1) ^ r : ℕ) : ℝ) := by positivity
  have hmeshpos : 0 < (((8 * r + 1) ^ r : ℕ) : ℝ) / δ :=
    div_pos hNpos hδ
  have hlogtwo : Real.log 2 ≤ (7 / 10 : ℝ) := by
    have h := Real.log_two_lt_d9
    linarith
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hFlog : Real.log (initializationOuterWeightProjectedEnergyHalfMgfFactor n r) ≤
      7 * (n : ℝ) / 20 := by
    rw [projectedRow_halfMgf_log_eq n r hr]
    nlinarith
  have hlog : Real.log
        (initializationOuterWeightProjectedEnergyHalfMgfFactor n r *
          (((8 * r + 1) ^ r : ℕ) : ℝ) / δ) ≤ 3 * (n : ℝ) / 8 := by
    rw [show initializationOuterWeightProjectedEnergyHalfMgfFactor n r *
        (((8 * r + 1) ^ r : ℕ) : ℝ) / δ =
          initializationOuterWeightProjectedEnergyHalfMgfFactor n r *
            ((((8 * r + 1) ^ r : ℕ) : ℝ) / δ) by ring]
    rw [Real.log_mul (ne_of_gt hFpos) (ne_of_gt hmeshpos)]
    linarith
  unfold initializationOuterWeightProjectedEnergyNetThreshold
  have hcoeff : 0 ≤ (4 / (3 * (r : ℝ)) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hcoeff
  calc
    4 / (3 * (r : ℝ)) * Real.log
        (initializationOuterWeightProjectedEnergyHalfMgfFactor n r *
          (((8 * r + 1) ^ r : ℕ) : ℝ) / δ) ≤
      4 / (3 * (r : ℝ)) * (3 * (n : ℝ) / 8) := hmul
    _ = (n : ℝ) / (2 * (r : ℝ)) := by
      field_simp [ne_of_gt hrpos]
      ring

/-- A directly readable sufficient sample-size condition: the sample count
dominates forty times the sphere-net cardinality and failure logarithms. -/
theorem initializationOuterWeightProjectedEnergyNetThreshold_le_half_div_of_size
    (n r : ℕ) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    (hsize : (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
      Real.log δ⁻¹ ≤ (n : ℝ) / 40) :
    initializationOuterWeightProjectedEnergyNetThreshold n r δ ≤
      (n : ℝ) / (2 * (r : ℝ)) := by
  have hbase : (0 : ℝ) < ((8 * r + 1 : ℕ) : ℝ) := by positivity
  have hpow : (0 : ℝ) < (((8 * r + 1) ^ r : ℕ) : ℝ) := by positivity
  apply initializationOuterWeightProjectedEnergyNetThreshold_le_half_div n r hr hδ
  calc
    Real.log ((((8 * r + 1) ^ r : ℕ) : ℝ) / δ) =
        (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) + Real.log δ⁻¹ := by
      rw [Nat.cast_pow, Real.log_div (pow_ne_zero _ hbase.ne') hδ.ne',
        Real.log_pow, Real.log_inv]
      ring
    _ ≤ (n : ℝ) / 40 := hsize

end

end MMNNTrain
