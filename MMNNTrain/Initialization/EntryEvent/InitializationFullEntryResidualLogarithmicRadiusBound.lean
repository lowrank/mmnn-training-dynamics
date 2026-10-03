import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormLogarithmicTail

/-!
# Logarithmic bound for the full-entry residual radius

The trainable Gaussian threshold and the frozen residual norm radius together
have a fixed logarithmic envelope at any fixed tail exponents.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The frozen residual norm radius is bounded by a linear function of `log n`. -/
theorem eventually_frozenResidualNormLogarithmicRadius_le_log
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      frozenResidualNormLogarithmicRadius n D ≤ 1 + D * Real.log (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
  have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_self (by linarith)
  have hDlog : D * Real.log (Real.log (n : ℝ)) ≤ D * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hll hD
  have harg : 0 ≤ 2 * (D * Real.log (Real.log (n : ℝ)) + 1 / 3) := by
    have hllnonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hn
    positivity
  rw [frozenResidualNormLogarithmicRadius]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (D * Real.log (n : ℝ))]

/-- A fixed logarithmic envelope for the Gaussian trainable threshold, target offset,
and frozen residual norm radius. -/
theorem eventually_fullEntryResidualRadius_le_log
    {R D₁ D₂ : ℝ} (target : RealTrigPolynomial)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    ∀ᶠ n : ℕ in atTop,
      fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n D₁) + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n D₂ ≤
          (3 + target.coefficientSum + D₂) * Real.log (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
      (R := R) hD₁,
    eventually_frozenResidualNormLogarithmicRadius_le_log hD₂,
    hlog.eventually (eventually_ge_atTop 1)] with n hthreshold hradius hn
  have hcoeff : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  nlinarith

end

end MMNNTrain
