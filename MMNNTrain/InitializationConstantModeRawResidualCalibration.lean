import MMNNTrain.InitializationConstantModeRawResidual

/-!
The scalar calibration for the constant-mode raw-residual covariance bridge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A positive scalar gap `lambda - 2 epsilon` selects the largest direct
relative-residual coefficient, without leaving an auxiliary `kappa` premise. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_constantMode_relative_calibrated
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (a lambda epsilon : ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (hmode : (n : ℝ) * lambda ≤
      (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2)
    (hepsilon : 0 ≤ epsilon)
    (hrelative : ‖f - a • RealTrigPolynomial.oneL2‖ ≤
      epsilon * ‖a • RealTrigPolynomial.oneL2‖)
    (hgap : 0 ≤ lambda - 2 * epsilon) :
    ((lambda - 2 * epsilon) / (1 + epsilon) ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  let kappa : ℝ := (lambda - 2 * epsilon) / (1 + epsilon) ^ 2
  have hdenom_pos : 0 < (1 + epsilon) ^ 2 := sq_pos_of_pos (by linarith)
  have hkappa : 0 ≤ kappa := div_nonneg hgap hdenom_pos.le
  have hscale : kappa * (1 + epsilon) ^ 2 ≤ lambda - 2 * epsilon := by
    dsimp only [kappa]
    rw [div_mul_cancel₀ _ (ne_of_gt hdenom_pos)]
  exact normalizedOutputFeatureCovariance_quadratic_lower_of_constantMode_relative
    hn z a lambda epsilon kappa f hmode hepsilon hrelative hkappa hscale

end

end MMNNTrain
