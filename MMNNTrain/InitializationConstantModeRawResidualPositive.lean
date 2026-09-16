import MMNNTrain.InitializationConstantModeRawResidualCalibration

/-!
Positive scalar specialization of the constant-mode raw-residual handoff.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The coefficient retained after spending one quarter of a positive scalar
covariance floor on relative residual error. -/
def constantModeRelativeCoefficient (lambda : ℝ) : ℝ :=
  (lambda / 2) / (1 + lambda / 4) ^ 2

theorem constantModeRelativeCoefficient_pos {lambda : ℝ} (hlambda : 0 < lambda) :
    0 < constantModeRelativeCoefficient lambda := by
  unfold constantModeRelativeCoefficient
  apply div_pos
  · linarith
  · exact sq_pos_of_pos (by linarith)

/-- A positive constant covariance floor and relative error `lambda / 4`
give a positive homogeneous raw covariance lower form. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_constantMode_positiveRelative
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (a lambda : ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (hmode : (n : ℝ) * lambda ≤
      (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2)
    (hlambda : 0 < lambda)
    (hrelative : ‖f - a • RealTrigPolynomial.oneL2‖ ≤
      (lambda / 4) * ‖a • RealTrigPolynomial.oneL2‖) :
    constantModeRelativeCoefficient lambda * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  have hepsilon : 0 ≤ lambda / 4 := by positivity
  have hgap : 0 ≤ lambda - 2 * (lambda / 4) := by linarith
  have hcalibrated :=
    normalizedOutputFeatureCovariance_quadratic_lower_of_constantMode_relative_calibrated
      hn z a lambda (lambda / 4) f hmode hepsilon hrelative hgap
  have hcoefficient :
      (lambda - 2 * (lambda / 4)) / (1 + lambda / 4) ^ 2 =
        constantModeRelativeCoefficient lambda := by
    unfold constantModeRelativeCoefficient
    ring
  rw [hcoefficient] at hcalibrated
  exact hcalibrated

end

end MMNNTrain
