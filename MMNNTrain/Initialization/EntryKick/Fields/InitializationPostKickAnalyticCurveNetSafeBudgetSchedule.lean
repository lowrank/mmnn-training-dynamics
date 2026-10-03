import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetSafeBudgetCalibration

/-!
# A closed safe-parametrix budget schedule

This file assigns fixed target-dependent shares to the two population basis
defects and to the analytic-net operator comparison.  The resulting arithmetic
is independent of the sample and leaves a strict margin in the final
parametrix budget.
-/

namespace MMNNTrain

open Set

noncomputable section

namespace RealTrigPolynomial

/-- Common allowance for each of the constant and centered-target population
parametrix defects. -/
def initializationPostFirstKickSafeDefectBasisTolerance
    (target : RealTrigPolynomial) : ℝ :=
  1 / (4 * (1 + Real.sqrt target.centeredTargetL2Energy⁻¹))

/-- Allowance for the empirical--population operator error. -/
def initializationPostKickSafeAnalyticNetOperatorTolerance
    (r : ℕ) (target : RealTrigPolynomial) (upper : ℝ) : ℝ :=
  1 / (4 * (1 +
    initializationPostFirstKickTargetHardCutoffParametrixNormRadius r target upper))

/-- Interior (local plus Gaussian-tail) contribution to one affine population
defect. -/
def initializationPostFirstKickAffineHardCutoffInteriorError
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion lower upper scale U a b : ℝ) : ℝ :=
  let tangentLipschitz := Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C2 := postKickPopulationLocalKernelErrorCoefficient r scale M upper U
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
  let tail := Real.exp (-(a0 / 2) * U ^ 2) * Real.sqrt (Real.pi / (a0 / 2))
  let localError := postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale P a0 a1
  (1 / 4 : ℝ) * (localError + P * tail + P * tail)

/-- Boundary-layer square contribution to one affine population defect. -/
def initializationPostFirstKickAffineHardCutoffBoundaryErrorSq
    (r : ℕ) (target : RealTrigPolynomial) (upper cutoff a b : ℝ) : ℝ :=
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  (V + C / 2) ^ 2 * (2 * cutoff)

/-- The two square budgets are the exact scalar contents of the explicit
affine defect radius. -/
theorem initializationPostFirstKickAffineHardCutoffDefectRadius_le_of_square_budgets
    {n r : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion lower upper scale U cutoff a b tolerance : ℝ)
    (htolerance : 0 ≤ tolerance)
    (hinterior :
      (initializationPostFirstKickAffineHardCutoffInteriorError n r B A W H target
        expansion lower upper scale U a b) ^ 2 ≤ tolerance ^ 2 / 2)
    (hboundary :
      initializationPostFirstKickAffineHardCutoffBoundaryErrorSq
        r target upper cutoff a b ≤ tolerance ^ 2 / 2) :
    initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
        expansion lower upper scale U cutoff a b ≤ tolerance := by
  have hsum :
      (initializationPostFirstKickAffineHardCutoffInteriorError n r B A W H target
          expansion lower upper scale U a b) ^ 2 +
        initializationPostFirstKickAffineHardCutoffBoundaryErrorSq
          r target upper cutoff a b ≤ tolerance ^ 2 := by
    linarith
  unfold initializationPostFirstKickAffineHardCutoffDefectRadius
  rw [Real.sqrt_le_left htolerance]
  simpa only [initializationPostFirstKickAffineHardCutoffInteriorError,
    initializationPostFirstKickAffineHardCutoffBoundaryErrorSq] using hsum

theorem initializationPostFirstKickTargetHardCutoffParametrixNormRadius_nonneg
    (r : ℕ) (target : RealTrigPolynomial) {upper : ℝ} (hupper : 0 ≤ upper) :
    0 ≤ initializationPostFirstKickTargetHardCutoffParametrixNormRadius
      r target upper := by
  unfold initializationPostFirstKickTargetHardCutoffParametrixNormRadius
  apply add_nonneg
  · exact div_nonneg (mul_nonneg (by norm_num) hupper) (Real.sqrt_nonneg _)
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hupper)
          (add_nonneg (abs_nonneg _) target.coefficientSum_nonneg))
        (Real.sqrt_nonneg _))

theorem initializationPostFirstKickSafeDefectBasisTolerance_pos
    (target : RealTrigPolynomial) :
    0 < target.initializationPostFirstKickSafeDefectBasisTolerance := by
  unfold initializationPostFirstKickSafeDefectBasisTolerance
  positivity

theorem initializationPostKickSafeAnalyticNetOperatorTolerance_pos
    (r : ℕ) (target : RealTrigPolynomial) {upper : ℝ} (hupper : 0 ≤ upper) :
    0 < target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper := by
  unfold initializationPostKickSafeAnalyticNetOperatorTolerance
  have := target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius_nonneg
    r hupper
  positivity

/-- Bounding both basis defects by the common scheduled tolerance spends at
most one quarter, hence in particular at most the reserved half-budget. -/
theorem initializationPostFirstKick_defect_half_budget_of_basis_tolerances
    {n r : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion lower upper scale U cutoff : ℝ)
    (hconstant :
      initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcentered :
      initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance) :
    initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff 1 0 +
        Real.sqrt target.centeredTargetL2Energy⁻¹ *
          initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
            expansion lower upper scale U cutoff (-target.cosine 0) 1 ≤ 1 / 2 := by
  let s := Real.sqrt target.centeredTargetL2Energy⁻¹
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : target.initializationPostFirstKickSafeDefectBasisTolerance * (1 + s) =
      1 / 4 := by
    dsimp only [initializationPostFirstKickSafeDefectBasisTolerance, s]
    field_simp
  have hweighted := mul_le_mul_of_nonneg_left hcentered hs
  calc
    _ ≤ target.initializationPostFirstKickSafeDefectBasisTolerance +
        s * target.initializationPostFirstKickSafeDefectBasisTolerance :=
      add_le_add hconstant hweighted
    _ = target.initializationPostFirstKickSafeDefectBasisTolerance * (1 + s) := by ring
    _ = 1 / 4 := ht
    _ ≤ 1 / 2 := by norm_num

/-- Retain the actual quarter-share supplied by the scheduled operator
tolerance, including the closed safe-parametrix norm radius. -/
theorem initializationPostKick_operator_quarter_budget_of_tolerance
    (r : ℕ) (target : RealTrigPolynomial) {upper operatorError : ℝ}
    (hupper : 0 ≤ upper)
    (hoperatorError : operatorError ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    operatorError *
        (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
          r target upper) ≤ 1 / 4 := by
  let R := initializationPostFirstKickTargetHardCutoffParametrixNormRadius r target upper
  have hR : 0 ≤ R :=
    target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius_nonneg r hupper
  have hscheduled :
    target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper * (1 + R) =
        1 / 4 := by
    change (1 / (4 * (1 + R))) * (1 + R) = 1 / 4
    field_simp
  calc
    operatorError * (1 + R) ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper * (1 + R) :=
      mul_le_mul_of_nonneg_right hoperatorError (by positivity)
    _ = 1 / 4 := hscheduled

/-- The scheduled operator tolerance spends exactly one quarter after
multiplication by the closed safe-parametrix norm radius, and therefore lies
strictly inside the reserved half-budget. -/
theorem initializationPostKick_operator_half_budget_of_tolerance
    (r : ℕ) (target : RealTrigPolynomial) {upper operatorError : ℝ}
    (hupper : 0 ≤ upper)
    (hoperatorError : operatorError ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    operatorError *
        (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
          r target upper) < 1 / 2 := by
  exact lt_of_le_of_lt
    (target.initializationPostKick_operator_quarter_budget_of_tolerance r hupper hoperatorError)
    (by norm_num)

/-- Three quarter-shares suffice for the analytic-net error: the fixed-curve
concentration threshold, curve approximation, and endpoint-grid interpolation
each receive one quarter of the scheduled tolerance. -/
theorem initializationPostKickAnalyticCurveNetOperatorError_le_tolerance
    {n r d L N : ℕ} {B A W H step epsilon upper : ℝ}
    (target : RealTrigPolynomial) (expansion : ℝ)
    (hupper : 0 ≤ upper)
    (hepsilon : epsilon ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper / 4)
    (hcurve :
      ((r : ℝ) * W +
          postKickAnalyticCurveCommonEnvelope n r d L
            (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step / 3) *
        (2 * postKickAnalyticCurveGridApproximationError n r d
          (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion) step) ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper / 4)
    (hgrid :
      ((r : ℝ) * W +
          postKickAnalyticCurveCommonEnvelope n r d L
            (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step / 3) *
        (postKickAnalyticCurveGridLipschitz r d L
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step * (4 / N)) ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper / 4) :
    initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B A W H step epsilon target expansion ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper := by
  have htolerance : 0 ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper :=
    (target.initializationPostKickSafeAnalyticNetOperatorTolerance_pos r hupper).le
  unfold initializationPostKickAnalyticCurveNetOperatorError
  rw [mul_add]
  linarith

/-- The scheduled basis and analytic-net inequalities directly discharge the
two hypotheses of the explicit safe-budget splitter. -/
theorem initializationPostFirstKick_explicitSafeBudget_lt_one_of_schedule
    {n r d L N : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion lower upper scale U cutoff step epsilon : ℝ)
    (hupper : 0 ≤ upper)
    (hconstant :
      initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcentered :
      initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hepsilon : epsilon ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper / 4)
    (hcurve :
      ((r : ℝ) * W +
          postKickAnalyticCurveCommonEnvelope n r d L
            (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step / 3) *
        (2 * postKickAnalyticCurveGridApproximationError n r d
          (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion) step) ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper / 4)
    (hgrid :
      ((r : ℝ) * W +
          postKickAnalyticCurveCommonEnvelope n r d L
            (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step / 3) *
        (postKickAnalyticCurveGridLipschitz r d L
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step * (4 / N)) ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper / 4) :
    (initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
        expansion lower upper scale U cutoff 1 0 +
      Real.sqrt target.centeredTargetL2Energy⁻¹ *
        initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff (-target.cosine 0) 1) +
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion *
        (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
          r target upper) < 1 := by
  apply initializationPostFirstKick_explicitSafeBudget_lt_one_of_half_budgets
  · exact target.initializationPostFirstKick_defect_half_budget_of_basis_tolerances
      B A W H expansion lower upper scale U cutoff hconstant hcentered
  · apply target.initializationPostKick_operator_half_budget_of_tolerance r hupper
    exact target.initializationPostKickAnalyticCurveNetOperatorError_le_tolerance
      expansion hupper hepsilon hcurve hgrid

end RealTrigPolynomial

end

end MMNNTrain
