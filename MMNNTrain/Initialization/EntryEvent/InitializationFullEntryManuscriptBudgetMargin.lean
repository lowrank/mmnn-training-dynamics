import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetScalarHitting

/-!
The manuscript energy budget and one width calibration imply the scalar
candidate-step margin used by the full-entry hitting bridge.
-/

namespace MMNNTrain

noncomputable section

/-- The finite manuscript energy budget turns the width calibration
`225 * eta * K <= 2 * N` into the required tangent-energy movement margin. -/
theorem candidateMargin_of_manuscriptBudget_and_widthCalibration
    (eta E K N rho : ℝ) (hE : 0 ≤ E) (heta : 0 ≤ eta)
    (hbudget : 4 * E * eta * N ≤ (3 * rho / 4) ^ 2)
    (hwidth : 225 * eta * K ≤ 2 * N) :
    4 * eta ^ 2 * (2 * K * E) ≤ (rho / 10) ^ 2 := by
  have hfactor : 0 ≤ 4 * eta * E := by positivity
  have hcalibration : 900 * eta ^ 2 * K * E ≤ 8 * eta * E * N := by
    calc
      900 * eta ^ 2 * K * E = (4 * eta * E) * (225 * eta * K) := by ring
      _ ≤ (4 * eta * E) * (2 * N) := mul_le_mul_of_nonneg_left hwidth hfactor
      _ = 8 * eta * E * N := by ring
  have hbudgetSquared : 8 * eta * E * N ≤ 9 * rho ^ 2 / 8 := by
    nlinarith [hbudget]
  have hcombined : 900 * eta ^ 2 * K * E ≤ 9 * rho ^ 2 / 8 :=
    hcalibration.trans hbudgetSquared
  nlinarith [hcombined]

/-- Specializing the scalar bridge to the explicit full-entry tangent cap
removes the candidate margin from the manuscript-budget hypotheses. -/
theorem fullEntryPostEntryTangentMargin_of_manuscriptBudget_and_widthCalibration
    (target : RealTrigPolynomial) {n r : ℕ} (B A W etaKick etaInfinity E rho nmu epsilon : ℝ)
    (hE : 0 ≤ E) (hInfinity : 0 < etaInfinity)
    (z : InitializationCoordinate n r → ℝ)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ (3 * rho / 4) ^ 2)
    (hwidth : 225 * etaInfinity *
      fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho ≤
        2 * initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) :
    4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) ≤
        (rho / 10) ^ 2 := by
  exact candidateMargin_of_manuscriptBudget_and_widthCalibration etaInfinity E
    (fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho)
    (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) rho hE hInfinity.le
    hbudget hwidth

end

end MMNNTrain
