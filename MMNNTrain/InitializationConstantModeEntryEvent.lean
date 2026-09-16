import MMNNTrain.InitializationConstantModePostEntryCaptureOrPL

/-!
The common full-entry and constant raw-covariance event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The event supporting the constant-mode first-kick entry alternative. -/
def initializationConstantModeEntryEvent (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H a lambda : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (initializationConstantModeRawCovarianceBadEvent target n r a lambda)ᶜ

/-- Every member of the common constant-mode entry event has the exact
post-entry capture-or-PL alternative once its scalar budgets close. -/
theorem mem_initializationConstantModeEntryEvent_initializedMMNNPostEntry_capture_or_pl
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (a lambda epsilon rho nmu : ℝ)
    (hz : z ∈ initializationConstantModeEntryEvent target B A W H a lambda)
    (hn : n ≠ 0) (hepsilon : 0 ≤ epsilon) (hrho : 0 < rho)
    (hmargin : 0 ≤
      constantModeFirstKickCoefficient target n r B A W etaKick lambda - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 =
      2 * (n : ℝ) *
        (constantModeFirstKickCoefficient target n r B A W etaKick lambda - 2 * rho))
    (hsmall : (1 + rho) *
      constantModeFirstKickResidualError target n r B A W etaKick ≤
        rho * Real.sqrt (2 * epsilon)) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  change z ∈ fullEntryEvent n r B A W H ∩
    (initializationConstantModeRawCovarianceBadEvent target n r a lambda)ᶜ at hz
  exact fullEntryEvent_initializedMMNNPostEntry_capture_or_pl_of_constantModeRawCovariance
    target B A W H hB hA hW etaKick etaInfinity z hz.1 hn a lambda epsilon rho nmu
      hepsilon hrho hmargin hscale hsmall hz.2

end

end MMNNTrain
