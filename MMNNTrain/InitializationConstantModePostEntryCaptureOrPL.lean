import MMNNTrain.InitializationConstantModeFirstKickCaptureOrPL
import MMNNTrain.InitializationPostEntryCaptureOrPL

/-!
The constant-mode first-kick alternative at time zero of the post-entry run.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The constant-mode raw covariance event supplies the exact initialized
post-entry capture-or-PL alternative after the displayed scalar normalization. -/
theorem fullEntryEvent_initializedMMNNPostEntry_capture_or_pl_of_constantModeRawCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (hn : n ≠ 0)
    (a lambda epsilon rho nmu : ℝ) (hepsilon : 0 ≤ epsilon) (hrho : 0 < rho)
    (hmargin : 0 ≤
      constantModeFirstKickCoefficient target n r B A W etaKick lambda - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 =
      2 * (n : ℝ) *
        (constantModeFirstKickCoefficient target n r B A W etaKick lambda - 2 * rho))
    (hsmall : (1 + rho) *
      constantModeFirstKickResidualError target n r B A W etaKick ≤
        rho * Real.sqrt (2 * epsilon))
    (hgood : z ∉ initializationConstantModeRawCovarianceBadEvent target n r a lambda) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  apply initializedMMNNPostEntry_capture_or_pl_of_firstKick target etaKick etaInfinity z epsilon nmu
  apply capture_or_pl_of_scaled_energy_lower
    _ _ (n : ℝ) (constantModeFirstKickCoefficient target n r B A W etaKick lambda)
      rho nmu epsilon hrho hscale
  exact fullEntryEvent_populationGradientStep_capture_or_pl_of_constantModeRawCovariance
    target B A W H hB hA hW z hz etaKick hn a lambda epsilon rho hepsilon hrho hmargin hsmall
      hgood

end

end MMNNTrain
