import MMNNTrain.InitializationConstantModeRawResidualEvents
import MMNNTrain.InitializationFirstKickCaptureOrPL

/-!
The rank-one constant-covariance route at the literal first gradient kick.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The full-entry output-feature displacement charged by the first kick. -/
def constantModeFirstKickFeatureError (target : RealTrigPolynomial) (n r : ℕ)
    (B A W eta : ℝ) : ℝ :=
  (r : ℝ) * W *
    (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
      (B + (n : ℝ) * A + target.coefficientSum))

/-- The corresponding full-entry normalized-`L²` residual displacement. -/
def constantModeFirstKickResidualError (target : RealTrigPolynomial) (n r : ℕ)
    (B A W eta : ℝ) : ℝ :=
  (n : ℝ) * A * constantModeFirstKickFeatureError target n r B A W eta +
    ((n : ℝ) + 1) * |eta| * (B + (n : ℝ) * A + target.coefficientSum)

/-- The constant covariance floor after paying first-kick feature movement. -/
def constantModeFirstKickCoefficient (target : RealTrigPolynomial) (n r : ℕ)
    (B A W eta lambda : ℝ) : ℝ :=
  constantModeRelativeCoefficient lambda -
    2 * constantModeFirstKickFeatureError target n r B A W eta

/-- On full entry, the complement of the constant-mode raw covariance event
gives the exact first-kick capture-or-PL alternative after scalar calibration. -/
theorem fullEntryEvent_populationGradientStep_capture_or_pl_of_constantModeRawCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (eta : ℝ) (hn : n ≠ 0) (a lambda epsilon rho : ℝ) (hepsilon : 0 ≤ epsilon)
    (hrho : 0 < rho)
    (hmargin : 0 ≤
      constantModeFirstKickCoefficient target n r B A W eta lambda - 2 * rho)
    (hsmall : (1 + rho) * constantModeFirstKickResidualError target n r B A W eta ≤
      rho * Real.sqrt (2 * epsilon))
    (hgood : z ∉ initializationConstantModeRawCovarianceBadEvent target n r a lambda) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.eval ≤ epsilon ∨
      (n : ℝ) *
          (constantModeFirstKickCoefficient target n r B A W eta lambda - 2 * rho) *
          (2 * populationLoss (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
                target.eval)
              eta)
            target.eval) ≤
        (1 + rho) ^ 2 *
          trainableNormSq
            (populationGradient (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
                  target.eval)
                eta)
              target.eval) := by
  change ¬ inner ℝ
      (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval))
      (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval) <
      constantModeRelativeCoefficient lambda *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ^ 2 at hgood
  have hraw : constantModeRelativeCoefficient lambda *
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval) :=
    le_of_not_gt hgood
  apply fullEntryEvent_populationGradientStep_capture_or_pl_of_energy
    B A W H hB hA hW z hz target eta hn
    (constantModeFirstKickCoefficient target n r B A W eta lambda) rho epsilon
    hepsilon hrho hmargin
  · simpa only [constantModeFirstKickCoefficient, constantModeFirstKickFeatureError,
      constantModeFirstKickResidualError] using
      fullEntryEvent_trainableNormSq_populationGradientStep_lower_of_rawResidualCovariance
        B A W H hB hA hW z hz target eta hn (constantModeRelativeCoefficient lambda) hraw
  · simpa only [constantModeFirstKickResidualError, constantModeFirstKickFeatureError] using hsmall

end

end MMNNTrain
