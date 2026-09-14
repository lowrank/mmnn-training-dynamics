import MMNNTrain.InitializationFirstKickLowerResidualPL
import MMNNTrain.InitializationFirstKickRawTaylorTargetResidual
import MMNNTrain.InitializationPostEntryCaptureOrPL
import MMNNTrain.InitializationFullEntryManuscriptBudgetResidualLocalHitting

/-!
The time-zero capture-or-PL alternative on the full-entry lower-residual shell
for the uncut direct-Taylor target Gram.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The raw determinant-only first-kick PL estimate applies on the lower
residual shell once its absolute movement budget fits the shell floor. -/
theorem initializationFullEntryResidualL2LowerShellEvent_populationGradientStep_pl_ofRawTaylorDet
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (eta : ℝ) (hn : n ≠ 0) (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho : ℝ)
    (hq : q =
      (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
          (1 - epsilon) ^ 2 - 2 * epsilon -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 ≤ rho) (hmargin : 0 ≤ q - 2 * rho)
    (hfloor :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |eta| * (B + (n : ℝ) * A + target.coefficientSum) ≤
      rho * residualFloor) :
    (n : ℝ) * (q - 2 * rho) *
        (2 * populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) ≤
      (1 + rho) ^ 2 *
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.eval) := by
  apply target.fullEntryEvent_populationGradientStep_pl_ofRawTaylorDet_error
    B A W H hB hA hW z hz.1 eta hn M hdelta hd hdet epsilon hepsilon_nonneg hepsilon
      hcoefficient hresidual q rho hq hrho hmargin
  exact target.mem_initializationFullEntryResidualL2LowerShellEvent_relative_residual
    B A W H residualFloor rho eta hz hrho hfloor

/-- The transported raw determinant and relative-residual data supply the
literal time-zero capture-or-PL alternative on the lower-residual shell. -/
theorem initializationFullEntryResidualL2LowerShellEvent_entryAlternative_ofRawTaylorDet
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor etaKick etaInfinity rho qTail epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hrho : 0 ≤ rho)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hresidual : ∀ parameters,
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
        etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖)
    (qEntry entryRadius : ℝ)
    (hqEntry : qEntry =
      (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hentryRadius : 0 < entryRadius) (hentryMargin : 0 ≤ qEntry - 2 * entryRadius)
    (hentryScale :
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail *
          (1 + entryRadius) ^ 2 = 2 * (n : ℝ) * (qEntry - 2 * entryRadius))
    (hfloor :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) ≤
      entryRadius * residualFloor) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail *
          initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
  have hlocalRadius : 0 ≤
      etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 := by
    exact add_nonneg (mul_nonneg hetaKick (Real.sqrt_nonneg _))
      (div_nonneg (mul_nonneg (by norm_num) hrho) (by norm_num))
  have hraw := hresidual (decodeInitialization z).2 (by
    simpa [trainableEuclideanDistance] using hlocalRadius)
  apply initializedMMNNPostEntry_capture_or_pl_of_firstKick target etaKick etaInfinity z epsilon
    (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail)
  apply capture_or_pl_of_scaled_energy_lower _ _ (n : ℝ) qEntry entryRadius
    (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho qTail) epsilon
    hentryRadius hentryScale
  right
  apply
    target.initializationFullEntryResidualL2LowerShellEvent_populationGradientStep_pl_ofRawTaylorDet
    B A W H residualFloor hB hA hW z hz etaKick hn M hdelta hd hdet relativeError
      hrelativeError_nonneg hrelativeError hcoefficient hraw qEntry entryRadius hqEntry
      hentryRadius.le hentryMargin
  exact hfloor

end RealTrigPolynomial

end

end MMNNTrain
