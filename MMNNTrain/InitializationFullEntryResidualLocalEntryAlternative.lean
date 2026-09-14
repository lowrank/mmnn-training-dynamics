import MMNNTrain.InitializationFullEntryManuscriptBudgetResidualLocalHitting
import MMNNTrain.InitializationPostEntryLowerResidualCaptureOrPL

/-!
The lower-residual-shell entry certificate uses the same local target-projection
data as the transported stopped-ball PL route.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The residual-local target-projection hypothesis on the transported ball
also supplies the lower-shell time-zero capture-or-PL alternative. -/
theorem initializationFullEntryResidualL2LowerShellEvent_entryAlternative_of_residualLocalData
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor etaKick etaInfinity rho qTail epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hrho : 0 ≤ rho)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (M : ℕ) {δ τ d : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual : ∀ parameters,
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
        etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖)
    (qEntry entryRadius : ℝ)
    (hqEntry : qEntry =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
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
  apply target.fullEntryEvent_populationGradientStep_pl_of_targetProjectionResidual_det
    B A W H hB hA hW z hz.1 etaKick hn M hδ hτ hd hdet relativeError hrelativeError_nonneg
      hrelativeError hcoefficient hraw qEntry entryRadius hqEntry hentryRadius.le hentryMargin
  exact target.mem_initializationFullEntryResidualL2LowerShellEvent_relative_residual
    B A W H residualFloor entryRadius etaKick hz hentryRadius.le hfloor

end RealTrigPolynomial

end

end MMNNTrain
