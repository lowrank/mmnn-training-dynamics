import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickTargetResidualPL
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialProbabilityCalibration
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestNormConditional
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
The initialized full-entry/lower-residual shell and its first-kick use.

The residual floor is already charged by the finite-test conditional Gaussian
small-ball estimate.  This file puts that charge into the same event as full
entry, then uses the floor only in the direction in which it is valid: to
absorb the deterministic first-kick residual movement.  It does not turn the
projected-high small-ball estimate into a likely numerator event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- Full entry together with the initialized lower residual-norm shell. -/
def initializationFullEntryResidualL2LowerShellEvent
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor

/-- The lower residual shell converts an absolute first-kick displacement
budget into the relative movement estimate used by the first-kick PL bridge. -/
theorem mem_initializationFullEntryResidualL2LowerShellEvent_relative_residual
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor rho eta : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (hrho : 0 ≤ rho)
    (hfloor :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |eta| * (B + (n : ℝ) * A + target.coefficientSum) ≤
        rho * residualFloor) :
    (n : ℝ) * A * ((r : ℝ) * W *
      (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum))) +
      ((n : ℝ) + 1) * |eta| * (B + (n : ℝ) * A + target.coefficientSum) ≤
        rho * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  exact hfloor.trans (mul_le_mul_of_nonneg_left hz.2 hrho)

/-- A determinant-certified target-projection energy bound gives the literal
post-kick PL inequality on the full-entry lower-residual shell once the
absolute first-kick movement fits below the specified residual-floor budget. -/
theorem initializationFullEntryResidualL2LowerShellEvent_populationGradientStep_pl_of_targetProjectionResidual_det
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (eta : ℝ) (hn : n ≠ 0) (M : ℕ) {δ τ d : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho : ℝ)
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) -
          (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon -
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
  apply target.fullEntryEvent_populationGradientStep_pl_of_targetProjectionResidual_det
    B A W H hB hA hW z hz.1 eta hn M hδ hτ hd hdet epsilon hepsilon_nonneg hepsilon
    hcoefficient hresidual q rho hq hrho hmargin
  exact target.mem_initializationFullEntryResidualL2LowerShellEvent_relative_residual
    B A W H residualFloor rho eta hz hrho hfloor

/-- The full-entry lower-residual shell has the finite full-entry charge plus
the exact conditional finite-test small-ball charge.  This is a probability
ledger only: the good environment, joint test measurability, and fifth margin
remain analytic hypotheses. -/
theorem initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_on_of_orthonormal_finiteTests
    (target : RealTrigPolynomial) {m n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (htests : Orthonormal ℝ tests)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 tests ex.2))
    {sigma residualFloor : ℝ} (hn : n ≠ 0) (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let tail := (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ
  let charge : ℝ≥0∞ :=
    μ.map (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5
  have htail : μ tail ≤ charge := by
    simpa only [μ, tail, charge] using
      target.measure_compl_initializationResidualL2LowerShellEvent_le_of_on_of_orthonormal_finiteTests
        hn tests htests E hE htestMeasurable hsigma hsingular
  have hcharge : charge ≠ ∞ := by
    dsimp only [charge]
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact MeasureTheory.measure_ne_top _ _
    · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have htailReal : μ.real tail ≤ charge.toReal := by
    change (μ tail).toReal ≤ charge.toReal
    exact ENNReal.toReal_mono hcharge htail
  have hentry : 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) := by
    simpa only [μ] using
      initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH
  have hinter := measureReal_inter_compl_lower_of_measure_le μ
    (fullEntryEvent n r B A W H) tail hentry htailReal
  change 1 - (fullEntryGaussianFailureBudget n r B A W H + charge.toReal) ≤
    μ.real (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
  rw [show 1 - (fullEntryGaussianFailureBudget n r B A W H + charge.toReal) =
    (1 - fullEntryGaussianFailureBudget n r B A W H) - charge.toReal by ring]
  simpa only [initializationFullEntryResidualL2LowerShellEvent, tail, compl_compl] using hinter

end RealTrigPolynomial

end

end MMNNTrain
