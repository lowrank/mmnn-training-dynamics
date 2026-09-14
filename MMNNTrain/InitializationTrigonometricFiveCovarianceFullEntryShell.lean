import MMNNTrain.InitializationFirstKickLowerResidualPL
import MMNNTrain.InitializationTrigonometricFiveCovarianceConditional

/-!
The direct covariance determinant shell combined with the full-entry event.

This is the entry-side probability ledger for the covariance-eigenfamily
route.  It uses the literal initialized residual shell rather than recovering
a singular-value lower bound for the finite analysis map.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- A row-Gram determinant threshold on a measurable environment event gives
the full-entry/lower-residual probability ledger through direct covariance
small balls, with no singular-value comparison hypothesis. -/
theorem initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetLower
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {delta sigma residualFloor : ℝ} (hn : n ≠ 0) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (hdet : ∀ e ∈ E, delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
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
      target.measure_compl_initializationResidualL2LowerShellEvent_le_of_trigonometricFiveRowGramDetLower
        hn E hE
          (measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_trigonometricFiveTests target)
        hsigma hsigma_lower hdet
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

/-- The preceding full-entry ledger instantiated at the literal measurable
trigonometric row-Gram determinant event. -/
theorem initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetEvent
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {sigma residualFloor : ℝ} (hn : n ≠ 0) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ delta / 1875) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  apply target.initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetLower
    B A W H hB hA hW hH
    (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta)
    (measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent delta)
    hn hsigma hsigma_lower
  intro e he
  exact he

end RealTrigPolynomial

end

end MMNNTrain
