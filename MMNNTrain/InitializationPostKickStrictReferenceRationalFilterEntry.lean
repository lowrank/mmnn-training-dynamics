import MMNNTrain.InitializationPostKickStrictReferenceRationalFilter
import MMNNTrain.InitializedEntryTailMainTheorem

/-!
The entry-level parametrix interface for the literal rational ridge filter.

The deterministic finite-rank comparison already bounds the squared low-filter
norm from a frozen-reference reconstruction.  This file packages exactly the
scalar budget which turns that squared estimate into the relative low-filter
condition needed for first-step PL.  Thus the remaining analytic input is a
target reconstruction with a quantitative cost, rather than an ambient
high-shell norm bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal residual after the first population-gradient simultaneous
update.  Naming it avoids an ambiguous transition from the analytic
parametrix to the concrete initialized experiment. -/
noncomputable def initializationPostFirstKickOutputResidual
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  residualL2 (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      eta)
    target.continuous_eval

/-- The exact frozen-reference parametrix budget sufficient for the literal
post-kick rational-low-filter estimate.  Its two witnesses are a reference
coefficient and a residual remainder; the displayed scalar inequality is the
only analytic estimate still needed by the deterministic entry bridge. -/
def InitializationPostFirstKickStrictReferenceCondition.HasRidgeReconstructionBudget
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) (delta : ℝ) : Prop :=
  ∃ h remainder : Lp ℝ 2 normalizedIntervalMeasure,
    initializationPostFirstKickOutputResidual target eta z =
        initializationPostFirstKickStrictReferenceCovarianceAt condition z h + remainder ∧
      2 * mu * ‖h‖ *
          (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) +
        4 * ‖remainder‖ ^ 2 ≤
          delta ^ 2 * ‖initializationPostFirstKickOutputResidual target eta z‖ ^ 2

/-- Separate upper parametrix bounds and a lower residual floor imply the
single reconstruction-cost budget.  This is the scalar ledger expected from
the analytic tail: it avoids proving a composite norm inequality directly. -/
theorem InitializationPostFirstKickStrictReferenceCondition
    .hasRidgeReconstructionBudget_of_norm_bounds
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) (delta : ℝ)
    (h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : initializationPostFirstKickOutputResidual target eta z =
      initializationPostFirstKickStrictReferenceCovarianceAt condition z h + remainder)
    {coefficientBound remainderBound residualUpper residualFloor : ℝ}
    (hcoefficient : ‖h‖ ≤ coefficientBound)
    (hremainder : ‖remainder‖ ≤ remainderBound)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤ residualUpper)
    (hfloor_nonneg : 0 ≤ residualFloor)
    (hresidualFloor : residualFloor ≤ ‖initializationPostFirstKickOutputResidual target eta z‖)
    (hbudget : 2 * mu * coefficientBound * (residualUpper + remainderBound) +
        4 * remainderBound ^ 2 ≤ delta ^ 2 * residualFloor ^ 2) :
    condition.HasRidgeReconstructionBudget z delta := by
  refine ⟨h, remainder, hreconstruct, ?_⟩
  have hcoefficient_nonneg : 0 ≤ coefficientBound := (norm_nonneg _).trans hcoefficient
  have hremainder_nonneg : 0 ≤ remainderBound := (norm_nonneg _).trans hremainder
  have hsum : ‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖ ≤
      residualUpper + remainderBound :=
    add_le_add hresidualUpper hremainder
  have hproduct : ‖h‖ *
      (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) ≤
      coefficientBound * (residualUpper + remainderBound) := by
    calc
      ‖h‖ * (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) ≤
          coefficientBound *
            (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) :=
        mul_le_mul_of_nonneg_right hcoefficient (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ coefficientBound * (residualUpper + remainderBound) :=
        mul_le_mul_of_nonneg_left hsum hcoefficient_nonneg
  have hmain : 2 * mu * ‖h‖ *
      (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) ≤
      2 * mu * coefficientBound * (residualUpper + remainderBound) := by
    calc
      2 * mu * ‖h‖ *
          (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) =
          (2 * mu) * (‖h‖ *
            (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖)) := by ring
      _ ≤ (2 * mu) * (coefficientBound * (residualUpper + remainderBound)) :=
        mul_le_mul_of_nonneg_left hproduct (mul_nonneg (by norm_num) hmu.le)
      _ = 2 * mu * coefficientBound * (residualUpper + remainderBound) := by ring
  have hremainder_sq : ‖remainder‖ ^ 2 ≤ remainderBound ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hremainder_nonneg).mpr hremainder
  have htail : 4 * ‖remainder‖ ^ 2 ≤ 4 * remainderBound ^ 2 :=
    mul_le_mul_of_nonneg_left hremainder_sq (by norm_num)
  have hfloor_sq : residualFloor ^ 2 ≤
      ‖initializationPostFirstKickOutputResidual target eta z‖ ^ 2 :=
    (sq_le_sq₀ hfloor_nonneg (norm_nonneg _)).mpr hresidualFloor
  calc
    2 * mu * ‖h‖ *
        (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) +
        4 * ‖remainder‖ ^ 2 ≤
        2 * mu * coefficientBound * (residualUpper + remainderBound) +
          4 * remainderBound ^ 2 := add_le_add hmain htail
    _ ≤ delta ^ 2 * residualFloor ^ 2 := hbudget
    _ ≤ delta ^ 2 * ‖initializationPostFirstKickOutputResidual target eta z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hfloor_sq (sq_nonneg delta)

/-- A frozen-reference reconstruction whose displayed cost is at most a
`delta²` fraction of the literal residual energy supplies the first-kick PL
inequality.  This contains no probability argument and makes no assertion
that the reconstruction budget has yet been established. -/
theorem InitializationPostFirstKickStrictReferenceCondition
    .populationGradientStep_pl_of_ridgeReconstructionBudget
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) {delta : ℝ}
    (hdelta_nonneg : 0 ≤ delta) (hdelta : delta ≤ 1)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta) :
    (n : ℝ) * (2 * mu * (1 - delta) ^ 2) *
        populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) := by
  rcases hparametrix with ⟨h, remainder, hreconstruct, hbudget⟩
  have hfilter_sq := condition.sq_norm_outputRidgeLowFilter_le_of_reference_reconstruction
    hn hz hsmall (initializationPostFirstKickOutputResidual target eta z) h remainder hreconstruct
  have hfilter :
      ‖initializationPostFirstKickOutputRidgeLowFilter target eta z hmu
        (initializationPostFirstKickOutputResidual target eta z)‖ ≤
        delta * ‖initializationPostFirstKickOutputResidual target eta z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hdelta_nonneg (norm_nonneg _))).mp
    calc
      ‖initializationPostFirstKickOutputRidgeLowFilter target eta z hmu
          (initializationPostFirstKickOutputResidual target eta z)‖ ^ 2 ≤
          2 * mu * ‖h‖ *
              (‖initializationPostFirstKickOutputResidual target eta z‖ + ‖remainder‖) +
            4 * ‖remainder‖ ^ 2 := hfilter_sq
      _ ≤ delta ^ 2 * ‖initializationPostFirstKickOutputResidual target eta z‖ ^ 2 := hbudget
      _ = (delta * ‖initializationPostFirstKickOutputResidual target eta z‖) ^ 2 := by ring
  simpa only [initializationPostFirstKickOutputResidual] using
    initializationPostFirstKick_populationGradientStep_pl_of_ridgeLowFilter
      target hn eta z hmu hdelta_nonneg hdelta hfilter

/-- The reconstruction-budget route packages directly as the entry half of
the initialized first-hitting certificate.  The good event may be any shell
on which the strict-reference condition, its covariance comparison, and the
analytic reconstruction budget have all been established. -/
def initializedMMNNEntryTailCertificate_of_ridgeReconstructionBudget
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hsmall : covarianceError ≤ mu / 2)
    (etaInfinity hessianBound epsilon delta : ℝ)
    (hepsilon : 0 < epsilon) (hdelta_nonneg : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) shell)
    (hparametrix : ∀ z ∈ shell, condition.HasRidgeReconstructionBudget z delta)
    (htail : ∀ z ∈ shell,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss target eta etaInfinity z)
        (initializedMMNNPostEntryGradientSq target eta etaInfinity z)
        eta etaInfinity hessianBound ((n : ℝ) * (2 * mu * (1 - delta) ^ 2))) :
    InitializedMMNNEntryTailCertificate target eta etaInfinity hessianBound
      ((n : ℝ) * (2 * mu * (1 - delta) ^ 2)) epsilon where
  good := shell
  failure := failure
  good_probability := hgood
  epsilon_pos := hepsilon
  nmu_pos := by
    have hwidth : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcomplement : 0 < 1 - delta := sub_pos.mpr hdelta_lt_one
    have hcoefficient : 0 < 2 * mu * (1 - delta) ^ 2 := by
      exact mul_pos (mul_pos (by norm_num) hmu) (sq_pos_of_pos hcomplement)
    exact mul_pos hwidth hcoefficient
  entry := by
    intro z hz
    right
    exact condition.populationGradientStep_pl_of_ridgeReconstructionBudget
      hn hz hsmall hdelta_nonneg hdelta_lt_one.le (hparametrix z hz)
  tail := htail

/-- The reconstruction-budget entry route gives the exact paper-horizon
probability conclusion once its explicit event probability and later stopped
trajectory conditions have been proved. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_ridgeReconstructionBudget
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hsmall : covarianceError ≤ mu / 2)
    (etaInfinity hessianBound epsilon delta : ℝ)
    (hepsilon : 0 < epsilon) (hdelta_nonneg : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) shell)
    (hparametrix : ∀ z ∈ shell, condition.HasRidgeReconstructionBudget z delta)
    (htail : ∀ z ∈ shell,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss target eta etaInfinity z)
        (initializedMMNNPostEntryGradientSq target eta etaInfinity z)
        eta etaInfinity hessianBound ((n : ℝ) * (2 * mu * (1 - delta) ^ 2))) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNPaperFirstHittingEvent target eta etaInfinity
          ((n : ℝ) * (2 * mu * (1 - delta) ^ 2)) epsilon) :=
  highProbability_initializedMMNN_paperFirstHitting_of_entryTail target eta etaInfinity hessianBound
    ((n : ℝ) * (2 * mu * (1 - delta) ^ 2)) epsilon
    (initializedMMNNEntryTailCertificate_of_ridgeReconstructionBudget
      condition hn hsmall etaInfinity hessianBound epsilon delta
      hepsilon hdelta_nonneg hdelta_lt_one failure hgood hparametrix htail)

end

end MMNNTrain
