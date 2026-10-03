import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceRationalFilterEntry
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickStrictReferenceRidgeTransfer
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteTargetParametrixCalibration
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2AmplitudeEnergyCeiling

/-!
The canonical strict-reference ridge parametrix.

The rational-filter entry theorem accepts an existential reconstruction of the
literal post-kick residual.  For a probability argument, that existential
form is inconvenient: a measurable tail must refer to a fixed coefficient and
remainder.  This file chooses the half-ridge resolvent coefficient of the
literal residual and exposes the resulting scalar budget event.  It makes no
claim that this event has large probability.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Scalar upper bound for the target term in the canonical half-ridge
ledger, obtained from the concrete hard-cutoff parametrix.  `B` is the
parametrix norm and `E` its reconstruction defect after population and
strict-reference covariance errors are included. -/
def initializationPostFirstKickStrictReferenceTargetParametrixRidgeEnergyBound
    (target : RealTrigPolynomial) (mu B E : ℝ) : ℝ :=
  2 * mu * (B * target.coefficientSum) * ((1 + E) * target.coefficientSum) +
    4 * (E * target.coefficientSum) ^ 2

/-- The target component of the literal canonical ledger is controlled by
the concrete population hard-cutoff parametrix.  The analytic covariance
comparison, chord lower/upper events, and condition shell are all explicit;
this estimate does not silently assume a ridge reconstruction budget. -/
theorem initializationPostFirstKickStrictReference_targetRidgeEnergy_le_targetParametrix
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hr : r ≠ 0) (expansion : ℝ)
    {lower upper scale cutoff : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (populationError : ℝ)
    (hpopulationError : ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
          populationError) :
    mu * inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith) target.evalL2) target.evalL2 ≤
      initializationPostFirstKickStrictReferenceTargetParametrixRidgeEnergyBound
        target mu
        (target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
          hr expansion hlower hupper hscale hcutoff hzLower hzUpper)
        (target.initializationPostFirstKickTargetHardCutoffDefectConstant
            hr expansion hlower hupper hscale hcutoff hzLower hzUpper +
          (populationError + covarianceError) *
            target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
              hr expansion hlower hupper hscale hcutoff hzLower hzUpper) := by
  let B := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
    hr expansion hlower hupper hscale hcutoff hzLower hzUpper
  let E := target.initializationPostFirstKickTargetHardCutoffDefectConstant
      hr expansion hlower hupper hscale hcutoff hzLower hzUpper +
    (populationError + covarianceError) * B
  let T := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  have hpopErr : 0 ≤ populationError := (norm_nonneg _).trans hpopulationError
  have hcovErr : 0 ≤ covarianceError := by
    have h := condition.covarianceApproximation_featureMapAt hn hz
    exact (norm_nonneg _).trans h
  have hB : 0 ≤ B := by
    dsimp only [B,
      RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffParametrixNormConstant]
    positivity
  have hE : 0 ≤ E := by
    dsimp only [E, B,
      RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant,
      RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffParametrixNormConstant]
    positivity
  have hcoeff : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  have htargetNorm : ‖target.evalL2‖ ≤ target.coefficientSum :=
    target.norm_evalL2_le_coefficientSum
  obtain ⟨h, remainder, hreconstruct, hnorm, hrem⟩ :=
    condition.targetParametrix_reconstruction hn hr expansion hlower hupper hscale hcutoff
      hz hzLower hzUpper hcenteredEnergy populationError hpopulationError
      target.evalL2 target.evalL2_mem_targetL2Subspace
  have hreconstruct' : target.evalL2 = T (ContinuousLinearMap.adjoint T h) + remainder := by
    simpa only [T, initializationPostFirstKickStrictReferenceFeatureMapAt,
      initializationPostFirstKickStrictReferenceCovarianceAt,
      finiteSourceFeatureCovariance, ContinuousLinearMap.comp_apply] using hreconstruct
  have hquad := finiteRankCovarianceHalfRidgeResolvent_quadratic_le_of_reconstruction
    T hmu target.evalL2 h remainder hreconstruct'
  have hnorm' : ‖h‖ ≤ B * ‖target.evalL2‖ := by
    simpa only [B] using hnorm
  have hrem' : ‖remainder‖ ≤ E * ‖target.evalL2‖ := by
    simpa only [E, B] using hrem
  have hsum : ‖target.evalL2‖ + ‖remainder‖ ≤
      (1 + E) * ‖target.evalL2‖ := by
    calc
      ‖target.evalL2‖ + ‖remainder‖ ≤
          ‖target.evalL2‖ + E * ‖target.evalL2‖ :=
        add_le_add (le_rfl) hrem'
      _ = (1 + E) * ‖target.evalL2‖ := by ring
  have hprod : ‖h‖ * (‖target.evalL2‖ + ‖remainder‖) ≤
      (B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖) := by
    calc
      ‖h‖ * (‖target.evalL2‖ + ‖remainder‖) ≤
          (B * ‖target.evalL2‖) * (‖target.evalL2‖ + ‖remainder‖) :=
        mul_le_mul_of_nonneg_right hnorm' (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hB (norm_nonneg _))
  have hremSq : ‖remainder‖ ^ 2 ≤ (E * ‖target.evalL2‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE (norm_nonneg _))).mpr hrem'
  have hprodCoeff : (B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖) ≤
      (B * target.coefficientSum) * ((1 + E) * target.coefficientSum) := by
    have hBnorm : B * ‖target.evalL2‖ ≤ B * target.coefficientSum :=
      mul_le_mul_of_nonneg_left htargetNorm hB
    have hEnorm : (1 + E) * ‖target.evalL2‖ ≤
        (1 + E) * target.coefficientSum :=
      mul_le_mul_of_nonneg_left htargetNorm (by linarith)
    calc
      (B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖) ≤
          (B * target.coefficientSum) * ((1 + E) * ‖target.evalL2‖) :=
        mul_le_mul_of_nonneg_right hBnorm (mul_nonneg (by linarith) (norm_nonneg _))
      _ ≤ (B * target.coefficientSum) * ((1 + E) * target.coefficientSum) :=
        mul_le_mul_of_nonneg_left hEnorm (mul_nonneg hB hcoeff)
  have hEcoeff : E * ‖target.evalL2‖ ≤ E * target.coefficientSum :=
    mul_le_mul_of_nonneg_left htargetNorm hE
  have hEcoeffSq : (E * ‖target.evalL2‖) ^ 2 ≤
      (E * target.coefficientSum) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hE (norm_nonneg _)) (mul_nonneg hE hcoeff)).mpr hEcoeff
  have hprodCoeffScaled :
      2 * mu * (B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖) ≤
        2 * mu * (B * target.coefficientSum) * ((1 + E) * target.coefficientSum) := by
    calc
      2 * mu * (B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖) =
          (2 * mu) * ((B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖)) := by ring
      _ ≤ (2 * mu) * ((B * target.coefficientSum) *
          ((1 + E) * target.coefficientSum)) :=
        mul_le_mul_of_nonneg_left hprodCoeff (by positivity)
      _ = 2 * mu * (B * target.coefficientSum) *
          ((1 + E) * target.coefficientSum) := by ring
  calc
    mu * inner ℝ (finiteRankCovarianceResolvent T (mu / 2) (by linarith) target.evalL2)
        target.evalL2 ≤
      2 * mu * ‖h‖ * (‖target.evalL2‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := hquad
    _ ≤ 2 * mu * (B * ‖target.evalL2‖) * ((1 + E) * ‖target.evalL2‖) +
        4 * (E * ‖target.evalL2‖) ^ 2 := by
      apply add_le_add
      · calc
          2 * mu * ‖h‖ * (‖target.evalL2‖ + ‖remainder‖) =
              (2 * mu) * (‖h‖ * (‖target.evalL2‖ + ‖remainder‖)) := by ring
          _ ≤ (2 * mu) * ((B * ‖target.evalL2‖) *
              ((1 + E) * ‖target.evalL2‖)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 2 * mu * (B * ‖target.evalL2‖) *
              ((1 + E) * ‖target.evalL2‖) := by ring
      · exact mul_le_mul_of_nonneg_left hremSq (by norm_num)
    _ ≤ initializationPostFirstKickStrictReferenceTargetParametrixRidgeEnergyBound
        target mu B E := by
      unfold initializationPostFirstKickStrictReferenceTargetParametrixRidgeEnergyBound
      exact add_le_add
        hprodCoeffScaled
        (mul_le_mul_of_nonneg_left hEcoeffSq (by norm_num))

/-- The canonical strict-reference parametrix coefficient is the half-ridge
resolvent of the literal post-kick residual. -/
noncomputable def initializationPostFirstKickStrictReferenceRidgeCoefficient
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  finiteRankCovarianceResolvent
    (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
    (mu / 2) (by linarith)
    (initializationPostFirstKickOutputResidual target eta z)

/-- The canonical residual remainder after applying the strict-reference
covariance to its half-ridge coefficient. -/
noncomputable def initializationPostFirstKickStrictReferenceRidgeRemainder
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initializationPostFirstKickOutputResidual target eta z -
    initializationPostFirstKickStrictReferenceCovarianceAt condition z
      (initializationPostFirstKickStrictReferenceRidgeCoefficient condition z)

/-- The target component of the canonical half-ridge ledger has a uniform
coefficient-sum ceiling.  This is the finite target-space ridge input: the
resolvent quadratic is bounded by the target `L²` norm, and the latter by its
existing trigonometric coefficient envelope. -/
theorem initializationPostFirstKickStrictReference_targetRidgeEnergy_le_two_coefficientSum_sq
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    mu * inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith) target.evalL2) target.evalL2 ≤
      2 * target.coefficientSum ^ 2 := by
  have hhalf : 0 < mu / 2 := by linarith
  have hnorm : ‖target.evalL2‖ ^ 2 ≤ target.coefficientSum ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) target.coefficientSum_nonneg).mpr
      target.norm_evalL2_le_coefficientSum
  have hquad := finiteRankCovarianceResolvent_quadratic_le_norm_sq
    (initializationPostFirstKickStrictReferenceFeatureMapAt condition z) hhalf target.evalL2
  calc
    mu * inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) hhalf target.evalL2) target.evalL2 =
        2 * ((mu / 2) * inner ℝ
          (finiteRankCovarianceResolvent
            (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
            (mu / 2) hhalf target.evalL2) target.evalL2) := by ring
    _ ≤ 2 * ‖target.evalL2‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ ≤ 2 * target.coefficientSum ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)

/-- The coefficient-sum target bound holds at every initialization point, so
the target component of the canonical ledger needs no probability charge. -/
theorem initializationPostFirstKickStrictReferenceTargetEnergyEvent_eq_univ
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError) :
    {z | mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith) target.evalL2) target.evalL2 ≤
        2 * target.coefficientSum ^ 2} = Set.univ := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact initializationPostFirstKickStrictReference_targetRidgeEnergy_le_two_coefficientSum_sq
    condition z

/-- The exact canonical reconstruction identity. -/
theorem initializationPostFirstKickOutputResidual_eq_strictReferenceRidgeCoefficient_add_remainder
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickOutputResidual target eta z =
      initializationPostFirstKickStrictReferenceCovarianceAt condition z
        (initializationPostFirstKickStrictReferenceRidgeCoefficient condition z) +
        initializationPostFirstKickStrictReferenceRidgeRemainder condition z := by
  unfold initializationPostFirstKickStrictReferenceRidgeRemainder
  abel

/-- The canonical remainder is exactly the rational low-filter of the literal
residual at the half ridge.  Thus its tail can be estimated through the
standard finite-rank ridge filter, without choosing an auxiliary remainder. -/
theorem initializationPostFirstKickStrictReferenceRidgeRemainder_eq_halfRidgeLowFilter
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickStrictReferenceRidgeRemainder condition z =
      finiteRankCovarianceRidgeLowFilter
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu := mu / 2) (by linarith)
        (initializationPostFirstKickOutputResidual target eta z) := by
  let T := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  let v := initializationPostFirstKickOutputResidual target eta z
  have hhalf : 0 < mu / 2 := by linarith
  have hresolve : finiteRankCovarianceShift T (mu / 2)
      (finiteRankCovarianceResolvent T (mu / 2) hhalf v) = v := by
    have h := congrArg (fun S : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure ↦ S v)
      (finiteRankCovarianceShift_mul_resolvent T hhalf)
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  have hdecompose : v = finiteSourceFeatureCovariance T
      (finiteRankCovarianceResolvent T (mu / 2) hhalf v) +
        (mu / 2) • finiteRankCovarianceResolvent T (mu / 2) hhalf v := by
    simpa only [finiteRankCovarianceShift, finiteSourceFeatureCovariance,
      ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply]
      using hresolve.symm
  unfold initializationPostFirstKickStrictReferenceRidgeRemainder
  change v - finiteSourceFeatureCovariance T
      (finiteRankCovarianceResolvent T (mu / 2) hhalf v) =
    (mu / 2) • finiteRankCovarianceResolvent T (mu / 2) hhalf v
  apply (sub_eq_iff_eq_add).2
  simpa [add_comm] using hdecompose

/-- A half-ridge resolvent quadratic bound gives the scaled norm bound needed
by the canonical reconstruction budget.  This is the direct bridge from the
manuscript's target-ridge quantity to the coefficient scale. -/
theorem mu_mul_norm_initializationPostFirstKickStrictReferenceRidgeCoefficient_le_of_quadratic
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu zeta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) (hzeta : 0 ≤ zeta)
    (hquadratic : mu * inner ℝ
      (initializationPostFirstKickStrictReferenceRidgeCoefficient condition z)
      (initializationPostFirstKickOutputResidual target eta z) ≤ zeta ^ 2 / 2) :
    mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ ≤ zeta := by
  let T := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  let v := initializationPostFirstKickOutputResidual target eta z
  have hhalf : 0 < mu / 2 := by linarith
  change mu * inner ℝ (finiteRankCovarianceResolvent T (mu / 2) hhalf v) v ≤ zeta ^ 2 / 2
    at hquadratic
  change mu * ‖finiteRankCovarianceResolvent T (mu / 2) hhalf v‖ ≤ zeta
  have hfilter := sq_norm_finiteRankCovarianceRidgeLowFilter_le_resolvent_quadratic
    T hhalf v
  apply (sq_le_sq₀ (mul_nonneg hmu.le (norm_nonneg _)) hzeta).mp
  calc
    (mu * ‖finiteRankCovarianceResolvent T (mu / 2) hhalf v‖) ^ 2 =
        4 * ‖finiteRankCovarianceRidgeLowFilter T hhalf v‖ ^ 2 := by
      simp only [finiteRankCovarianceRidgeLowFilter, smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hhalf.le]
      ring
    _ ≤ 4 * ((mu / 2) *
        inner ℝ (finiteRankCovarianceResolvent T (mu / 2) hhalf v) v) :=
      mul_le_mul_of_nonneg_left hfilter (by norm_num)
    _ = 2 * (mu * inner ℝ (finiteRankCovarianceResolvent T (mu / 2) hhalf v) v) := by
      ring
    _ ≤ 2 * (zeta ^ 2 / 2) := mul_le_mul_of_nonneg_left hquadratic (by norm_num)
    _ = zeta ^ 2 := by ring

/-- A coefficient bound for the canonical half-ridge resolvent automatically
bounds its remainder.  This leaves the analytic tail with one resolvent norm,
an upper residual bound, and a residual floor. -/
theorem InitializationPostFirstKickStrictReferenceCondition.hasRidgeReconstructionBudget_of_canonicalCoefficientBounds
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) (delta : ℝ)
    {coefficientBound residualUpper residualFloor : ℝ}
    (hcoefficient :
      ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ ≤ coefficientBound)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤ residualUpper)
    (hfloor_nonneg : 0 ≤ residualFloor)
    (hresidualFloor : residualFloor ≤ ‖initializationPostFirstKickOutputResidual target eta z‖)
    (hbudget : 2 * mu * coefficientBound *
        (residualUpper + (mu / 2) * coefficientBound) +
        4 * ((mu / 2) * coefficientBound) ^ 2 ≤ delta ^ 2 * residualFloor ^ 2) :
    condition.HasRidgeReconstructionBudget z delta := by
  have hhalf : 0 < mu / 2 := by linarith
  apply condition.hasRidgeReconstructionBudget_of_norm_bounds z delta
    (coefficientBound := coefficientBound)
    (remainderBound := (mu / 2) * coefficientBound)
    (residualUpper := residualUpper)
    (residualFloor := residualFloor)
    (initializationPostFirstKickStrictReferenceRidgeCoefficient condition z)
    (initializationPostFirstKickStrictReferenceRidgeRemainder condition z)
    (initializationPostFirstKickOutputResidual_eq_strictReferenceRidgeCoefficient_add_remainder
      condition z)
    hcoefficient
  · simpa only [initializationPostFirstKickStrictReferenceRidgeRemainder_eq_halfRidgeLowFilter,
      initializationPostFirstKickStrictReferenceRidgeCoefficient,
      finiteRankCovarianceRidgeLowFilter, smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hhalf.le] using
      mul_le_mul_of_nonneg_left hcoefficient hhalf.le
  · exact hresidualUpper
  · exact hfloor_nonneg
  · exact hresidualFloor
  · exact hbudget

/-- The manuscript-style half-ridge quadratic estimate, together with upper
and lower residual bounds, directly proves the canonical reconstruction
budget.  No separate coefficient or remainder tail is required. -/
theorem InitializationPostFirstKickStrictReferenceCondition.hasRidgeReconstructionBudget_of_canonicalQuadraticBounds
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu zeta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) (delta : ℝ) (hzeta : 0 ≤ zeta)
    (hquadratic : mu * inner ℝ
      (initializationPostFirstKickStrictReferenceRidgeCoefficient condition z)
      (initializationPostFirstKickOutputResidual target eta z) ≤ zeta ^ 2 / 2)
    {residualUpper residualFloor : ℝ}
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤ residualUpper)
    (hfloor_nonneg : 0 ≤ residualFloor)
    (hresidualFloor : residualFloor ≤ ‖initializationPostFirstKickOutputResidual target eta z‖)
    (hbudget : 2 * zeta * residualUpper + 2 * zeta ^ 2 ≤ delta ^ 2 * residualFloor ^ 2) :
    condition.HasRidgeReconstructionBudget z delta := by
  refine ⟨initializationPostFirstKickStrictReferenceRidgeCoefficient condition z,
    initializationPostFirstKickStrictReferenceRidgeRemainder condition z,
    initializationPostFirstKickOutputResidual_eq_strictReferenceRidgeCoefficient_add_remainder
      condition z, ?_⟩
  have hhalf : 0 < mu / 2 := by linarith
  have hcoefficient :
      mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ ≤ zeta :=
    mu_mul_norm_initializationPostFirstKickStrictReferenceRidgeCoefficient_le_of_quadratic
      condition z hzeta hquadratic
  have hremainder :
      ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖ ≤ zeta / 2 := by
    rw [initializationPostFirstKickStrictReferenceRidgeRemainder_eq_halfRidgeLowFilter]
    simp only [finiteRankCovarianceRidgeLowFilter, smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hhalf.le]
    change (mu / 2) *
      ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ ≤ zeta / 2
    calc
      (mu / 2) * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ =
          (mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖) / 2 := by
            ring
      _ ≤ zeta / 2 := (div_le_div_iff_of_pos_right (by norm_num)).mpr hcoefficient
  have hremainderBound_nonneg : 0 ≤ zeta / 2 := div_nonneg hzeta (by norm_num)
  have hsum : ‖initializationPostFirstKickOutputResidual target eta z‖ +
      ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖ ≤
        residualUpper + zeta / 2 :=
    add_le_add hresidualUpper hremainder
  have hproduct : mu *
      ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ *
        (‖initializationPostFirstKickOutputResidual target eta z‖ +
          ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) ≤
        zeta * (residualUpper + zeta / 2) := by
    calc
      mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ *
          (‖initializationPostFirstKickOutputResidual target eta z‖ +
            ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) =
          (mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖) *
            (‖initializationPostFirstKickOutputResidual target eta z‖ +
              ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) := by
            ring
      _ ≤ zeta * (‖initializationPostFirstKickOutputResidual target eta z‖ +
          ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) :=
        mul_le_mul_of_nonneg_right hcoefficient (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ zeta * (residualUpper + zeta / 2) :=
        mul_le_mul_of_nonneg_left hsum hzeta
  have hmain : 2 * mu *
      ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ *
        (‖initializationPostFirstKickOutputResidual target eta z‖ +
          ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) ≤
        2 * zeta * (residualUpper + zeta / 2) := by
    calc
      2 * mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ *
          (‖initializationPostFirstKickOutputResidual target eta z‖ +
            ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) =
          2 * (mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ *
            (‖initializationPostFirstKickOutputResidual target eta z‖ +
              ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖)) := by
            ring
      _ ≤ 2 * (zeta * (residualUpper + zeta / 2)) :=
        mul_le_mul_of_nonneg_left hproduct (by norm_num)
      _ = 2 * zeta * (residualUpper + zeta / 2) := by ring
  have hremainder_sq : ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖ ^ 2 ≤
      (zeta / 2) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hremainderBound_nonneg).mpr hremainder
  have htail : 4 * ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖ ^ 2 ≤
      4 * (zeta / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hremainder_sq (by norm_num)
  have hfloor_sq : residualFloor ^ 2 ≤
      ‖initializationPostFirstKickOutputResidual target eta z‖ ^ 2 :=
    (sq_le_sq₀ hfloor_nonneg (norm_nonneg _)).mpr hresidualFloor
  calc
    2 * mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ *
        (‖initializationPostFirstKickOutputResidual target eta z‖ +
          ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) +
        4 * ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖ ^ 2 ≤
        2 * zeta * (residualUpper + zeta / 2) + 4 * (zeta / 2) ^ 2 :=
      add_le_add hmain htail
    _ = 2 * zeta * residualUpper + 2 * zeta ^ 2 := by ring
    _ ≤ delta ^ 2 * residualFloor ^ 2 := hbudget
    _ ≤ delta ^ 2 * ‖initializationPostFirstKickOutputResidual target eta z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hfloor_sq (sq_nonneg delta)

/-- The scalar canonical budget event for the strict-reference ridge route.
Unlike `HasRidgeReconstructionBudget`, its two witnesses are fixed, so a later
tail theorem need not select witnesses from an existential proposition. -/
def initializationPostFirstKickStrictReferenceRidgeBudgetEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (delta : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | 2 * mu * ‖initializationPostFirstKickStrictReferenceRidgeCoefficient condition z‖ *
      (‖initializationPostFirstKickOutputResidual target eta z‖ +
        ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖) +
        4 * ‖initializationPostFirstKickStrictReferenceRidgeRemainder condition z‖ ^ 2 ≤
      delta ^ 2 * ‖initializationPostFirstKickOutputResidual target eta z‖ ^ 2}

/-- Membership in the canonical budget event supplies the existential
reconstruction budget consumed by the rational-filter entry theorem. -/
theorem InitializationPostFirstKickStrictReferenceCondition.hasRidgeReconstructionBudget_of_mem
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    {z : InitializationCoordinate n r → ℝ} {delta : ℝ}
    (hz : z ∈ initializationPostFirstKickStrictReferenceRidgeBudgetEvent condition delta) :
    condition.HasRidgeReconstructionBudget z delta := by
  refine ⟨initializationPostFirstKickStrictReferenceRidgeCoefficient condition z,
    initializationPostFirstKickStrictReferenceRidgeRemainder condition z, ?_, hz⟩
  exact initializationPostFirstKickOutputResidual_eq_strictReferenceRidgeCoefficient_add_remainder
    condition z

/-- The canonical budget need only hold on a high-probability refinement of
the strict-reference shell.  On that refinement it supplies the entry half of
the initialized first-hitting certificate directly. -/
def initializedMMNNEntryTailCertificate_of_canonicalRidgeBudget
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hsmall : covarianceError ≤ mu / 2)
    (etaInfinity hessianBound epsilon delta : ℝ)
    (hepsilon : 0 < epsilon) (hdelta_nonneg : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (shell ∩ initializationPostFirstKickStrictReferenceRidgeBudgetEvent condition delta))
    (htail : ∀ z ∈ shell ∩
      initializationPostFirstKickStrictReferenceRidgeBudgetEvent condition delta,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss target eta etaInfinity z)
        (initializedMMNNPostEntryGradientSq target eta etaInfinity z)
        eta etaInfinity hessianBound ((n : ℝ) * (2 * mu * (1 - delta) ^ 2))) :
    InitializedMMNNEntryTailCertificate (n := n) (r := r) target eta etaInfinity hessianBound
      ((n : ℝ) * (2 * mu * (1 - delta) ^ 2)) epsilon where
  good := shell ∩ initializationPostFirstKickStrictReferenceRidgeBudgetEvent condition delta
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
    simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
      ScheduledMMNNRun.postEntryLossTrace, ScheduledMMNNRun.lossTrace, populationLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, initializedPopulationGradientRun,
      exactPopulationGradientRun, concreteScheduledMMNNRun, populationGradientTrajectory,
      learningRate_zero, zero_add] using
      condition.populationGradientStep_pl_of_ridgeReconstructionBudget
        hn hz.1 hsmall hdelta_nonneg hdelta_lt_one.le
          (condition.hasRidgeReconstructionBudget_of_mem hz.2)
  tail := htail

end

end MMNNTrain
