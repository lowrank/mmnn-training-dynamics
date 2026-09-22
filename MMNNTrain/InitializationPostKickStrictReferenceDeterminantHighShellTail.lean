import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellStoppedBallPL
import MMNNTrain.InitializationStoppedBallScheduledTail
import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellStepSelection
import MMNNTrain.CandidateRadiusBudget
import MMNNTrain.InitializationFullEntryGaussianBudgetCalibration

/-!
The strict-reference/direct-Taylor tail assembled on one declared candidate ball.

The remaining dynamic hypothesis is literal candidate-ball containment.  Both
the Taylor-descent and the positive-time PL fields are deterministic outputs.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The ballwise PL constant from the strict-reference determinant margin. -/
def initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W fullRadius complementRadius expansion d beta radius : ℝ) : ℝ :=
  (n : ℝ) *
    (2 * ((initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 -
      2 * beta) - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius)))

/-- The uniform quadratic curvature bound on the decoded-entry ball reached
by the first kick followed by a post-entry radius. -/
def initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
    (target : RealTrigPolynomial) (n r : ℕ) (B A W expansion radius : ℝ) : ℝ :=
  populationLossLineUniformCurvatureQuadraticConstant n
    (B + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      radius) + (n : ℝ) *
        (A + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
          radius)) + target.coefficientSum)
    (A + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      radius))
    ((r : ℝ) * W ^ 2)

/-- A scalar margin barrier discharges the nonnegativity hypothesis required by
the scheduled-tail adapter.  Keeping the barrier separate makes the
determinant calibration visible while avoiding a repeated unfolding of the
ballwise PL coefficient in later schedule lemmas. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant_nonneg_of_margin_barrier
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W fullRadius complementRadius expansion d beta radius : ℝ)
    (hbarrier : 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius) ≤
      initializationPostKickReferenceDeterminantMargin
          target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 -
        2 * beta) :
    0 ≤ initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta radius := by
  unfold initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- The ballwise PL coefficient is bounded by the entry coefficient used by
the first-kick certificate.  The only loss is the nonnegative candidate-ball
transport penalty. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant_le_entryCoefficient
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W fullRadius complementRadius expansion d beta radius : ℝ)
    (hW : 0 ≤ W) (hradius : 0 ≤ radius) :
    initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta radius ≤
      (n : ℝ) * (2 * (initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 - 2 * beta)) := by
  unfold initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpenalty : 0 ≤ 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius) := by
    positivity
  nlinarith

/-- Reuse the generic positive-step selector for the strict-reference ball.
The determinant margin and PL scale are intentionally not hidden here; this
lemma discharges only the controls that are monotone in the post-entry step. -/
theorem exists_etaInfinity_initializationPostKickStrictReferenceHighShell_stepControls
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W expansion E radius nmu : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hkick : 0 < etaKick n r expansion) (hnmu : 0 < nmu)
    (henergy : 0 ≤ E) (hradius : 0 < radius) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧ etaInfinity < etaKick n r expansion ∧
      etaInfinity * nmu / 2 ≤ 1 ∧ etaInfinity * nmu ≤ 1 / 4 ∧
      4 * etaInfinity ^ 2 *
          (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W
            (etaKick n r expansion) radius * E) ≤
        (radius / 10) ^ 2 ∧
      2 * etaInfinity *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius) +
              (n : ℝ) * (A +
                (etaKick n r expansion *
                  Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)) +
              target.coefficientSum)
            (A + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius))
            ((r : ℝ) * W ^ 2) ≤ 1 := by
  exact exists_etaInfinity_directTaylorH10ActualCovarianceHighShell_stepControls
    target B A W expansion E radius nmu hB hA hkick hnmu henergy hradius

/-- The generic positive-step selector with the manuscript's first-kick
positivity discharged from positive width, rank, and expansion.  This keeps
the rate sign as a concrete parameter fact for callers that work directly
with natural dimensions. -/
theorem exists_etaInfinity_initializationPostKickStrictReferenceHighShell_stepControls_of_positiveParameters
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W expansion E radius nmu : ℝ)
    (hn : 0 < n) (hr : 0 < r) (hexpansion : 0 < expansion)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hnmu : 0 < nmu)
    (henergy : 0 ≤ E) (hradius : 0 < radius) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧ etaInfinity < etaKick n r expansion ∧
      etaInfinity * nmu / 2 ≤ 1 ∧ etaInfinity * nmu ≤ 1 / 4 ∧
      4 * etaInfinity ^ 2 *
          (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W
            (etaKick n r expansion) radius * E) ≤
        (radius / 10) ^ 2 ∧
      2 * etaInfinity *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius) +
              (n : ℝ) * (A +
                (etaKick n r expansion *
                  Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)) +
              target.coefficientSum)
            (A + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius))
            ((r : ℝ) * W ^ 2) ≤ 1 := by
  exact exists_etaInfinity_initializationPostKickStrictReferenceHighShell_stepControls
    target B A W expansion E radius nmu hB hA
      (etaKick_pos hn hr hexpansion) hnmu henergy hradius

/-- The generic positive-step selector specializes to the manuscript's
stopped radius.  This discharges the step, rate, and curvature inequalities
used by the canonical hitting bridge; the first-kick, margin, and transport
conditions remain separate scalar inputs. -/
theorem exists_etaInfinity_initializationPostKickStrictReferenceHighShell_canonicalStepControls
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W expansion E nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hkick : 0 < etaKick n r expansion) (hnmu : 0 < nmu)
    (hE : 0 < E) (hepsilon : 0 < epsilon)
    (hbudget_log : 1 / 2 ≤ Real.log (2 * E / epsilon)) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧
      etaInfinity < etaKick n r expansion ∧
      etaInfinity * nmu / 2 ≤ 1 ∧
      etaInfinity * nmu ≤ 1 / 4 ∧
      4 * etaInfinity ^ 2 *
          (2 * fullEntryPostEntryTangentDiagonalCap target n r B A
            W
            (etaKick n r expansion) (paperStoppedRadius E epsilon nmu) * E) ≤
        (paperStoppedRadius E epsilon nmu / 10) ^ 2 ∧
      2 * etaInfinity *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A
                W) +
              paperStoppedRadius E epsilon nmu) +
              (n : ℝ) * (A + (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A
                  W) +
                paperStoppedRadius E epsilon nmu)) + target.coefficientSum)
            (A + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A
                W) +
              paperStoppedRadius E epsilon nmu))
            ((r : ℝ) * W ^ 2) ≤ 1 ∧
      0 < paperStoppedRadius E epsilon nmu := by
  have hlog : 0 < Real.log (2 * E / epsilon) :=
    lt_of_lt_of_le (by norm_num) hbudget_log
  have hinside : 0 < 2 * E / nmu * Real.log (2 * E / epsilon) := by
    positivity
  have hRpos : 0 < paperStoppedRadius E epsilon nmu := by
    unfold paperStoppedRadius
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 hinside)
  obtain ⟨etaInfinity, heta, hlt, hrate, hstep, hstable⟩ :=
    exists_etaInfinity_initializationPostKickStrictReferenceHighShell_stepControls
      target B A W expansion E (paperStoppedRadius E epsilon nmu) nmu
      hB hA hkick hnmu hE.le hRpos
  obtain ⟨hstep_radius, hcurvature⟩ := hstable
  refine ⟨etaInfinity, heta, hlt, hrate, hstep, hstep_radius, ?_⟩
  exact ⟨hcurvature, hRpos⟩

/-- The canonical stopped-radius selector with the logarithmic budget
discharged from an explicit threshold comparison. -/
theorem exists_etaInfinity_initializationPostKickStrictReferenceHighShell_canonicalStepControls_of_explicitThreshold
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W expansion E nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hkick : 0 < etaKick n r expansion) (hnmu : 0 < nmu)
    (hE : 0 < E) (hepsilon : 0 < epsilon)
    (hthreshold : Real.exp (1 / 2 : ℝ) * epsilon ≤ 2 * E) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧
      etaInfinity < etaKick n r expansion ∧
      etaInfinity * nmu / 2 ≤ 1 ∧
      etaInfinity * nmu ≤ 1 / 4 ∧
      4 * etaInfinity ^ 2 *
          (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W
            (etaKick n r expansion) (paperStoppedRadius E epsilon nmu) * E) ≤
        (paperStoppedRadius E epsilon nmu / 10) ^ 2 ∧
      2 * etaInfinity *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius E epsilon nmu) +
              (n : ℝ) * (A + (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
                paperStoppedRadius E epsilon nmu)) + target.coefficientSum)
            (A + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius E epsilon nmu))
            ((r : ℝ) * W ^ 2) ≤ 1 ∧
      0 < paperStoppedRadius E epsilon nmu := by
  exact exists_etaInfinity_initializationPostKickStrictReferenceHighShell_canonicalStepControls
    target B A W expansion E nmu epsilon hB hA hkick hnmu hE hepsilon
    (logarithmic_budget_of_exp_half_mul_epsilon_le hE hepsilon hthreshold)

/-- The four-charge high-shell event supplies the entire scheduled trajectory
tail once every actual post-entry candidate segment lies in the declared
ball.  Its descent and positive-time PL fields are derived, not assumed. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_scheduledTail
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hradius : 0 ≤ radius)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius)))
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hcurvature : 0 ≤ initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
      target n r B A W expansion radius)
    (hstability : 2 * etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius ≤ 1)
    (hrate : etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius / 2 ≤ 1)
    (hconstant : 0 ≤
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius)
    (hcandidate : ∀ t : ℕ, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryCandidateSegment t s) ≤ radius) :
    ScheduledTrajectoryTailConditions
      (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
      (initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z)
      (etaKick n r expansion) etaInfinity
      (initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius)
      (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius) := by
  have hpl : ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
      ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
      target.eval radius
      (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius) := by
    intro parameters hball
    rw [← trainableNormSq_populationGradient_eq_product_tangentKernel_energy
      (decodeInitialization z).1 parameters target.continuous_eval]
    exact initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion fullRadius complementRadius hd
      delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity
      hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) hradius hinitial_budget htransport hmargin
      hz hhighFull parameters hball
  have htail :=
    fullEntryEvent_scheduledTrajectoryTailConditions_of_candidateBall_productTangent
      target B A W H (etaKick n r expansion) etaInfinity radius
      (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius)
      hB hA hW hetaInfinity hetaInfinity_lt_kick hconstant
      (by
        simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallCurvature,
          fullEntryPostEntryStoppedBallCurvature] using hcurvature)
      (by
        simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallCurvature,
          fullEntryPostEntryStoppedBallCurvature] using hstability)
      hrate hz.1.1.1.1 hcandidate hpl
  simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallCurvature,
    fullEntryPostEntryStoppedBallCurvature] using htail

end RealTrigPolynomial

end

end MMNNTrain
