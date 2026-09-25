import MMNNTrain.InitializationPostKickFullActualLowFilterRunBridge
import MMNNTrain.ScheduledFixedFilterCaptureHorizon

/-!
# Fixed-filter paper-horizon capture for literal initialized runs

The strict-reference reconstruction budget supplies the only entry-filter
input of the scheduled capture theorem. All evolving stopped-ball, descent,
and scalar budgets remain visible below.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private abbrev postKickFixedFilterRun {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) :
    ScheduledMMNNRun n r :=
  initializedPopulationGradientRun target etaKick etaInfinity z

/-- The literal initialized trajectory captures by the paper horizon under
the reconstruction budget and explicit finite-prefix stopped-ball budgets.
No independent entry-filter premise is needed. -/
theorem InitializationPostFirstKickStrictReferenceCondition.initializedRun_captureBy_paperHorizon
    {n r M : ℕ} {target : RealTrigPolynomial} {etaKick etaInfinity tau mu : ℝ}
    {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target etaKick M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    {eps residualUpper reconstructionDelta : ℝ}
    (heps : 0 < eps) (hreconstructionDelta : 0 ≤ reconstructionDelta)
    (hparametrix : condition.HasRidgeReconstructionBudget z reconstructionDelta)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target etaKick z‖ ≤
      residualUpper)
    (hentryScalar : reconstructionDelta * residualUpper ≤ Real.sqrt eps / 32)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hrate : etaInfinity * ((n : ℝ) * mu) / 2 ≤ 1)
    (hstepNorm : ∀ m,
      learningRate etaKick etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator
          (postKickFixedFilterRun target etaKick etaInfinity z).fixed
          (postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory m‖ ≤ 2)
    (N : ℕ)
    (hN : N = paperHorizon
      ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryLossTrace 0)
      eps (etaInfinity * ((n : ℝ) * mu) / 2))
    (E radius acceptedRadius stepRadius centerOutputCap rowEnergy delta : ℝ)
    (hdelta : 0 ≤ delta) (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        centerOutputCap)
    (hrow : ∀ k,
      (∑ i, (postKickFixedFilterRun target etaKick etaInfinity z).fixed.outerWeight k i ^ 2) ≤
        rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < N,
      trainableEuclideanDistance
        ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory 0)
        ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory m) ≤
          acceptedRadius)
    (hcomplete : ∀ m < N,
      trainableEuclideanDistance
        ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory m)
        (simultaneousStep
          ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory m)
          (populationGradient
            (postKickFixedFilterRun target etaKick etaInfinity z).fixed
            ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory m)
            target.eval)
          (learningRate etaKick etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hmove : ∀ m ≤ N,
      ‖normalizedL2TangentOperator
          (postKickFixedFilterRun target etaKick etaInfinity z).fixed
          ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory m) -
        normalizedL2TangentOperator
          (postKickFixedFilterRun target etaKick etaInfinity z).fixed
          ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory 0)‖ ≤ delta)
    (hentry : (postKickFixedFilterRun target etaKick etaInfinity z).postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < N,
      (postKickFixedFilterRun target etaKick etaInfinity z).postEntryLossTrace (m + 1) ≤
        (postKickFixedFilterRun target etaKick etaInfinity z).postEntryLossTrace m -
          learningRate etaKick etaInfinity (m + 1) / 2 *
            trainableNormSq
              ((postKickFixedFilterRun target etaKick etaInfinity z).parameterGradient
                ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryTrajectory m)))
    (hdriftBudget :
      4 * ((n : ℝ) * delta) * (N : ℝ) * etaInfinity * Real.sqrt (2 * E) ≤
        Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
        etaInfinity * E ≤ Real.sqrt eps / 32)
    (hdeltaSmall : delta ≤ mu / 8) :
    HitsBy (postKickFixedFilterRun target etaKick etaInfinity z).postEntryLossTrace eps
      (paperHorizon
        ((postKickFixedFilterRun target etaKick etaInfinity z).postEntryLossTrace 0)
        eps (etaInfinity * ((n : ℝ) * mu) / 2)) := by
  let run := postKickFixedFilterRun target etaKick etaInfinity z
  have hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval := by
    intro parameters
    rfl
  have hentryFilter : ‖positiveRidgeLowFilter
      (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
      (populationL2TangentOperator_quadratic_nonneg run.fixed
        (run.postEntryTrajectory 0))
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
      (residualL2 run.fixed (run.postEntryTrajectory 0)
        run.target.continuous_eval)‖ ≤ Real.sqrt eps / 32 := by
    exact condition.run_entryFilter_le hn hz hsmall hreconstructionDelta
      hparametrix hresidualUpper hentryScalar
  exact run.postEntry_captureBy_paperHorizon_of_fixedFilterBudgets
    hn hgradient hmu heps hInfinity hKick hrate hstepNorm N hN E radius
    acceptedRadius stepRadius centerOutputCap rowEnergy delta hdelta hradius
    hcenterCap houtput hrow hstepRadius haccepted hcomplete hmargin hmove
    hentry hdescent hentryFilter hdriftBudget hTaylorBudget hdeltaSmall

#print axioms InitializationPostFirstKickStrictReferenceCondition.initializedRun_captureBy_paperHorizon

end

end MMNNTrain
