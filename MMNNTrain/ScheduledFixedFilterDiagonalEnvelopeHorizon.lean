import MMNNTrain.ScheduledFixedFilterSpatialLocalHorizon
import MMNNTrain.ActualTangentOperatorStoppedBallNorm

/-!
# Stopped-ball diagonal envelope supplies the spatial step cap

The literal population tangent operator norm is bounded on the accepted
ball by the kernel-diagonal envelope.  Its scalar stability budget therefore
replaces the abstract spatial operator-norm hypothesis in the fixed-filter
finite-horizon capture theorem.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Actual finite-horizon capture with the operator-step norm paid by the
stopped-ball tangent-kernel diagonal envelope.  The moving-operator and
second-variation spatial bounds remain explicit local analytic inputs. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_diagonalEnvelopeFixedFilterBudgets
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 < eps)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hrate : run.etaInfinity * ((n : ℝ) * mu) / 2 ≤ 1)
    (N : ℕ)
    (hN : N = paperHorizon (run.postEntryLossTrace 0) eps
      (run.etaInfinity * ((n : ℝ) * mu) / 2))
    (E acceptedRadius stepRadius radius H Hf delta : ℝ)
    (hacceptedRadius : 0 ≤ acceptedRadius) (hstepRadius : 0 ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hH : 0 ≤ H) (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hHf : 0 ≤ Hf) (hdelta : 0 ≤ delta)
    (hoperatorStab :
      2 * run.etaInfinity *
        stoppedBallTangentKernelDiagonalEnvelope run.fixed
          (run.postEntryTrajectory 0) acceptedRadius ≤ 2)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hpathBudget : 4 * E * run.etaInfinity * N ≤ acceptedRadius ^ 2)
    (hstepLocal : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ acceptedRadius →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ stepRadius)
    (hTaylor : ∀ t < N,
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ radius) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hsecondSpatial : ∀ parameters,
      trainableEuclideanDistance (run.postEntryTrajectory 0) parameters ≤ acceptedRadius →
      ∀ eta, 0 ≤ eta → eta ≤ 2 * run.etaInfinity → ∀ x t,
        t ∈ Icc (0 : ℝ) 1 →
        |networkSecondVariationAlong run.fixed parameters
          (populationGradient run.fixed parameters run.target.eval) (-eta * t) x| ≤
            Hf * trainableNormSq
              (populationGradient run.fixed parameters run.target.eval))
    (hmoveSpatial : ∀ parameters,
      trainableEuclideanDistance (run.postEntryTrajectory 0) parameters ≤ acceptedRadius →
      ‖normalizedL2TangentOperator run.fixed parameters -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta)
    (hentryFilter : ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 run.fixed (run.postEntryTrajectory 0)
          run.target.continuous_eval)‖ ≤ Real.sqrt eps / 32)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity * Real.sqrt (2 * E) ≤
        Real.sqrt eps / 32)
    (hTaylorBudget : 2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hdeltaSmall : delta ≤ mu / 8) :
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  apply run.postEntry_captureBy_paperHorizon_of_spatialFixedFilterBudgets
    hn hgradient hmu heps hInfinity hKick hrate N hN E acceptedRadius
      stepRadius radius H Hf delta
      (stoppedBallTangentKernelDiagonalEnvelope run.fixed
        (run.postEntryTrajectory 0) acceptedRadius)
      hacceptedRadius hstepRadius hmargin hH hstable hHf hdelta hoperatorStab
      hentry hpathBudget hstepLocal hTaylor
  · intro parameters hball
    exact norm_populationL2TangentOperator_le_stoppedBallEnvelope
      run.fixed (run.postEntryTrajectory 0) parameters hn acceptedRadius hball
  · exact hsecondSpatial
  · exact hmoveSpatial
  · exact hentryFilter
  · exact hdriftBudget
  · exact hTaylorBudget
  · exact hdeltaSmall

#print axioms ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_diagonalEnvelopeFixedFilterBudgets

end

end MMNNTrain
