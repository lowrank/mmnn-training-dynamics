import MMNNTrain.ScheduledFixedFilterDiagonalEnvelopeHorizon
import MMNNTrain.PopulationGradientEnvelope
import MMNNTrain.UniformTangentKernelBounds
import MMNNTrain.CandidateStepMargin
import MMNNTrain.StoppedBallTangentCertificate

/-!
# Local complete-step margin from stopped-ball loss

The stopped-ball diagonal tangent-kernel envelope controls the full
cross-kernel, hence the squared population gradient.  A scalar schedule and
radius budget then bounds the literal complete candidate step.  The loss
assumption is local to the accepted iterate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- At an accepted iterate with loss at most `E`, the explicit diagonal
envelope and scalar step budget pay the complete-step radius. -/
theorem ScheduledMMNNRun.postEntry_stepDistance_le_of_stoppedBallLoss
    {n r : ℕ} (run : ScheduledMMNNRun n r)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    (t : ℕ) (E acceptedRadius stepRadius : ℝ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hball : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ acceptedRadius)
    (hloss : run.postEntryLossTrace t ≤ E)
    (hbudget : 4 * run.etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope run.fixed
        (run.postEntryTrajectory 0) acceptedRadius * E) ≤ stepRadius ^ 2)
    (hstepRadius : 0 ≤ stepRadius) :
    trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ stepRadius := by
  let Kcap := stoppedBallTangentKernelDiagonalEnvelope run.fixed
    (run.postEntryTrajectory 0) acceptedRadius
  have hKcap : 0 ≤ Kcap := by
    dsimp only [Kcap, stoppedBallTangentKernelDiagonalEnvelope]
    positivity
  have hkernel (x y : ℝ) :
      |tangentKernel run.fixed (run.postEntryTrajectory t) x y| ≤ Kcap := by
    apply abs_tangentKernel_le_of_diagonal_le
    · exact tangentKernel_diagonal_le_stoppedBallEnvelope run.fixed
        (run.postEntryTrajectory 0) (run.postEntryTrajectory t) acceptedRadius x hball
    · exact tangentKernel_diagonal_le_stoppedBallEnvelope run.fixed
        (run.postEntryTrajectory 0) (run.postEntryTrajectory t) acceptedRadius y hball
  have hgrad : trainableNormSq
      (run.parameterGradient (run.postEntryTrajectory t)) ≤ 2 * Kcap * E := by
    rw [hgradient]
    calc
      _ ≤ 2 * Kcap * populationLoss run.fixed (run.postEntryTrajectory t)
          run.target.eval :=
        trainableNormSq_populationGradient_le_two_mul_tangentKernelEnvelope_mul_populationLoss
          run.fixed (run.postEntryTrajectory t) run.target.continuous_eval hKcap hkernel
      _ ≤ 2 * Kcap * E := by
        have hloss' : populationLoss run.fixed (run.postEntryTrajectory t)
            run.target.eval ≤ E := by
          change populationLoss run.fixed (run.postEntryTrajectory t)
            run.target.eval ≤ E at hloss
          exact hloss
        exact mul_le_mul_of_nonneg_left hloss' (by positivity)
  exact run.postEntry_stepDistance_le_of_gradientNormSq_margin t
    (2 * Kcap * E) stepRadius hInfinity hKick hgrad hbudget hstepRadius

end

end MMNNTrain
