import MMNNTrain.Dynamics.StoppedPath.StoppedPathUniformBall
import MMNNTrain.Dynamics.StoppedPath.StoppedBallTangentCertificate

/-!
The deterministic composition from one finite stopped-path energy budget to
the diagonal tangent-kernel envelope throughout the resulting Euclidean/
Frobenius ball.  This supplies neither a Hessian estimate nor a descent,
probabilistic, or adaptive-trajectory assertion.
-/

namespace MMNNTrain

noncomputable section

/-- A manuscript post-entry energy/radius budget controls the diagonal
tangent kernel at every iterate through the finite horizon, uniformly in the
source input. -/
theorem ScheduledMMNNRun.tangentKernel_postEntry_diagonal_le_of_manuscript_budget_uniform
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (henergy : run.postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ ρ ^ 2) :
    ∀ t ≤ N, ∀ x : ℝ,
      tangentKernel run.fixed (run.postEntryTrajectory t) x x ≤
        stoppedBallTangentKernelDiagonalEnvelope run.fixed
          (run.postEntryTrajectory 0) ρ := by
  intro t ht x
  exact tangentKernel_diagonal_le_stoppedBallEnvelope run.fixed
    (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ρ x
    (run.trainableEuclideanDistance_postEntry_le_of_manuscript_budget_uniform
      N E ρ hρ hInfinity hKick henergy hbudget t ht)

end

end MMNNTrain
