import MMNNTrain.Dynamics.StoppedPath.StoppedPathTangentEnvelope
import MMNNTrain.Model.Operators.UniformTangentKernelBounds

/-!
The deterministic passage from the stopped-path diagonal tangent envelope to
the corresponding absolute cross-kernel envelope.  No Hessian, descent,
probability, or adaptive-trajectory assertion is made here.
-/

namespace MMNNTrain

noncomputable section

/-- A manuscript post-entry energy/radius budget controls every tangent-kernel
cross value at every iterate through the finite horizon. -/
theorem ScheduledMMNNRun.abs_tangentKernel_postEntry_le_of_manuscript_budget_uniform
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (henergy : run.postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ ρ ^ 2) :
    ∀ t ≤ N, ∀ x y : ℝ,
      |tangentKernel run.fixed (run.postEntryTrajectory t) x y| ≤
        stoppedBallTangentKernelDiagonalEnvelope run.fixed
          (run.postEntryTrajectory 0) ρ := by
  intro t ht x y
  exact abs_tangentKernel_le_of_diagonal_le run.fixed
    (run.postEntryTrajectory t) x y _
    (run.tangentKernel_postEntry_diagonal_le_of_manuscript_budget_uniform
      N E ρ hρ hInfinity hKick henergy hbudget t ht x)
    (run.tangentKernel_postEntry_diagonal_le_of_manuscript_budget_uniform
      N E ρ hρ hInfinity hKick henergy hbudget t ht y)

end

end MMNNTrain
