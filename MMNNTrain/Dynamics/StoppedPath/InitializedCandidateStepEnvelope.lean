import MMNNTrain.Dynamics.Descent.CandidateStepMargin
import MMNNTrain.Model.Network.InitializedRun
import MMNNTrain.Model.Calculus.PopulationGradientEnvelope
import MMNNTrain.Dynamics.StoppedPath.StoppedPathTangentCrossEnvelope

/-!
Candidate-segment containment for the exact recursively defined population
gradient run.  This consumes a genuine tangent-kernel envelope and removes
the abstract gradient-field equality from the candidate-step argument.
-/

namespace MMNNTrain

noncomputable section

/-- A uniform absolute tangent-kernel envelope at an exact post-entry iterate
controls its entire simultaneous-GD candidate segment under the scalar
`rho / 10` movement margin. -/
theorem exactPopulationGradientRun_candidateSegment_distance_le_of_tangentKernelEnvelope
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r)
    (t : ℕ) (s energy tangentEnvelope rho : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hEnvelope : 0 ≤ tangentEnvelope) (hrho : 0 ≤ rho)
    (hs : 0 ≤ s) (hsone : s ≤ 1)
    (haccepted : trainableEuclideanDistance
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory 0)
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory t)
        ≤ 3 * rho / 4)
    (hloss :
      (exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryLossTrace t ≤
        energy)
    (hkernel : ∀ x y,
      |tangentKernel fixed
        ((exactPopulationGradientRun
          fixed target etaKick etaInfinity initial).postEntryTrajectory t)
        x y| ≤ tangentEnvelope)
    (hmargin : 4 * etaInfinity ^ 2 * (2 * tangentEnvelope * energy) ≤
      (rho / 10) ^ 2) :
    trainableEuclideanDistance
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory 0)
      ((exactPopulationGradientRun
        fixed target etaKick etaInfinity initial).postEntryCandidateSegment t s) ≤ rho := by
  refine ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le_of_tangentBound
    (exactPopulationGradientRun fixed target etaKick etaInfinity initial) t s energy
    (2 * tangentEnvelope) rho hInfinity hKick hrho hs hsone haccepted ?_ hmargin
  change trainableNormSq
      (populationGradient fixed
        ((exactPopulationGradientRun
          fixed target etaKick etaInfinity initial).postEntryTrajectory t)
        target.eval) ≤
      2 * tangentEnvelope * energy
  calc
    trainableNormSq
        (populationGradient fixed
          ((exactPopulationGradientRun
            fixed target etaKick etaInfinity initial).postEntryTrajectory t)
          target.eval) ≤
        2 * tangentEnvelope *
          populationLoss fixed
            ((exactPopulationGradientRun
              fixed target etaKick etaInfinity initial).postEntryTrajectory t)
            target.eval :=
      trainableNormSq_populationGradient_le_two_mul_tangentKernelEnvelope_mul_populationLoss
        fixed
        ((exactPopulationGradientRun
          fixed target etaKick etaInfinity initial).postEntryTrajectory t)
        target.continuous_eval hEnvelope hkernel
    _ ≤ 2 * tangentEnvelope * energy := by
      exact mul_le_mul_of_nonneg_left hloss (by positivity)

/-- The manuscript weighted-gradient energy and radius budget supply the
cross-kernel envelope required by the preceding candidate-containment
theorem.  Thus the only remaining candidate-step input is its scalar margin. -/
theorem exactPopulationGradientRun_candidateSegment_distance_le_of_manuscript_budget
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r)
    (N t : ℕ) (E rho s : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hrho : 0 ≤ rho) (ht : t ≤ N)
    (henergy :
      (exactPopulationGradientRun
        fixed target etaKick etaInfinity initial).postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * etaInfinity * N ≤ rho ^ 2)
    (haccepted : trainableEuclideanDistance
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory 0)
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory t)
        ≤ 3 * rho / 4)
    (hloss :
      (exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryLossTrace t ≤
        E)
    (hs : 0 ≤ s) (hsone : s ≤ 1)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope fixed
        ((exactPopulationGradientRun
          fixed target etaKick etaInfinity initial).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2) :
    trainableEuclideanDistance
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory 0)
      ((exactPopulationGradientRun
        fixed target etaKick etaInfinity initial).postEntryCandidateSegment t s) ≤ rho := by
  let run := exactPopulationGradientRun fixed target etaKick etaInfinity initial
  have hEnvelope : 0 ≤ stoppedBallTangentKernelDiagonalEnvelope fixed
      (run.postEntryTrajectory 0) rho := by
    exact (tangentKernel_diagonal_nonneg fixed (run.postEntryTrajectory t) 0).trans
      (run.tangentKernel_postEntry_diagonal_le_of_manuscript_budget_uniform
        N E rho hrho hInfinity hKick henergy hbudget t ht 0)
  exact exactPopulationGradientRun_candidateSegment_distance_le_of_tangentKernelEnvelope
    fixed target etaKick etaInfinity initial t s E
    (stoppedBallTangentKernelDiagonalEnvelope fixed (run.postEntryTrajectory 0) rho)
    rho hInfinity hKick hEnvelope hrho hs hsone haccepted hloss
    (run.abs_tangentKernel_postEntry_le_of_manuscript_budget_uniform
      N E rho hrho hInfinity hKick henergy hbudget t ht)
    hmargin

/-- The candidate-containment result transported to one literal sample from
the finite-product initialization space. -/
theorem initializedPopulationGradientRun_candidate_distance_le_of_manuscript_budget
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (N t : ℕ) (E rho s : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hrho : 0 ≤ rho) (ht : t ≤ N)
    (henergy :
      (initializedPopulationGradientRun
        target etaKick etaInfinity z).postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * etaInfinity * N ≤ rho ^ 2)
    (haccepted : trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
        ≤ 3 * rho / 4)
    (hloss :
      (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace t ≤ E)
    (hs : 0 ≤ s) (hsone : s ≤ 1)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2) :
    trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      ((initializedPopulationGradientRun
        target etaKick etaInfinity z).postEntryCandidateSegment t s) ≤ rho := by
  simpa only [initializedPopulationGradientRun] using
    exactPopulationGradientRun_candidateSegment_distance_le_of_manuscript_budget
      (decodeInitialization z).1 target etaKick etaInfinity (decodeInitialization z).2 N t E rho s
      hInfinity hKick hrho ht henergy hbudget haccepted hloss hs hsone hmargin

end

end MMNNTrain
