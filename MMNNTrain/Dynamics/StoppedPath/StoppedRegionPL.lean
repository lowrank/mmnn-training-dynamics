import MMNNTrain.Model.Calculus.PopulationGradientPL
import MMNNTrain.Dynamics.StoppedPath.StoppedCandidateRegion

/-!
The stopped-ball Polyak--Lojasiewicz transport layer.

The analytic part of the manuscript must prove a lower bound for the exact
product-measure tangent energy uniformly on the declared Euclidean/Frobenius
ball.  This module makes the subsequent conversion to the literal population
gradient and finite candidate-Taylor trajectory explicit.  It does not assert
that analytic lower bound, or replace it by a pointwise kernel statement.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The exact product-measure tangent-energy lower bound required uniformly
on one genuine Euclidean/Frobenius ball. -/
def ProductTangentKernelEnergyLowerOnTrainableBall {n r : ℕ}
    (fixed : FixedParameters n r) (center : TrainableParameters n r) (target : ℝ → ℝ)
    (radius nmu : ℝ) : Prop :=
  ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
    nmu * populationLoss fixed parameters target ≤
      ∫ p, residualTangentKernelIntegrand fixed parameters target p
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- The concrete population-gradient PL inequality required uniformly on one
genuine Euclidean/Frobenius ball. -/
def PopulationGradientPLOnTrainableBall {n r : ℕ}
    (fixed : FixedParameters n r) (center : TrainableParameters n r) (target : ℝ → ℝ)
    (radius nmu : ℝ) : Prop :=
  ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
    nmu * populationLoss fixed parameters target ≤
      trainableNormSq (populationGradient fixed parameters target)

/-- A uniform lower bound for the exact product-measure tangent energy gives
the corresponding uniform PL field for the literal population gradient. -/
theorem populationGradientPLOnTrainableBall_of_productTangentKernelEnergyLower
    {n r : ℕ} (fixed : FixedParameters n r) (center : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (radius nmu : ℝ)
    (hlower : ProductTangentKernelEnergyLowerOnTrainableBall fixed center target radius nmu) :
    PopulationGradientPLOnTrainableBall fixed center target radius nmu := by
  intro parameters hparameters
  exact populationGradient_pl_of_product_tangentKernel_energy_lower fixed parameters htarget nmu
    (hlower parameters hparameters)

/-- The stopped-ball product-energy field supplies PL at every post-entry
iterate whose distance from the entry point is within that ball. -/
theorem ScheduledMMNNRun.postEntry_pl_of_productTangentKernelEnergyLowerOnBall
    {n r : ℕ} (run : ScheduledMMNNRun n r) (radius nmu : ℝ)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters = populationGradient run.fixed parameters run.target.eval)
    (hlower : ProductTangentKernelEnergyLowerOnTrainableBall run.fixed
      (run.postEntryTrajectory 0) run.target.eval radius nmu)
    (t : ℕ)
    (ht : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ radius) :
    nmu * run.postEntryLossTrace t ≤
      trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
  change nmu * populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval ≤
    trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))
  rw [hgradient]
  exact populationGradientPLOnTrainableBall_of_productTangentKernelEnergyLower run.fixed
    (run.postEntryTrajectory 0) run.target.continuous_eval radius nmu hlower
    (run.postEntryTrajectory t) ht

/-- The exact stopped-ball tangent-energy lower bound can replace the local
PL premise in the finite candidate-Taylor hitting theorem.  The candidate-step
margin and Taylor inequality remain separate hypotheses. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_localCandidateTaylor_and_ballPL
    {n r : ℕ} (run : ScheduledMMNNRun n r) (E rho nmu epsilon H : ℝ)
    (hrho : 0 ≤ rho) (hH : 0 ≤ H) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hnmu : 0 < nmu) (hrate : run.etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity *
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2) ≤
        (3 * rho / 4) ^ 2)
    (hstep : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ rho / 10)
    (hTaylor : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ rho) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hgradient : ∀ parameters,
      run.parameterGradient parameters = populationGradient run.fixed parameters run.target.eval)
    (hpl : ProductTangentKernelEnergyLowerOnTrainableBall run.fixed
      (run.postEntryTrajectory 0) run.target.eval (3 * rho / 4) nmu) :
    HitsBy run.postEntryLossTrace epsilon
      (paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2)) := by
  apply run.postEntry_captureBy_paperHorizon_of_localCandidateTaylor E rho nmu epsilon H hrho hH
    hInfinity hKick hstable hnmu hrate hepsilon hentry hbudget hstep hTaylor
  intro t _ ht _
  exact run.postEntry_pl_of_productTangentKernelEnergyLowerOnBall (3 * rho / 4) nmu hgradient
    hpl t ht

end

end MMNNTrain
