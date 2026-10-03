import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetPrefix
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedRegionPL
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedRegionCertificate
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealProbabilityLowerBound

/-!
# Stopped-region certificates on the analytic curve-net event

The stopped dynamics only need full-entry deterministic estimates pointwise
on their actual good event.  This file first records that subset form of the
certificate assembly and then specializes it to the measurable analytic-net
event with its explicit real-valued failure budget.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Assemble the stopped-region certificate on any probabilistic good event
contained in full entry. -/
def initializedMMNNStoppedRegionCertificate_of_goodEventManuscriptBudget
    (target : RealTrigPolynomial) {n r : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (failure B A W H etaKick etaInfinity E rho nmu epsilon : ℝ)
    (hfailure : 0 ≤ failure)
    (hgoodProbability : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real good)
    (hfullEntry : ∀ z ∈ good, z ∈ fullEntryEvent n r B A W H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hrho : 0 ≤ rho)
    (hentryUpper : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ good,
      4 * E * etaInfinity *
          initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hentry : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : ∀ z ∈ good,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤ (rho / 10) ^ 2)
    (hstable : ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        learningRate etaKick etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) *
                (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) ≤ 1)
    (hpl : ∀ z ∈ good,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * rho / 4) nmu) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon := by
  refine
    { good := good
      failure := ENNReal.ofReal failure
      good_probability := one_sub_ofReal_le_measure_of_one_sub_le_measureReal
        (initializationProbabilitySpace n r) good hfailure hgoodProbability
      energy := fun _ ↦ E
      radius := fun _ ↦ 3 * rho / 4
      epsilon_pos := hepsilon
      etaInfinity_pos := hInfinity
      etaInfinity_lt_kick := hKick
      nmu_pos := hnmu
      rate_le_one := hrate
      entry_upper := ?_
      radius_nonneg := ?_
      radius_budget := ?_
      entry := ?_
      half_descent := ?_
      pl_succ := ?_ }
  · intro z hz
    exact hentryUpper z hz
  · intro _ _
    positivity
  · intro z hz
    exact hbudget z hz
  · intro z hz
    exact hentry z hz
  · intro z hz t ht _ _
    exact fullEntryManuscriptBudgetPrefix
      target B A W H etaKick etaInfinity E rho hB hA hW hInfinity hKick z
        (hfullEntry z hz)
        (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z)
        (hentryUpper z hz) hrho (hbudget z hz) (hmargin z hz) (hstable z hz) t ht
  · intro z hz t _ hdistance _
    exact initializedPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
      target etaKick etaInfinity z (3 * rho / 4) nmu (hpl z hz) (t + 1) hdistance

/-- Specialization to full entry intersected with success of the explicit
Taylor-curve/source grid.  Its failure field is exactly the sum of the
full-entry Gaussian budget and analytic-net Hoeffding budget. -/
def initializedMMNNStoppedRegionCertificate_of_analyticCurveNetManuscriptBudget
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (B A W H R step epsilonNet etaKick etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilonNet : 0 ≤ epsilonNet)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hrho : 0 ≤ rho)
    (hentryUpper : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilonNet,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilonNet,
      4 * E * etaInfinity *
          initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hentry : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilonNet,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilonNet,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤ (rho / 10) ^ 2)
    (hstable : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilonNet,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        learningRate etaKick etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) *
                (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) ≤ 1)
    (hpl : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilonNet,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * rho / 4) nmu) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon := by
  let good := initializationPostKickAnalyticCurveNetGoodEvent
    n r d L N B A W H R step epsilonNet
  let failure := fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L N epsilonNet
  apply initializedMMNNStoppedRegionCertificate_of_goodEventManuscriptBudget
    target good failure B A W H etaKick etaInfinity E rho nmu epsilon
  · dsimp only [failure, fullEntryGaussianFailureBudget,
      postKickAnalyticCurveNetFailureBudget]
    positivity
  · simpa only [good, failure] using
      measureReal_initializationPostKickAnalyticCurveNetGoodEvent_lower
        hn hr hN hB hA hW hH hepsilonNet
  · intro z hz
    exact (mem_initializationPostKickAnalyticCurveNetGoodEvent hz).1
  · exact hB
  · exact hA
  · exact hW
  · exact hInfinity
  · exact hKick
  · exact hnmu
  · exact hrate
  · exact hepsilon
  · exact hrho
  · simpa only [good] using hentryUpper
  · simpa only [good] using hbudget
  · simpa only [good] using hentry
  · simpa only [good] using hmargin
  · simpa only [good] using hstable
  · simpa only [good] using hpl

end

end MMNNTrain
