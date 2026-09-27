import MMNNTrain.InitializationStoppedRegionAnalyticCurveNetCertificate
import MMNNTrain.PopulationLossSimultaneousStepTaylor

/-!
# Stopped-region certificates from directional regularity

The manuscript controls the loss Hessian on the stopped parameter ball.  Along
an actual candidate line this says that the second variation is at most the
ball regularity constant times the squared gradient norm.  This file consumes
that exact condition directly, avoiding the coarser full-entry quadratic
curvature envelope.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A candidate-line second-variation bound and the manuscript stability test
give the exact half-descent inequality required by the stopped certificate. -/
theorem initializedPopulationGradientRun_postEntry_halfDescent_of_directionalRegularity
    (target : RealTrigPolynomial) {n r : ℕ} (etaKick etaInfinity lossCurvature : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hcurvature : 0 ≤ lossCurvature)
    (hstable : 2 * etaInfinity * lossCurvature ≤ 1)
    (z : InitializationCoordinate n r → ℝ) (t : ℕ)
    (hregularity : ∀ u ∈ Icc
      (-learningRate etaKick etaInfinity (t + 1)) 0,
      populationLossLineSecondVariationAlong (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
        (populationGradient (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          target.eval) target.eval u ≤
        lossCurvature * trainableNormSq
          (populationGradient (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            target.eval)) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
        learningRate etaKick etaInfinity (t + 1) / 2 *
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
  let eta := learningRate etaKick etaInfinity (t + 1)
  let parameters :=
    (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t
  let gradient := populationGradient (decodeInitialization z).1 parameters target.eval
  have heta : 0 ≤ eta :=
    (hInfinity.trans (etaInfinity_lt_learningRate hInfinity hKick)).le
  have hetaUpper : eta ≤ 2 * etaInfinity :=
    (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick).2.le
  have hetaCurvature : eta * lossCurvature ≤ 1 :=
    (mul_le_mul_of_nonneg_right hetaUpper hcurvature).trans hstable
  have hgradient : 0 ≤ trainableNormSq gradient := trainableNormSq_nonneg _
  have hquadratic : eta ^ 2 *
      (lossCurvature * trainableNormSq gradient) / 2 ≤
      eta / 2 * trainableNormSq gradient := by
    nlinarith [mul_nonneg heta hgradient]
  have hTaylor := populationLoss_populationGradientStep_le_of_lineSecondVariation_le
    (decodeInitialization z).1 parameters target.continuous_eval eta
      (lossCurvature * trainableNormSq gradient) heta
      (by simpa only [eta, parameters, gradient] using hregularity)
  have hdescent : populationLoss (decodeInitialization z).1
      (simultaneousStep parameters gradient eta) target.eval ≤
      populationLoss (decodeInitialization z).1 parameters target.eval -
        eta / 2 * trainableNormSq gradient := by
    exact hTaylor.trans (by linarith)
  simpa only [eta, parameters, gradient, initializedMMNNPostEntryLoss,
    initializedMMNNPostEntryGradientSq, initializedPopulationGradientRun,
    exactPopulationGradientRun, concreteScheduledMMNNRun,
    ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.postEntryLossTrace,
    ScheduledMMNNRun.lossTrace, populationLossTrace, populationGradientTrajectory,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdescent

/-- Assemble a stopped-region certificate using the exact candidate-line
regularity condition.  No full-entry curvature envelope occurs. -/
def initializedMMNNStoppedRegionCertificate_of_goodEventDirectionalRegularity
    (target : RealTrigPolynomial) {n r : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (failure etaKick etaInfinity E radius nmu epsilon lossCurvature : ℝ)
    (hfailure : 0 ≤ failure)
    (hgoodProbability : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real good)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hradius : 0 ≤ radius)
    (hcurvature : 0 ≤ lossCurvature)
    (hstable : 2 * etaInfinity * lossCurvature ≤ 1)
    (hentryUpper : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ good,
      4 * E * etaInfinity *
          initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ radius ^ 2)
    (hentry : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hregularity : ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ radius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
        ∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
          populationLossLineSecondVariationAlong (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            (populationGradient (decodeInitialization z).1
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
              target.eval) target.eval u ≤
            lossCurvature * trainableNormSq
              (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
                target.eval))
    (hpl : ∀ z ∈ good,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        target.eval radius nmu) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon := by
  refine
    { good := good
      failure := ENNReal.ofReal failure
      good_probability := one_sub_ofReal_le_measure_of_one_sub_le_measureReal
        (initializationProbabilitySpace n r) good hfailure hgoodProbability
      energy := fun _ ↦ E
      radius := fun _ ↦ radius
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
  · exact hentryUpper
  · intro _ _; exact hradius
  · exact hbudget
  · exact hentry
  · intro z hz t ht hdistance hloss
    exact initializedPopulationGradientRun_postEntry_halfDescent_of_directionalRegularity
      target etaKick etaInfinity lossCurvature hInfinity hKick hcurvature hstable z t
        (hregularity z hz t ht hdistance hloss)
  · intro z hz t _ hdistance _
    exact initializedPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
      target etaKick etaInfinity z radius nmu (hpl z hz) (t + 1) hdistance

end

end MMNNTrain
