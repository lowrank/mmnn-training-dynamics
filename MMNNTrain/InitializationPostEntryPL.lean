import MMNNTrain.InitializedRun
import MMNNTrain.OuterCovariancePerturbationPL

/-!
The entry PL interface for the exact initialized MMNN run.  A raw covariance
ridge and an explicit first-kick outer-feature displacement give PL at the
literal post-entry iterate.  The feature displacement and covariance ridge
remain analytic hypotheses.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A raw output-covariance lower form and uniform first-kick outer-feature
closeness give the population-gradient PL inequality at the actual post-entry
iterate of the initialized run. -/
theorem initializedPopulationGradientRun_entry_pl_of_rawCovariance_lower_and_outerFeatureL2_close
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (κ ε : ℝ) (hε : 0 ≤ ε) (hn : n ≠ 0)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤ inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 f) f)
    (hclose : ∀ k, ‖outerFeatureL2 (decodeInitialization z).1
        (decodeInitialization z).2 k -
      outerFeatureL2 (decodeInitialization z).1
        (populationGradientTrajectory (decodeInitialization z).1 target etaKick etaInfinity
          (decodeInitialization z).2 1) k‖ ≤ ε) :
    (n : ℝ) * (2 * (κ - 2 * ε)) *
        populationLoss (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory 1)
          target.eval ≤
      trainableNormSq
        ((initializedPopulationGradientRun target etaKick etaInfinity z).parameterGradient
          ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory 1)) := by
  simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun] using
    populationGradient_pl_of_normalizedOutputFeatureCovariance_lower_and_outerFeatureL2_close
      (decodeInitialization z).1 (decodeInitialization z).2
      (populationGradientTrajectory (decodeInitialization z).1 target etaKick etaInfinity
        (decodeInitialization z).2 1)
      target.continuous_eval κ ε hε hn hlower hclose

end

end MMNNTrain
