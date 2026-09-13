import MMNNTrain.InitializedRun
import MMNNTrain.InitializationFirstKickOuterFeatureMovement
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

/-- On full entry, the explicit first-kick feature-displacement estimate
discharges the feature-closeness premise of the exact post-entry PL handoff.
The raw covariance lower form remains the genuinely analytic premise. -/
theorem fullEntryEvent_initializedPopulationGradientRun_entry_pl_of_rawCovariance_lower
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (κ : ℝ) (hn : n ≠ 0)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤ inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 f) f) :
    (n : ℝ) *
        (2 * (κ - 2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))) *
        populationLoss (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory 1)
          target.eval ≤
      trainableNormSq
        ((initializedPopulationGradientRun target etaKick etaInfinity z).parameterGradient
          ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory 1)) := by
  let ε : ℝ := (r : ℝ) * W *
    (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
      (B + (n : ℝ) * A + target.coefficientSum))
  have hresidualEnvelope : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hε : 0 ≤ ε := by
    dsimp only [ε]
    exact mul_nonneg (mul_nonneg (by positivity) hW)
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num) (by positivity))
            (abs_nonneg _))
          (mul_nonneg (mul_nonneg (by positivity) hA) hW))
        hresidualEnvelope)
  have htrajectory :
      populationGradientTrajectory (decodeInitialization z).1 target etaKick etaInfinity
        (decodeInitialization z).2 1 =
        simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          etaKick := by
    change simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (learningRate etaKick etaInfinity 0) = _
    rw [learningRate_zero]
  have hclose : ∀ k, ‖outerFeatureL2 (decodeInitialization z).1
      (decodeInitialization z).2 k -
      outerFeatureL2 (decodeInitialization z).1
        (populationGradientTrajectory (decodeInitialization z).1 target etaKick etaInfinity
          (decodeInitialization z).2 1) k‖ ≤ ε := by
    intro k
    rw [htrajectory]
    simpa only [ε] using
      fullEntryEvent_norm_sub_outerFeatureL2_populationGradientStep_le
        B A W H hB hA hW z hz target hn etaKick k
  simpa only [ε] using
    initializedPopulationGradientRun_entry_pl_of_rawCovariance_lower_and_outerFeatureL2_close
      target etaKick etaInfinity z κ ε hε hn hlower hclose

end

end MMNNTrain
