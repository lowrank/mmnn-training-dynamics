import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticConcreteEnergyEvent

/-!
The concrete-event anti-concentration specialization for the hidden quadratic
five-score field.

The determinant, row-Gram trace, and coefficient-energy trace conditions are
collected in one measurable non-amplitude event.  Thus the only unresolved
probabilistic term in the resulting global small-box estimate is exactly the
pushforward mass of that event's complement.  This module does not estimate
that mass.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The literal concrete determinant--trace--energy event gives a global
five-score small-box estimate.  Its only event-probability charge is the
non-amplitude environment mass of the concrete event complement. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_concreteEnergyEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (sigma delta eta d T L c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4))
    (htraceHalf : c * L / 3 ≤ 1 / 2)
    (hexpTail : Real.exp (-(c * delta / 2) + c * L / 3) ≤ eta)
    {t : ℝ} (ht : 0 ≤ t) (hsigmaPos : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (finiteFiveAbsBoxEvent (initializationActualHiddenKickScoreFamily n r 5 target v a) t) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L)ᶜ +
        (ENNReal.ofReal eta +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
  exact
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_covarianceCertificate_on
      target v a (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L)
      (measurableSet_sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L
        htarget.measurable fun j ↦ (hv j).measurable)
      sigma delta eta
      (hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_concreteEnergyEvent
        target v a sigma delta eta d T L c hn hc htarget hv hT hsigma htraceHalf hexpTail)
      (measurable_uncurry_sourceInitialHiddenKickQuadraticScoreFamily target v a htarget hv)
      hn ht hsigmaPos

end

end MMNNTrain
