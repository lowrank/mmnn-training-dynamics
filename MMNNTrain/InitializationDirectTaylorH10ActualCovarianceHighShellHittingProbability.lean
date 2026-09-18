import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellHitting

/-!
The probability bridge from the actual direct-Taylor covariance high-shell to
the literal initialized paper-horizon first-hitting event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A lower probability for the actual direct-Taylor common event transfers to
the literal paper-horizon first-hitting event once the eventwise finite closure
is supplied. -/
theorem measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_directTaylorH10HighShell
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ) {d : ℝ}
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon failure : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor))
    (hhitting : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z)) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
          epsilon) := by
  calc
    1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
            B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
              projectionHighRadius amplitudeRadius residualFloor) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
            epsilon) := by
      apply measureReal_mono
      · intro z hz
        exact hhitting z hz
      · exact measure_ne_top _ _

end RealTrigPolynomial

end

end MMNNTrain
