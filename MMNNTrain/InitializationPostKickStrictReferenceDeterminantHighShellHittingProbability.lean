import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellHitting

/-!
The finite-union probability bridge for the four-charge eventwise hitting
closure.  This contains no new concentration estimate: it only transports a
lower bound through the deterministic event inclusion.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Any lower probability for the four-charge event transfers to the literal
paper-horizon first-hitting event once its eventwise finite closure is known. -/
theorem measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_highShellGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ}
    (delta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon failure : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
          target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d))
    (hhitting : ∀ z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z)) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
          epsilon) := by
  calc
    1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
            target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
              amplitudeRadius residualFloor d) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
            epsilon) := by
      apply measureReal_mono
      · intro z hz
        exact hhitting z hz
      · exact measure_ne_top _ _

/-- The four explicit tail charges of the strict-reference high-shell event
feed directly into the initialized paper-horizon conclusion once its
deterministic eventwise capture has been supplied.  This is only the final
union-bound-to-hitting assembly; it introduces no concentration premise. -/
theorem measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_highShellFailureBounds
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ}
    (delta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon : ℝ)
    {highFailure fullFailure complementFailure determinantFailure : ℝ}
    (hhigh : 1 - highFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
          highRadius amplitudeRadius residualFloor))
    (hfull : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤ fullFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M strictTau complementRadius) ≤
        complementFailure)
    (hdeterminant :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d)ᶜ ≤
        determinantFailure)
    (hhitting : ∀ z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z)) :
    1 - (highFailure + fullFailure + complementFailure + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
          epsilon) := by
  apply measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_highShellGoodEvent
    target B A W H strictTau expansion fullRadius complementRadius delta sourceTau highRadius
    amplitudeRadius residualFloor (etaKick n r expansion) etaInfinity nmu epsilon
  · exact
      measureReal_initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_lower
        target B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d hhigh hfull hcomplement hdeterminant
  · exact hhitting

end RealTrigPolynomial

end

end MMNNTrain
