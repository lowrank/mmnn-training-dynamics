import MMNNTrain.InitializationPostKickStrictReferenceDeterminantEntry
import MMNNTrain.InitializedEntryTailMainTheorem

/-!
The exact initialized entry-tail certificate obtained from the synchronized
strict-reference first-kick event and an explicit later-time tail input.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Package the common strict-reference first-kick event as the entry part of
the exact initialized entry-tail certificate.  The later adaptive tail remains
an explicit input at every sample on this event. -/
def initializedMMNNEntryTailCertificate_of_referenceDetGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (etaInfinity hessianBound epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
          B A W H tau fullRadius complementRadius d))
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hresidual : ∀ z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d,
      HasInitializationPostKickRelativeTargetResidual target n r expansion epsilon z)
    (htail : ∀ z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
        (initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z)
        (etaKick n r expansion) etaInfinity hessianBound
        ((n : ℝ) * initializationPostKickReferenceDeterminantMargin
          target n r B W fullRadius complementRadius expansion d)) :
    InitializedMMNNEntryTailCertificate target (etaKick n r expansion) etaInfinity hessianBound
      ((n : ℝ) * initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) epsilon where
  good := initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
    B A W H tau fullRadius complementRadius d
  failure := failure
  good_probability := hgood
  epsilon_pos := hepsilon
  nmu_pos := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmargin
  entry := by
    intro z hz
    right
    exact initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual_of_margin_pos
      target hn B A W H tau expansion fullRadius complementRadius hd hz epsilon etaInfinity
      hepsilon.le hepsilon_lt_one hmargin (hresidual z hz)
  tail := htail

/-- The synchronized strict-reference event gives the initialized paper-horizon
probability conclusion once its explicit margin, residual, and later tail
inputs are supplied. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_referenceDetGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (etaInfinity hessianBound epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
          B A W H tau fullRadius complementRadius d))
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hresidual : ∀ z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d,
      HasInitializationPostKickRelativeTargetResidual target n r expansion epsilon z)
    (htail : ∀ z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
        (initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z)
        (etaKick n r expansion) etaInfinity hessianBound
        ((n : ℝ) * initializationPostKickReferenceDeterminantMargin
          target n r B W fullRadius complementRadius expansion d)) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity
          ((n : ℝ) * initializationPostKickReferenceDeterminantMargin
            target n r B W fullRadius complementRadius expansion d) epsilon) :=
  highProbability_initializedMMNN_paperFirstHitting_of_entryTail target
    (etaKick n r expansion) etaInfinity hessianBound
    ((n : ℝ) * initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d) epsilon
    (initializedMMNNEntryTailCertificate_of_referenceDetGoodEvent target hn B A W H tau expansion
      fullRadius complementRadius hd etaInfinity hessianBound epsilon hepsilon hepsilon_lt_one
      failure hgood
      hmargin hresidual htail)

end RealTrigPolynomial

end

end MMNNTrain
