import MMNNTrain.InitializationPostKickDirectTaylorHighResidual
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The common event carrying the projected direct-Taylor high shell, both strict
source bounds, and the initialized reference determinant lower bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The common first-kick event on which the direct-Taylor residual shell and
the strict-reference covariance certificate hold simultaneously. -/
def initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
    (target : RealTrigPolynomial) (n r M : ℕ)
    (B A W H strictTau fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ((fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
      highRadius amplitudeRadius residualFloor ∩
    (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius)ᶜ) ∩
      (initializationActualStrictComplementSourceTailEvent n r M strictTau complementRadius)ᶜ) ∩
    initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d

/-- On the common projected-high/strict-reference event, a positive covariance
margin gives the literal initialized post-entry time-zero PL inequality. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_entry_pl
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaKick : 0 ≤ etaKick n r expansion)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))))
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius) :
    ((n : ℝ) *
      (2 * (initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 - 2 * beta))) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  rcases hz with ⟨⟨⟨hzhigh, hzfull⟩, hzcomplement⟩, hzdet⟩
  have hzstrict : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius d :=
    ⟨⟨⟨hzhigh.1, hzfull⟩, hzcomplement⟩, hzdet⟩
  exact fullEntryDirectTaylorHighResidualShell_initializedMMNNPostEntry_pl_zero_of_referenceDet
    target hn B A W H strictTau expansion fullRadius complementRadius hd hzstrict hhighFull
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaKick hinitial_budget htransport
    hmargin hzhigh

/-- The common first-kick event reaches the literal PL inequality under the
standard half-initial-error scalar calibration, with no raw transport premise.
-/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_entry_pl_of_calibration
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor beta etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1) (hetaKick : 0 ≤ etaKick n r expansion)
    (hhigh_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      (beta / 2) * residualFloor)
    (hceiling : B + (n : ℝ) * A + target.coefficientSum ≤ 3 * residualFloor / 2)
    (hmovement : 12 * fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * residualFloor)
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius) :
    ((n : ℝ) *
      (2 * (initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 - 2 * beta))) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  rcases hz with ⟨⟨⟨hzhigh, hzfull⟩, hzcomplement⟩, hzdet⟩
  have hzstrict : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius d :=
    ⟨⟨⟨hzhigh.1, hzfull⟩, hzcomplement⟩, hzdet⟩
  exact fullEntryDirectTaylorHighResidualShell_postEntry_pl_of_calibration
    target hn B A W H strictTau expansion fullRadius complementRadius hd hzstrict hhighFull
    delta sourceTau highRadius amplitudeRadius residualFloor beta etaInfinity
    hB hA hW hH hdelta hsourceTau hbeta hbeta_lt_one hetaKick hhigh_budget hceiling hmovement
    hmargin hzhigh

/-- A projected-high shell lower bound and the three literal strict/determinant
tail charges give the common-event lower probability by successive union
bounds, without any independence claim. -/
theorem measureReal_initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_lower
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor d : ℝ)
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
        determinantFailure) :
    1 - (highFailure + fullFailure + complementFailure + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantHighShellGoodEvent target n r M
          B A W H strictTau fullRadius complementRadius delta sourceTau highRadius amplitudeRadius
            residualFloor d) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let high := fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H delta sourceTau
    highRadius amplitudeRadius residualFloor
  let fullTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius
  let complementTail :=
    initializationActualStrictComplementSourceTailEvent n r M strictTau complementRadius
  let det := initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d
  have hfirst : 1 - (highFailure + fullFailure) ≤ μ.real (high ∩ fullTailᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ high fullTail
      (by simpa only [μ, high] using hhigh) (by simpa only [μ, fullTail] using hfull)
    calc
      1 - (highFailure + fullFailure) = 1 - highFailure - fullFailure := by ring
      _ ≤ μ.real (high ∩ fullTailᶜ) := h
  have hsecond : 1 - (highFailure + fullFailure + complementFailure) ≤
      μ.real ((high ∩ fullTailᶜ) ∩ complementTailᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ (high ∩ fullTailᶜ) complementTail
      hfirst (by simpa only [μ, complementTail] using hcomplement)
    calc
      1 - (highFailure + fullFailure + complementFailure) =
          1 - (highFailure + fullFailure) - complementFailure := by ring
      _ ≤ μ.real ((high ∩ fullTailᶜ) ∩ complementTailᶜ) := h
  have hthird := measureReal_inter_compl_lower_of_measure_le μ
    ((high ∩ fullTailᶜ) ∩ complementTailᶜ) detᶜ
    hsecond (by simpa only [μ, det] using hdeterminant)
  calc
    1 - (highFailure + fullFailure + complementFailure + determinantFailure) =
        1 - (highFailure + fullFailure + complementFailure) - determinantFailure := by ring
    _ ≤ μ.real (((high ∩ fullTailᶜ) ∩ complementTailᶜ) ∩ (detᶜ)ᶜ) := hthird
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantHighShellGoodEvent target n r M
          B A W H strictTau fullRadius complementRadius delta sourceTau highRadius amplitudeRadius
            residualFloor d) := by
      simp only [μ, high, fullTail, complementTail, det,
        initializationPostKickStrictReferenceDeterminantHighShellGoodEvent,
        compl_compl, inter_assoc]

end RealTrigPolynomial

end

end MMNNTrain
