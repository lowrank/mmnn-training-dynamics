import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellProbability
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The common-event bridge for the two determinant ledgers.

The H10 covariance shell uses the literal actual/reference determinant event,
whereas the direct-Taylor first-kick route also needs a raw compression-Gram
determinant event.  These events are not definitionally equal.  This module
therefore intersects them by charging the raw event's complement explicitly;
it does not identify the two determinants or hide an analytic transfer.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A raw determinant tail can be added to the existing H10 shell ledger.

The actual/reference determinant, high-source, and strict-complement charges
are handled by the established H10 theorem.  One additional raw-complement
charge gives the joint event needed by a first-kick argument.
-/
theorem measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_inter_raw_lower_of_shell
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius d : ℝ)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    (raw : Set (InitializationCoordinate n r → ℝ))
    {residualFailure highFailure complementFailure determinantFailure rawFailure : ℝ}
    (hresidual : 1 - residualFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
          projectionHighRadius amplitudeRadius residualFloor))
    (hhigh :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M strictTau
          covarianceHighRadius) ≤ highFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M strictTau
          covarianceComplementRadius) ≤ complementFailure)
    (hdeterminant :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
          target n r d)ᶜ ≤ determinantFailure)
    (hraw :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        rawᶜ ≤ rawFailure) :
    1 - (residualFailure + highFailure + complementFailure + determinantFailure + rawFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor ∩ raw) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
    B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
      projectionHighRadius amplitudeRadius residualFloor
  have hgood : 1 - (residualFailure + highFailure + complementFailure + determinantFailure) ≤
      μ.real good := by
    exact target.measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_of_shell
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d
      delta sourceTau projectionHighRadius amplitudeRadius residualFloor
      hresidual hhigh hcomplement hdeterminant
  have hinter :
      (1 - (residualFailure + highFailure + complementFailure + determinantFailure)) - rawFailure ≤
        μ.real (good ∩ (rawᶜ)ᶜ) :=
    measureReal_inter_compl_lower_of_measure_le μ good rawᶜ hgood hraw
  calc
    1 - (residualFailure + highFailure + complementFailure + determinantFailure + rawFailure) =
        (1 - (residualFailure + highFailure + complementFailure + determinantFailure)) -
          rawFailure := by ring
    _ ≤ μ.real (good ∩ (rawᶜ)ᶜ) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor ∩ raw) := by
      simp only [μ, compl_compl, good]

/- A raw shell lower bound can feed the H10 determinant event directly.

Unlike the preceding wrapper, this version starts from the *joint* raw
determinant/shell event. Thus the raw determinant failure is already charged
in the supplied lower bound; no redundant intersection with `rawᶜ` is
introduced. The output retains the raw event for downstream first-kick
arguments while also supplying the actual/reference determinant event used by
the H10 covariance ledger. -/
theorem measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_inter_raw_lower_of_raw_shell
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius d : ℝ)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    (raw : Set (InitializationCoordinate n r → ℝ))
    {residualFailure highFailure complementFailure determinantFailure : ℝ}
    (hrawShell : 1 - residualFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
          projectionHighRadius amplitudeRadius residualFloor ∩ raw))
    (hhigh :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M strictTau
          covarianceHighRadius) ≤ highFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M strictTau
          covarianceComplementRadius) ≤ complementFailure)
    (hdeterminant :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
          target n r d)ᶜ ≤ determinantFailure) :
    1 - (residualFailure + highFailure + complementFailure + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor ∩ raw) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let shell := fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H
    delta sourceTau projectionHighRadius amplitudeRadius residualFloor
  let high := initializationDirectTaylorH10StrictHighSourceTailEvent n r M strictTau
    covarianceHighRadius
  let complement := initializationDirectTaylorH10StrictComplementSourceTailEvent n r M strictTau
    covarianceComplementRadius
  let determinant := initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
    target n r d
  have hfirst : 1 - (residualFailure + highFailure) ≤ μ.real ((shell ∩ raw) ∩ highᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ (shell ∩ raw) high
      (a := 1 - residualFailure) (b := highFailure)
      (by simpa only [μ, shell] using hrawShell)
      (by simpa only [μ, high] using hhigh)
    calc
      1 - (residualFailure + highFailure) = (1 - residualFailure) - highFailure := by ring
      _ ≤ μ.real ((shell ∩ raw) ∩ highᶜ) := h
  have hsecond : 1 - (residualFailure + highFailure + complementFailure) ≤
      μ.real (((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ ((shell ∩ raw) ∩ highᶜ)
      complement (a := 1 - (residualFailure + highFailure)) (b := complementFailure)
      hfirst (by simpa only [μ, complement] using hcomplement)
    calc
      1 - (residualFailure + highFailure + complementFailure) =
          (1 - (residualFailure + highFailure)) - complementFailure := by ring
      _ ≤ μ.real (((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) := h
  have hthird : 1 - (residualFailure + highFailure + complementFailure + determinantFailure) ≤
      μ.real ((((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) ∩ determinant) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ
      (((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) determinantᶜ hsecond
      (by simpa only [μ, determinant] using hdeterminant)
    calc
      1 - (residualFailure + highFailure + complementFailure + determinantFailure) =
          (1 - (residualFailure + highFailure + complementFailure)) - determinantFailure := by
            ring
      _ ≤ μ.real ((((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) ∩ determinant) := by
        simpa only [compl_compl] using h
  calc
    1 - (residualFailure + highFailure + complementFailure + determinantFailure) ≤
        μ.real ((((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) ∩ determinant) := hthird
    _ ≤ μ.real (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
        B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
          projectionHighRadius amplitudeRadius residualFloor ∩ raw) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      rintro z ⟨⟨⟨⟨hshell, hraw⟩, hhighTail⟩, hcomplementTail⟩, hdet⟩
      refine ⟨?_, hraw⟩
      refine ⟨?_, hshell⟩
      refine ⟨?_, hdet⟩
      refine ⟨?_, hcomplementTail⟩
      exact ⟨hshell.1, hhighTail⟩
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor ∩ raw) := by
      rfl

end RealTrigPolynomial

end

end MMNNTrain
