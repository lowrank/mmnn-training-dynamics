import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceShell
import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellProbability

/-!
The deterministic-reference direct-Taylor raw determinant ledger joined to the
two strict source-tail complements used by the actual-covariance route.

This wrapper deliberately stops at the raw determinant event.  A raw
determinant lower event is not definitionally the random reference-determinant
event used by the H10 covariance theorem, so the remaining pathwise transfer
is kept as a separate interface rather than silently assumed.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The deterministic-reference raw shell survives both strict source-tail
cuts, with the three displayed probability charges added by finite
intersection-with-a-complement estimates. -/
theorem
    measureReal_directTaylorH10HighShell_inter_rawTargetGramDet_inter_sourceTails_lower_of_truncatedReferenceTail
    {n r N : ℕ} (target : RealTrigPolynomial) (k : Fin n)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation referenceTau W H epsilon : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hreferenceTau : 0 ≤ referenceTau) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    {d : ℝ}
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    (B A shellDelta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    {residualFailure highFailure complementFailure : ℝ}
    (hshell : 1 - residualFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H shellDelta sourceTau
          highRadius amplitudeRadius residualFloor))
    (hhigh :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
          sourceTau highRadius) ≤ highFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
          sourceTau complementRadius) ≤ complementFailure) :
    1 - (residualFailure + highFailure + complementFailure +
      target.directTaylorTruncatedReferenceDeterminantFailure
        n r (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta) N
        profileEpsilon deviation referenceTau W H epsilon) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (((fullEntryDirectTaylorHighResidualShellEvent target B A W H shellDelta sourceTau
            highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
            (directTaylorTruncatedReferenceDeterminantThreshold target n r
              (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta) N d
              profileEpsilon deviation referenceTau W H epsilon)) ∩
          (initializationDirectTaylorH10StrictHighSourceTailEvent n r
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
            sourceTau highRadius)ᶜ) ∩
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
          sourceTau complementRadius)ᶜ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let M : ℕ := fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta
  let raw := target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
    (n := n) (r := r) M
    (directTaylorTruncatedReferenceDeterminantThreshold target n r M N d
      profileEpsilon deviation referenceTau W H epsilon)
  let shell := fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H shellDelta sourceTau
    highRadius amplitudeRadius residualFloor
  let high := initializationDirectTaylorH10StrictHighSourceTailEvent n r M sourceTau highRadius
  let complement := initializationDirectTaylorH10StrictComplementSourceTailEvent
    n r M sourceTau complementRadius
  let determinantFailure := target.directTaylorTruncatedReferenceDeterminantFailure
    n r M N profileEpsilon deviation referenceTau W H epsilon
  have hraw : 1 - residualFailure - determinantFailure ≤ μ.real (shell ∩ raw) := by
    have h := target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_truncatedReferenceTail
      k hn hr hN profileEpsilon deviation referenceTau W H epsilon hprofileEpsilon hdeviation
      hreferenceTau hW hH hepsilon hdeviation_lt_reference hdet B A shellDelta sourceTau
      highRadius amplitudeRadius residualFloor hshell
    dsimp only [μ, M, raw, shell, determinantFailure] at h ⊢
    linarith
  have hfirst : 1 - (residualFailure + determinantFailure + highFailure) ≤
      μ.real ((shell ∩ raw) ∩ highᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ (shell ∩ raw) high
      (a := 1 - residualFailure - determinantFailure) (b := highFailure) hraw
      (by simpa only [μ, high] using hhigh)
    calc
      1 - (residualFailure + determinantFailure + highFailure) =
          (1 - residualFailure - determinantFailure) - highFailure := by ring
      _ ≤ μ.real ((shell ∩ raw) ∩ highᶜ) := h
  have hsecond : 1 - (residualFailure + determinantFailure + highFailure +
      complementFailure) ≤ μ.real (((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ ((shell ∩ raw) ∩ highᶜ)
      complement (a := 1 - (residualFailure + determinantFailure + highFailure))
      (b := complementFailure) hfirst
      (by simpa only [μ, complement] using hcomplement)
    calc
      1 - (residualFailure + determinantFailure + highFailure + complementFailure) =
          (1 - (residualFailure + determinantFailure + highFailure)) - complementFailure := by
            ring
      _ ≤ μ.real (((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) := h
  calc
    1 - (residualFailure + highFailure + complementFailure + determinantFailure) =
        1 - (residualFailure + determinantFailure + highFailure + complementFailure) := by
          ring
    _ ≤ μ.real (((shell ∩ raw) ∩ highᶜ) ∩ complementᶜ) := hsecond
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (((fullEntryDirectTaylorHighResidualShellEvent target B A W H shellDelta sourceTau
            highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
            (directTaylorTruncatedReferenceDeterminantThreshold target n r
              (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta) N d
              profileEpsilon deviation referenceTau W H epsilon)) ∩
          (initializationDirectTaylorH10StrictHighSourceTailEvent n r
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
            sourceTau highRadius)ᶜ) ∩
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
          sourceTau complementRadius)ᶜ) := by
      rfl

end RealTrigPolynomial

end

end MMNNTrain
