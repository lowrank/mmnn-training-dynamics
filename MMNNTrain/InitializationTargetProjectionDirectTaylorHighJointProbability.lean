import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability
import MMNNTrain.TargetHighGramCoordinates

/-!
The projected-high shell and the target-Gram determinant have different random
sources.  This file charges the determinant environment failure exactly once
when they are intersected, leaving its analytic lower-tail estimate explicit.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Environments on which the direct-Taylor high target Gram has determinant
at least `d`. -/
def directTaylorHighTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau d : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | d ≤ (target.directTaylorHighTargetGram e M tau).det}

/-- The initialized lift of the environment-only high target-Gram event. -/
def initializationDirectTaylorHighTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (nonAmplitudeEnvironmentTuple n r) ⁻¹'
    target.directTaylorHighTargetGramDetLowerEvent M tau d

/-- Membership in the initialized determinant event is exactly the literal
two-by-two high target-Gram lower bound. -/
theorem mem_initializationDirectTaylorHighTargetGramDetLowerEvent_iff
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau d : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ target.initializationDirectTaylorHighTargetGramDetLowerEvent M tau d ↔
      d ≤ (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M tau).det :=
  Iff.rfl

/-- A projected-high shell lower bound and a determinant-event environment
tail give a lower bound for their joint good event. -/
theorem fullEntryDirectTaylorHighShell_inter_targetGramDet_measure_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor d gramTail : ℝ)
    (hdetMeasurable : MeasurableSet
      (target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d))
    {shellLower : ℝ}
    (hshell : shellLower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor))
    (hdetTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d)ᶜ).toReal ≤
        gramTail) :
    shellLower - gramTail ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d) := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let E := target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d
  have hX : Measurable X := by
    unfold X nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have htail : mu.real (X ⁻¹' E)ᶜ ≤ gramTail := by
    change (mu ((X ⁻¹' E)ᶜ)).toReal ≤ gramTail
    rw [← Set.preimage_compl,
      ← Measure.map_apply hX (by simpa only [E] using hdetMeasurable.compl)]
    simpa only [mu, X, E] using hdetTail
  have hinter := measureReal_inter_compl_lower_of_measure_le mu
    (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor)
    (X ⁻¹' E)ᶜ
    (by simpa only [mu] using hshell) htail
  simpa only [mu, X, E, initializationDirectTaylorHighTargetGramDetLowerEvent, compl_compl]
    using hinter

/-- The concrete trigonometric lower-residual ledger, the amplitude-energy
tail, and the remaining target-Gram tail give their exact joint probability. -/
theorem fullEntryDirectTaylorHighShell_inter_targetGramDet_measure_lower_of_trigonometricFive
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H rowDetThreshold delta tau amplitudeCap residualFloor sigma d gramTail : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hdetMeasurable : MeasurableSet
      (target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d))
    (hdetTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d)ᶜ).toReal ≤
        gramTail) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) + gramTail) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
          target.initializationDirectTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d) := by
  let rowFailure : ℝ :=
    (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal)
  let amplitudeTail : ℝ :=
    ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))
  have hshell : 1 - (rowFailure + amplitudeTail) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
    simpa only [rowFailure, amplitudeTail] using
      target.fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveRowGram
        B A W H rowDetThreshold delta tau amplitudeCap residualFloor sigma
        hB hA hW hH hn hdelta htau hsigma hsigma_lower hamplitudeCap
  calc
    1 - (rowFailure + amplitudeTail + gramTail) =
        (1 - (rowFailure + amplitudeTail)) - gramTail := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
            ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
            (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
            target.initializationDirectTaylorHighTargetGramDetLowerEvent (n := n) (r := r)
              (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d) :=
      target.fullEntryDirectTaylorHighShell_inter_targetGramDet_measure_lower
        B A W H delta tau
        ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
        (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor d gramTail
        hdetMeasurable hshell hdetTail
    _ = _ := by rfl

end RealTrigPolynomial

end

end MMNNTrain
