import MMNNTrain.InitializationDirectTaylorHighRawDeterminant
import MMNNTrain.InitializationDirectTaylorRawJointProbability
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighJointProbability

/-!
A lower-tail estimate for the high direct-Taylor target Gram also controls
the raw determinant event used by the raw hitting route.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The high determinant event is contained in the corresponding raw determinant event. -/
theorem
    directTaylorHighTargetGramDetLowerEvent_subset_directTaylorCompressionTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau d : ℝ) :
    target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r) M tau d ⊆
      target.directTaylorCompressionTargetGramDetLowerEvent M d := by
  intro e he
  exact target.directTaylorCompressionTargetGram_det_lower_of_directTaylorHighTargetGram
    e M tau d he

/-- A high determinant-event failure bound also bounds the raw-event failure. -/
theorem measure_rawTargetGramDetLowerEvent_compl_toReal_le_of_high
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau d gramTail : ℝ)
    (hhigh :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r) M tau d)ᶜ).toReal ≤
        gramTail) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
      (target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r) M d)ᶜ).toReal ≤
      gramTail := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let high := target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r) M tau d
  let raw := target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r) M d
  have hsubset : high ⊆ raw :=
    directTaylorHighTargetGramDetLowerEvent_subset_directTaylorCompressionTargetGramDetLowerEvent
      target M tau d
  have hcompl : rawᶜ ⊆ highᶜ := by
    intro e he hhigh
    exact he (hsubset hhigh)
  calc
    (mu.map X rawᶜ).toReal ≤ (mu.map X highᶜ).toReal :=
      ENNReal.toReal_mono (by finiteness) (measure_mono hcompl)
    _ ≤ gramTail := by simpa only [mu, X, high] using hhigh

/-- The raw shell ledger can consume a high target-Gram lower-tail estimate directly. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_highTargetGramTail
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor d gramTail : ℝ)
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
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d) := by
  apply target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower
    B A W H delta tau highRadius amplitudeRadius residualFloor d gramTail hshell
  exact target.measure_rawTargetGramDetLowerEvent_compl_toReal_le_of_high
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau d gramTail hdetTail

end RealTrigPolynomial

end

end MMNNTrain
