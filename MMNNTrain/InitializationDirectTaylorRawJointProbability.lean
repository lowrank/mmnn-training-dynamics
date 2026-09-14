import MMNNTrain.InitializationDirectTaylorTargetGramMeasurability
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The projected-high residual shell and the raw direct-Taylor determinant event
share an exact finite union-bound probability ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A projected-high shell lower bound and a raw determinant environment tail
give a lower bound for their joint good event. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower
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
        (target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d)ᶜ).toReal ≤
        gramTail) :
    shellLower - gramTail ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d) := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let E := target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d
  have hX : Measurable X := by
    unfold X nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have htail : mu.real (X ⁻¹' E)ᶜ ≤ gramTail := by
    change (mu ((X ⁻¹' E)ᶜ)).toReal ≤ gramTail
    rw [← Set.preimage_compl,
      ← Measure.map_apply hX (by simpa only [E] using
        (measurableSet_directTaylorCompressionTargetGramDetLowerEvent target
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d).compl)]
    simpa only [mu, X, E] using hdetTail
  have hinter := measureReal_inter_compl_lower_of_measure_le mu
    (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor)
    (X ⁻¹' E)ᶜ
    (by simpa only [mu] using hshell) htail
  simpa only [mu, X, E, initializationDirectTaylorCompressionTargetGramDetLowerEvent, compl_compl]
    using hinter

end RealTrigPolynomial

end

end MMNNTrain
