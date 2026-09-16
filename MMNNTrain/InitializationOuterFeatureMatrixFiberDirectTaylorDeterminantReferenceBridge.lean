import MMNNTrain.InitializationDirectTaylorRawDeterminantEntrywiseTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorRandomMeanReferenceBridge

/-!
The determinant and residual-shell ledger for the literal direct-Taylor
random-mean reference tail.  The mean-reference tail is an explicit analytic
input supplied by the preceding module; this file adds only finite bookkeeping.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The mapped raw determinant failure is controlled by the global literal
reference tail, including the explicit random-mean reference-tail charge. -/
theorem measureReal_map_directTaylorCompressionTargetGramDetLowerEvent_compl_le_referenceTail
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (W H epsilon eta : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) {d : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hepsilon : 0 ≤ epsilon) (hdet : d ≤ reference.det) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (target.directTaylorCompressionTargetGramDetLowerEvent M
        (d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
          (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
          |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta))))ᶜ ≤
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
          (directTaylorEnvironmentSummandCap n r W H M
            target.centeredTargetL2BasisNormCap) epsilon +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
            target n r M W eta reference) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let E : Set (NonAmplitudeEnvironment n r) :=
    target.directTaylorCompressionTargetGramDetLowerEvent M
      (d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
        (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
        |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta)))
  have hX : Measurable X := by
    unfold X nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact measurableSet_directTaylorCompressionTargetGramDetLowerEvent target M _
  have hsubset : (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
      (d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
        (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
        |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta))))ᶜ ⊆
      initializationDirectTaylorCompressionTargetGramReferenceTailEvent
        target n r M reference (epsilon + eta) := by
    intro z hz
    by_contra htail
    apply hz
    change nonAmplitudeEnvironmentTuple n r z ∈
      target.directTaylorCompressionTargetGramDetLowerEvent M
        (d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
          (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
          |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta)))
    apply target.mem_directTaylorCompressionTargetGramDetLowerEvent_of_not_mem_entrywiseDeviation
      M reference hdet
    rw [not_mem_finiteTwoGramEntryDeviationBadEvent_iff]
    simpa only [initializationDirectTaylorCompressionTargetGramReferenceTailEvent,
      finiteTwoEntryBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] using htail
  change (μ.map X).real Eᶜ ≤ _
  rw [show (μ.map X).real Eᶜ = μ.real (X ⁻¹' Eᶜ) by
    change (μ.map X Eᶜ).toReal = (μ (X ⁻¹' Eᶜ)).toReal
    rw [Measure.map_apply hX hE.compl]]
  change μ.real (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
    (d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
      (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
      |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta))))ᶜ ≤ _
  calc
    μ.real (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
        (d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
          (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
          |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta))))ᶜ ≤
        μ.real (initializationDirectTaylorCompressionTargetGramReferenceTailEvent
          target n r M reference (epsilon + eta)) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ _ := by
      simpa only [μ] using
        measureReal_initializationDirectTaylorCompressionTargetGramReferenceTail_le
          target reference hW hH hepsilon

/-- The existing residual-shell ledger consumes the literal reference tail;
the only unproved analytic charge is the supplied truncated-mean reference tail. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_referenceTail
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) {d epsilon eta shellLower : ℝ}
    (hshell : shellLower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor))
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hepsilon : 0 ≤ epsilon) (hdet : d ≤ reference.det) :
    shellLower -
        (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
          (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (∑ _i : Fin r, ∑ _j : Fin n,
            2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
            (directTaylorEnvironmentSummandCap n r W H
              (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)
              target.centeredTargetL2BasisNormCap) epsilon +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
              target n r (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) W eta
                reference)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)
            (d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
              (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
              |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta)))) := by
  apply target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower
    B A W H delta tau highRadius amplitudeRadius residualFloor _ _ hshell
  exact target.measureReal_map_directTaylorCompressionTargetGramDetLowerEvent_compl_le_referenceTail
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) W H epsilon eta reference
      hW hH hepsilon hdet

end RealTrigPolynomial

end

end MMNNTrain
