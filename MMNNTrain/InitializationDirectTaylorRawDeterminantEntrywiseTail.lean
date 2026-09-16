import MMNNTrain.DirectTaylorGramDeterminantStabilityCandidate
import MMNNTrain.FiniteTwoGramEntrywiseUnion
import MMNNTrain.InitializationDirectTaylorRawJointProbability
import MMNNTrain.InitializationDirectTaylorTargetGramMeasurability

/-!
An entrywise route to the raw direct-Taylor target-Gram determinant tail.

This reduces the outstanding lower-tail estimate to four scalar concentration
bounds around a deterministic two-by-two reference matrix.  It does not
provide that reference or any concentration inequality.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Four entrywise bounds around a reference Gram force the corresponding raw
direct-Taylor determinant lower event. -/
theorem mem_directTaylorCompressionTargetGramDetLowerEvent_of_not_mem_entrywiseDeviation
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {d epsilon : ℝ} (hdet : d ≤ A.det) (e : NonAmplitudeEnvironment n r)
    (hgood : e ∉ finiteTwoGramEntryDeviationBadEvent
      (fun e ↦ target.directTaylorCompressionTargetGram e M) A epsilon) :
    e ∈ target.directTaylorCompressionTargetGramDetLowerEvent M
      (d - (|A 0 0| * epsilon + |A 1 1| * epsilon + epsilon * epsilon +
        |A 0 1| * epsilon + |A 1 0| * epsilon + epsilon * epsilon)) := by
  rw [not_mem_finiteTwoGramEntryDeviationBadEvent_iff] at hgood
  unfold directTaylorCompressionTargetGramDetLowerEvent
  exact Matrix.det_lower_of_entrywise_abs_sub_le
    A (target.directTaylorCompressionTargetGram e M) hdet
    (hgood 0 0) (hgood 0 1) (hgood 1 0) (hgood 1 1)

/-- The complement of the raw determinant event is contained in the four-entry
deviation event around the proposed reference matrix. -/
theorem measureReal_directTaylorCompressionTargetGramDetLowerEvent_compl_le_entrywiseDeviation
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {d epsilon : ℝ} (hdet : d ≤ A.det) (μ : Measure (NonAmplitudeEnvironment n r))
    [IsFiniteMeasure μ] :
    μ.real (target.directTaylorCompressionTargetGramDetLowerEvent M
      (d - (|A 0 0| * epsilon + |A 1 1| * epsilon + epsilon * epsilon +
        |A 0 1| * epsilon + |A 1 0| * epsilon + epsilon * epsilon)) )ᶜ ≤
      μ.real (finiteTwoGramEntryDeviationBadEvent
        (fun e ↦ target.directTaylorCompressionTargetGram e M) A epsilon) := by
  apply measureReal_mono
  intro e he
  by_contra hgood
  apply he
  exact target.mem_directTaylorCompressionTargetGramDetLowerEvent_of_not_mem_entrywiseDeviation
    M A hdet e hgood
  exact measure_ne_top _ _

/-- A uniform four-entry tail gives an explicit raw direct-Taylor determinant
lower-tail bound around a deterministic reference matrix. -/
theorem measureReal_directTaylorCompressionTargetGramDetLowerEvent_compl_le_four_mul
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {d epsilon c : ℝ} (hdet : d ≤ A.det) (μ : Measure (NonAmplitudeEnvironment n r))
    [IsFiniteMeasure μ]
    (htail : ∀ i j, μ.real {e | epsilon <
      |target.directTaylorCompressionTargetGram e M i j - A i j|} ≤ c) :
    μ.real (target.directTaylorCompressionTargetGramDetLowerEvent M
      (d - (|A 0 0| * epsilon + |A 1 1| * epsilon + epsilon * epsilon +
        |A 0 1| * epsilon + |A 1 0| * epsilon + epsilon * epsilon)) )ᶜ ≤ 4 * c := by
  calc
    μ.real (target.directTaylorCompressionTargetGramDetLowerEvent M
        (d - (|A 0 0| * epsilon + |A 1 1| * epsilon + epsilon * epsilon +
          |A 0 1| * epsilon + |A 1 0| * epsilon + epsilon * epsilon)) )ᶜ ≤
        μ.real (finiteTwoGramEntryDeviationBadEvent
          (fun e ↦ target.directTaylorCompressionTargetGram e M) A epsilon) :=
      target.measureReal_directTaylorCompressionTargetGramDetLowerEvent_compl_le_entrywiseDeviation
        M A hdet μ
    _ ≤ 4 * c := measureReal_finiteTwoGramEntryDeviationBadEvent_le_four_mul μ
      (fun e ↦ target.directTaylorCompressionTargetGram e M) A epsilon c htail

/-- The preceding raw determinant tail specializes directly to the mapped
non-amplitude environment law of the full initialization. -/
theorem measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_four_mul
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {d epsilon c : ℝ} (hdet : d ≤ A.det)
    (htail : ∀ i j,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        {e | epsilon < |target.directTaylorCompressionTargetGram e M i j - A i j|} ≤ c) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (target.directTaylorCompressionTargetGramDetLowerEvent M
        (d - (|A 0 0| * epsilon + |A 1 1| * epsilon + epsilon * epsilon +
          |A 0 1| * epsilon + |A 1 0| * epsilon + epsilon * epsilon)) )ᶜ ≤ 4 * c := by
  exact target.measureReal_directTaylorCompressionTargetGramDetLowerEvent_compl_le_four_mul
    M A hdet _ htail

/-- The four-entry determinant tail plugs directly into the compiled
projected-high residual-shell ledger. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_entrywiseTail
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) {d epsilon c shellLower : ℝ}
    (hshell : shellLower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor))
    (hreference : d ≤ reference.det)
    (htail : ∀ i j,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        {e | epsilon < |target.directTaylorCompressionTargetGram e
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) i j - reference i j|} ≤ c) :
    shellLower - 4 * c ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)
            (d - (|reference 0 0| * epsilon + |reference 1 1| * epsilon +
              epsilon * epsilon + |reference 0 1| * epsilon + |reference 1 0| * epsilon +
              epsilon * epsilon))) := by
  apply target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower
    B A W H delta tau highRadius amplitudeRadius residualFloor _ (4 * c) hshell
  exact
    measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_four_mul
      target (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) reference hreference htail

end RealTrigPolynomial

end

end MMNNTrain
