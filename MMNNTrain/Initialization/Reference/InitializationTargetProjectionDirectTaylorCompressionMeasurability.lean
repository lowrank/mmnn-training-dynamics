import MMNNTrain.Model.Target.TargetDirectTaylorCompressionGram

/-!
The finite raw direct-Taylor target-Gram determinant event.  Its Borel
reduction involves only four scalar entries and has no spectral selection.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Environments on which the raw direct-Taylor target Gram has determinant
at least `d`. -/
def directTaylorCompressionTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (d : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | d ≤ (target.directTaylorCompressionTargetGram e M).det}

/-- The complete-initialization lift of the raw determinant event. -/
def initializationDirectTaylorCompressionTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (nonAmplitudeEnvironmentTuple n r) ⁻¹'
    target.directTaylorCompressionTargetGramDetLowerEvent M d

/-- Membership in the initialized raw determinant event is its literal
two-by-two determinant lower bound. -/
theorem mem_initializationDirectTaylorCompressionTargetGramDetLowerEvent_iff
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (d : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M d ↔
      d ≤ (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det :=
  Iff.rfl

/-- The four scalar entries of the finite raw target Gram make its determinant
measurable; no spectral-projector measurability is used. -/
theorem measurable_directTaylorCompressionTargetGram_det_of_measurable_entries
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ)
    (hentry : ∀ i j : Fin 2, Measurable (fun e : NonAmplitudeEnvironment n r =>
      target.directTaylorCompressionTargetGram e M i j)) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorCompressionTargetGram e M).det) := by
  rw [show (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorCompressionTargetGram e M).det) =
      fun e => target.directTaylorCompressionTargetGram e M 0 0 *
        target.directTaylorCompressionTargetGram e M 1 1 -
          target.directTaylorCompressionTargetGram e M 0 1 *
            target.directTaylorCompressionTargetGram e M 1 0 by
    ext e
    exact Matrix.det_fin_two _]
  apply Measurable.sub
  · exact (hentry 0 0).mul (hentry 1 1)
  · exact (hentry 0 1).mul (hentry 1 0)

/-- A measurable raw determinant has a measurable lower-threshold event. -/
theorem measurableSet_directTaylorCompressionTargetGramDetLowerEvent_of_measurable_det
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (d : ℝ)
    (hdet : Measurable (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorCompressionTargetGram e M).det)) :
    MeasurableSet
      (target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r) M d) := by
  change MeasurableSet ((fun e : NonAmplitudeEnvironment n r =>
    (target.directTaylorCompressionTargetGram e M).det) ⁻¹' Ici d)
  exact hdet measurableSet_Ici

/-- The initialized lift of a measurable raw determinant event is measurable
in the complete Gaussian initialization coordinates. -/
theorem measurableSet_initializationDirectTaylorCompressionTargetGramDetLowerEvent_of_measurable_det
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (d : ℝ)
    (hdet : Measurable (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorCompressionTargetGram e M).det)) :
    MeasurableSet
      (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
        M d) := by
  unfold initializationDirectTaylorCompressionTargetGramDetLowerEvent
  apply MeasurableSet.preimage
  · exact target.measurableSet_directTaylorCompressionTargetGramDetLowerEvent_of_measurable_det
      (n := n) (r := r) M d hdet
  · unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)

end RealTrigPolynomial

end

end MMNNTrain
