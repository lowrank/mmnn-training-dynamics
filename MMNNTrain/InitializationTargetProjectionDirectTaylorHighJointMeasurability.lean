import MMNNTrain.InitializationTargetProjectionDirectTaylorHighJointProbability

/-!
The target-Gram determinant event is Borel once its four finite matrix
entries are measurable.  This isolates the exact measurability part of the
remaining analytic target-Gram tail, without making a spectral-selector claim.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Measurability of the four finite high target-Gram entries gives
measurability of their determinant. -/
theorem measurable_directTaylorHighTargetGram_det_of_measurable_entries
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau : ℝ)
    (hentry : ∀ i j : Fin 2, Measurable (fun e : NonAmplitudeEnvironment n r =>
      target.directTaylorHighTargetGram e M tau i j)) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorHighTargetGram e M tau).det) := by
  rw [show (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorHighTargetGram e M tau).det) =
      fun e => target.directTaylorHighTargetGram e M tau 0 0 *
        target.directTaylorHighTargetGram e M tau 1 1 -
          target.directTaylorHighTargetGram e M tau 0 1 *
            target.directTaylorHighTargetGram e M tau 1 0 by
    ext e
    exact Matrix.det_fin_two _]
  apply Measurable.sub
  · exact (hentry 0 0).mul (hentry 1 1)
  · exact (hentry 0 1).mul (hentry 1 0)

/-- A measurable target-Gram determinant makes its lower-threshold event
measurable. -/
theorem measurableSet_directTaylorHighTargetGramDetLowerEvent_of_measurable_det
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau d : ℝ)
    (hdet : Measurable (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorHighTargetGram e M tau).det)) :
    MeasurableSet
      (target.directTaylorHighTargetGramDetLowerEvent (n := n) (r := r) M tau d) := by
  change MeasurableSet ((fun e : NonAmplitudeEnvironment n r =>
    (target.directTaylorHighTargetGram e M tau).det) ⁻¹' Ici d)
  exact hdet measurableSet_Ici

/-- The initialized lift of a measurable target-Gram determinant event is
measurable in the complete initialization coordinates. -/
theorem measurableSet_initializationDirectTaylorHighTargetGramDetLowerEvent_of_measurable_det
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau d : ℝ)
    (hdet : Measurable (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorHighTargetGram e M tau).det)) :
    MeasurableSet
      (target.initializationDirectTaylorHighTargetGramDetLowerEvent (n := n) (r := r) M tau d) := by
  unfold initializationDirectTaylorHighTargetGramDetLowerEvent
  apply MeasurableSet.preimage
  · exact target.measurableSet_directTaylorHighTargetGramDetLowerEvent_of_measurable_det
      (n := n) (r := r) M tau d hdet
  · unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)

end RealTrigPolynomial

end

end MMNNTrain
