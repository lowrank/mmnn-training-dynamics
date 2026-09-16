import MMNNTrain.InitializationCauchyActualReferenceRawPLCalibration

/-!
Positive reference-tolerance selection for the raw Cauchy PL scalar budgets.
-/

namespace MMNNTrain

open Filter Metric Topology

noncomputable section

namespace RealTrigPolynomial

/-- Any strict raw-PL scalar budgets at zero reference tolerance persist at a
strictly positive reference tolerance. -/
theorem exists_pos_referenceTolerance_of_directTaylorActualReferenceRawPL_budgets
    (target : RealTrigPolynomial) (n r : ℕ) (d tolerance : ℝ)
    (hloss : target.directTaylorActualReferenceDeterminantLoss n r tolerance 0 < d)
    (hbudget : (2 * tolerance + tolerance ^ 2) *
      ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) <
      target.directTaylorActualReferenceDeterminantThreshold n r d tolerance 0) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      target.directTaylorActualReferenceDeterminantLoss n r tolerance epsilon < d ∧
      (2 * tolerance + tolerance ^ 2) *
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) <
        target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon := by
  let loss := fun epsilon : ℝ ↦
    target.directTaylorActualReferenceDeterminantLoss n r tolerance epsilon
  let threshold := fun epsilon : ℝ ↦
    target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon
  let budget := (2 * tolerance + tolerance ^ 2) *
    ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
      max 1 target.centeredTargetL2Energy)
  have hloss_continuous : Continuous loss := by
    dsimp only [loss, directTaylorActualReferenceDeterminantLoss,
      directTaylorActualCovarianceEntryError]
    fun_prop
  have hthreshold_continuous : Continuous threshold := by
    have hrewrite : threshold = fun epsilon ↦ d - loss epsilon := by
      funext epsilon
      dsimp only [threshold, loss]
      rw [target.directTaylorActualReferenceDeterminantThreshold_eq_sub_loss]
    rw [hrewrite]
    fun_prop
  have hloss_event : ∀ᶠ epsilon in 𝓝 0, loss epsilon < d := by
    simpa only [loss] using
      hloss_continuous.continuousAt.eventually (Iio_mem_nhds hloss)
  have hgap_event : ∀ᶠ epsilon in 𝓝 0, 0 < threshold epsilon - budget := by
    have hgap_continuous : Continuous fun epsilon ↦ threshold epsilon - budget :=
      hthreshold_continuous.sub continuous_const
    have hgap_zero : 0 < threshold 0 - budget := by
      dsimp only [threshold, budget]
      exact sub_pos.mpr hbudget
    simpa only using
      hgap_continuous.continuousAt.eventually (Ioi_mem_nhds hgap_zero)
  rcases Metric.mem_nhds_iff.1 (hloss_event.and hgap_event) with
    ⟨radius, hradius, hball⟩
  have hhalf : radius / 2 ∈ Metric.ball (0 : ℝ) radius := by
    change ‖radius / 2 - 0‖ < radius
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos (div_pos hradius (by norm_num))]
    linarith
  have hgood := hball hhalf
  refine ⟨radius / 2, div_pos hradius (by norm_num), hgood.1, ?_⟩
  change budget < threshold (radius / 2)
  exact sub_pos.mp hgood.2

end RealTrigPolynomial

end

end MMNNTrain
