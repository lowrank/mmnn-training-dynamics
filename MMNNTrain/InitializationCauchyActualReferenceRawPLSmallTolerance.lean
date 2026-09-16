import MMNNTrain.InitializationCauchyActualReferenceRawPLCalibration

/-!
Qualitative small-tolerance selection for the raw Cauchy PL scalar budgets.
-/

namespace MMNNTrain

open Filter Metric Topology

noncomputable section

namespace RealTrigPolynomial

/-- A positive raw determinant baseline admits a positive Cauchy tolerance
that makes both raw-PL scalar budgets strict at reference tolerance zero. -/
theorem exists_pos_directTaylorActualReferenceRawPL_budgets
    (target : RealTrigPolynomial) (n r : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ tolerance : ℝ, 0 < tolerance ∧
      target.directTaylorActualReferenceDeterminantLoss n r tolerance 0 < d ∧
      (2 * tolerance + tolerance ^ 2) *
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) <
        target.directTaylorActualReferenceDeterminantThreshold n r d tolerance 0 := by
  let loss := fun tolerance : ℝ ↦
    target.directTaylorActualReferenceDeterminantLoss n r tolerance 0
  let denominator := fun tolerance : ℝ ↦
    (1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
      max 1 target.centeredTargetL2Energy
  let budget := fun tolerance : ℝ ↦
    (2 * tolerance + tolerance ^ 2) * denominator tolerance
  let threshold := fun tolerance : ℝ ↦
    target.directTaylorActualReferenceDeterminantThreshold n r d tolerance 0
  have hloss_continuous : Continuous loss := by
    dsimp only [loss, directTaylorActualReferenceDeterminantLoss,
      directTaylorActualCovarianceEntryError]
    fun_prop
  have hdenominator_continuous : Continuous denominator := by
    dsimp only [denominator]
    fun_prop
  have hbudget_continuous : Continuous budget := by
    dsimp only [budget]
    fun_prop
  have hthreshold_continuous : Continuous threshold := by
    have hrewrite : threshold = fun tolerance ↦ d - loss tolerance := by
      funext tolerance
      dsimp only [threshold, loss]
      rw [target.directTaylorActualReferenceDeterminantThreshold_eq_sub_loss]
    rw [hrewrite]
    fun_prop
  have hloss_zero : loss 0 = 0 := by
    dsimp only [loss, directTaylorActualReferenceDeterminantLoss,
      directTaylorActualCovarianceEntryError]
    ring
  have hthreshold_zero : threshold 0 = d := by
    rw [show threshold 0 = d - loss 0 by
      dsimp only [threshold, loss]
      rw [target.directTaylorActualReferenceDeterminantThreshold_eq_sub_loss], hloss_zero]
    ring
  have hloss_event : ∀ᶠ tolerance in 𝓝 0, loss tolerance < d := by
    have hloss_zero_lt : loss 0 < d := by
      rw [hloss_zero]
      exact hd
    simpa only [hloss_zero] using
      hloss_continuous.continuousAt.eventually (Iio_mem_nhds hloss_zero_lt)
  have hgap_event : ∀ᶠ tolerance in 𝓝 0, 0 < threshold tolerance - budget tolerance := by
    have hgap_continuous : Continuous fun tolerance ↦ threshold tolerance - budget tolerance :=
      hthreshold_continuous.sub hbudget_continuous
    have hgap_zero : 0 < threshold 0 - budget 0 := by
      rw [hthreshold_zero]
      dsimp only [budget, denominator]
      nlinarith
    simpa only using
      hgap_continuous.continuousAt.eventually (Ioi_mem_nhds hgap_zero)
  rcases Metric.mem_nhds_iff.1 (hloss_event.and hgap_event) with
    ⟨radius, hradius, hball⟩
  refine ⟨radius / 2, div_pos hradius (by norm_num), ?_, ?_⟩
  · have hhalf : radius / 2 ∈ Metric.ball (0 : ℝ) radius := by
      change ‖radius / 2 - 0‖ < radius
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos (div_pos hradius (by norm_num))]
      linarith
    have hgood := hball hhalf
    exact hgood.1
  · have hhalf : radius / 2 ∈ Metric.ball (0 : ℝ) radius := by
      change ‖radius / 2 - 0‖ < radius
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos (div_pos hradius (by norm_num))]
      linarith
    have hgood := hball hhalf
    change budget (radius / 2) < threshold (radius / 2)
    exact sub_pos.mp hgood.2

end RealTrigPolynomial

end

end MMNNTrain
