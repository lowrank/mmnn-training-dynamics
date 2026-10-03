import MMNNTrain.Model.Target.TargetRegularity

/-!
Finite coefficient control of the normalized population norm of a fixed
trigonometric target.  This is a deterministic companion to the exact
single-mode energy facts; it does not assert target normalization.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The squared normalized population norm of a fixed target is bounded by
the square of its coefficient `ℓ¹` norm. -/
theorem populationNormSq_eval_le_coefficient_sum_sq (target : RealTrigPolynomial) :
    populationNormSq target.eval ≤
      ((∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖) ^ 2 := by
  let B : ℝ := (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hpoint (x : ℝ) : target.eval x ^ 2 ≤ B ^ 2 := by
    apply (sq_le_sq (a := target.eval x) (b := B)).mpr
    rw [abs_of_nonneg hB]
    change |target.eval x| ≤ (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖
    simpa only [Real.norm_eq_abs] using target.norm_eval_le_coefficient_sum x
  have hintegral :
      (∫ x, target.eval x ^ 2 ∂normalizedIntervalMeasure) ≤
        ∫ _x, B ^ 2 ∂normalizedIntervalMeasure := by
    apply integral_mono
    · exact target.integrable_eval_sq_normalizedIntervalMeasure
    · exact @integrable_const ℝ ℝ _ normalizedIntervalMeasure _ ⟨by
        rw [normalizedIntervalMeasure_univ]
        norm_num⟩ (B ^ 2)
    · exact hpoint
  have hconst : (∫ _x, B ^ 2 ∂normalizedIntervalMeasure) = B ^ 2 := by
    rw [integral_const]
    rw [show normalizedIntervalMeasure.real Set.univ = 1 by
      rw [Measure.real, normalizedIntervalMeasure_univ]
      norm_num]
    ring
  unfold populationNormSq
  rw [show (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ = B by rfl]
  exact hintegral.trans_eq hconst

end RealTrigPolynomial

end

end MMNNTrain
