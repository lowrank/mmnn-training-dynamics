import MMNNTrain.InitializationCauchyActualReferenceRawPLCalibration

/-!
Selecting a positive relative-residual tolerance that preserves PL positivity.
-/

namespace MMNNTrain

open Filter Metric Topology

noncomputable section

/-- Every positive normalized coefficient admits a positive relative error
strictly below one for which the corresponding PL rate stays positive. -/
theorem exists_pos_lt_one_relativeError_of_rawPLCoefficient_pos
    (coefficient : ℝ) (hcoefficient : 0 < coefficient) :
    ∃ relativeError : ℝ, 0 < relativeError ∧ relativeError < 1 ∧
      0 < coefficient * (1 - relativeError) ^ 2 - 2 * relativeError := by
  let gap := fun relativeError : ℝ ↦
    coefficient * (1 - relativeError) ^ 2 - 2 * relativeError
  have hgap_continuous : Continuous gap := by
    dsimp only [gap]
    fun_prop
  have hgap_zero_eq : gap 0 = coefficient := by
    dsimp only [gap]
    ring
  have hgap_zero : 0 < gap 0 := by
    rw [hgap_zero_eq]
    exact hcoefficient
  have hgap_event : ∀ᶠ relativeError in 𝓝 0, 0 < gap relativeError := by
    simpa only using
      hgap_continuous.continuousAt.eventually (Ioi_mem_nhds hgap_zero)
  rcases Metric.mem_nhds_iff.1 hgap_event with ⟨radius, hradius, hball⟩
  let relativeError : ℝ := min (radius / 2) (1 / 2)
  have hhalf_pos : 0 < radius / 2 := div_pos hradius (by norm_num)
  have hrelative_pos : 0 < relativeError := by
    dsimp only [relativeError]
    exact lt_min hhalf_pos (by norm_num)
  have hrelative_lt_radius : relativeError < radius := by
    calc
      relativeError ≤ radius / 2 := min_le_left _ _
      _ < radius := by linarith
  have hrelative_lt_one : relativeError < 1 := by
    calc
      relativeError ≤ 1 / 2 := min_le_right _ _
      _ < 1 := by norm_num
  have hball_relative : relativeError ∈ Metric.ball (0 : ℝ) radius := by
    change ‖relativeError - 0‖ < radius
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hrelative_pos]
    exact hrelative_lt_radius
  exact ⟨relativeError, hrelative_pos, hrelative_lt_one, hball hball_relative⟩

end

end MMNNTrain
