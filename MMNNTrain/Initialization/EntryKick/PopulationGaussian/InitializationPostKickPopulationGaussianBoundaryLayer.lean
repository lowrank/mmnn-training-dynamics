import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceParametrix
import Mathlib.MeasureTheory.Measure.Real

/-!
# Boundary layer estimates for the population parametrix

The local Gaussian inverse is used only away from the two endpoints of the
physical source interval.  This file records the literal two-sided boundary
layer and the small-measure estimate used to convert a pointwise bound there
into an `L²` error.  The width convention is chosen so that a layer of depth
`d` has normalized mass at most `d`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The two endpoint layers of depth `d` in the physical source interval. -/
def postKickPopulationBoundaryLayer (d : ℝ) : Set ℝ :=
  Icc (-1 : ℝ) (-1 + d) ∪ Icc (1 - d) 1

theorem measurableSet_postKickPopulationBoundaryLayer (d : ℝ) :
    MeasurableSet (postKickPopulationBoundaryLayer d) := by
  exact measurableSet_Icc.union measurableSet_Icc

/-- A boundary layer of depth `d ∈ [0,2]` has normalized source mass at
most `d`.  Overlap can only make the union smaller. -/
theorem normalizedIntervalMeasure_real_boundaryLayer_le
    {d : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    normalizedIntervalMeasure.real (postKickPopulationBoundaryLayer d) ≤ d := by
  have hleft : Icc (-1 : ℝ) (-1 + d) ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.trans (by linarith)⟩
  have hright : Icc (1 - d : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨(by linarith [hx.1]), hx.2⟩
  have hfinite : normalizedIntervalMeasure (postKickPopulationBoundaryLayer d) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (by simp [normalizedIntervalMeasure_univ])
      (measure_mono (subset_univ _))
  have hunion := measure_union_le (μ := normalizedIntervalMeasure)
    (Icc (-1 : ℝ) (-1 + d)) (Icc (1 - d : ℝ) 1)
  have hleftMeasure :
      normalizedIntervalMeasure (Icc (-1 : ℝ) (-1 + d)) = ENNReal.ofReal (d / 2) := by
    rw [normalizedIntervalMeasure, Measure.smul_apply]
    · rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hleft,
        Real.volume_Icc]
      simp only [ENNReal.smul_def, one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
      rw [show (-1 + d) - (-1 : ℝ) = d by ring]
      change (2 : ENNReal)⁻¹ * ENNReal.ofReal d = ENNReal.ofReal (d / 2)
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_eq_mul_inv]
      simp only [ENNReal.ofReal_ofNat]
      ac_rfl
  have hrightMeasure :
      normalizedIntervalMeasure (Icc (1 - d : ℝ) 1) = ENNReal.ofReal (d / 2) := by
    rw [normalizedIntervalMeasure, Measure.smul_apply]
    · rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hright,
        Real.volume_Icc]
      simp only [ENNReal.smul_def, one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
      rw [show (1 : ℝ) - (1 - d) = d by ring]
      change (2 : ENNReal)⁻¹ * ENNReal.ofReal d = ENNReal.ofReal (d / 2)
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_eq_mul_inv]
      simp only [ENNReal.ofReal_ofNat]
      ac_rfl
  rw [hleftMeasure, hrightMeasure] at hunion
  simp only [postKickPopulationBoundaryLayer] at hfinite ⊢
  rw [Measure.real]
  calc
    (normalizedIntervalMeasure
        (Icc (-1 : ℝ) (-1 + d) ∪ Icc (1 - d) 1)).toReal ≤
        (ENNReal.ofReal (d / 2) + ENNReal.ofReal (d / 2)).toReal :=
      ENNReal.toReal_mono (by simp) hunion
    _ = d := by
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ d / 2)
          (by linarith : 0 ≤ d / 2),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ d / 2 + d / 2)]
      ring

/-- A function bounded by `C` on the boundary layer contributes at most
`C² d` to its restricted normalized `L²` mass. -/
theorem integral_sq_restrict_boundaryLayer_le
    {d C : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hfmeas : AEStronglyMeasurable f
      (normalizedIntervalMeasure.restrict (postKickPopulationBoundaryLayer d)))
    (hf : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict
      (postKickPopulationBoundaryLayer d)), |f x| ≤ C) :
    ∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict
        (postKickPopulationBoundaryLayer d)) ≤ C ^ 2 * d := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  calc
    ∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict
        (postKickPopulationBoundaryLayer d)) ≤
        ∫ _x, C ^ 2 ∂(normalizedIntervalMeasure.restrict
          (postKickPopulationBoundaryLayer d)) := by
      apply integral_mono_ae
      · exact Integrable.of_bound (hfmeas.pow 2) (C ^ 2) (by
          filter_upwards [hf] with x hx
          rw [Real.norm_eq_abs, abs_sq]
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).2 hx)
      · exact integrable_const _
      · filter_upwards [hf] with x hx
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).2 hx
    _ = C ^ 2 * normalizedIntervalMeasure.real
        (postKickPopulationBoundaryLayer d) := by
      rw [integral_const, measureReal_restrict_apply_univ]
      simp only [smul_eq_mul, mul_comm]
    _ ≤ C ^ 2 * d := by
      gcongr
      exact normalizedIntervalMeasure_real_boundaryLayer_le hd hd2

end

end MMNNTrain
