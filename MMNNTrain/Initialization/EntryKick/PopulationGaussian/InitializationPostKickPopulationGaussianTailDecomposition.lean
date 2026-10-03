import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianMomentBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact local-window and Gaussian-tail decomposition

The endpoints of `[-U,U]` are null for Lebesgue measure, so the closed local
window and the two-sided tail split every integrable scalar function exactly.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

theorem gaussianTwoSidedTailSet_eq_compl_Ioo
    {U : ℝ} (hU : 0 ≤ U) :
    gaussianTwoSidedTailSet U = (Ioo (-U) U)ᶜ := by
  ext u
  simp only [gaussianTwoSidedTailSet, mem_setOf_eq, mem_compl_iff, mem_Ioo,
    not_and_or]
  constructor
  · intro hu
    rcases le_total 0 u with hu0 | hu0
    · right
      rw [abs_of_nonneg hu0] at hu
      exact not_lt.mpr hu
    · left
      rw [abs_of_nonpos hu0] at hu
      linarith
  · intro hu
    rcases hu with hu | hu
    · have hu0 : u ≤ 0 := by linarith
      rw [abs_of_nonpos hu0]
      linarith
    · have hu0 : 0 ≤ u := by linarith
      rw [abs_of_nonneg hu0]
      exact le_of_not_gt hu

/-- Exact decomposition into the closed local window and the two-sided
Gaussian tail set. -/
theorem integral_Icc_add_gaussianTwoSidedTailSet
    (f : ℝ → ℝ) {U : ℝ} (hU : 0 ≤ U) (hf : Integrable f) :
    (∫ u in Icc (-U) U, f u) +
        ∫ u in gaussianTwoSidedTailSet U, f u =
      ∫ u : ℝ, f u := by
  rw [integral_Icc_eq_integral_Ioo,
    gaussianTwoSidedTailSet_eq_compl_Ioo hU]
  exact integral_add_compl measurableSet_Ioo hf

/-- Rearranged form used when subtracting the exact tangent normalization. -/
theorem integral_sub_integral_Icc_eq_gaussianTwoSidedTailSet
    (f : ℝ → ℝ) {U : ℝ} (hU : 0 ≤ U) (hf : Integrable f) :
    (∫ u : ℝ, f u) - ∫ u in Icc (-U) U, f u =
      ∫ u in gaussianTwoSidedTailSet U, f u := by
  linarith [integral_Icc_add_gaussianTwoSidedTailSet f hU hf]

end

end MMNNTrain
