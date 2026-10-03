import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceRescaling

/-!
# Interior windows for the rescaled population Gaussian action

This module isolates the elementary geometry behind the interior part of the
population parametrix.  If `x` lies at least `U / scale` from both endpoints
of `[-1,1]`, then the rescaled source interval contains `[-U,U]`.  The exact
interval integral consequently splits into the central window and its two
boundary tails.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The left endpoint of the rescaled source interval precedes its right
endpoint whenever the scale is positive. -/
theorem postKick_rescaledSourceInterval_order
    (x scale : ℝ) (hscale : 0 < scale) :
    scale * (-1 - x) ≤ scale * (1 - x) := by
  nlinarith

/-- An interior point with endpoint clearance `U / scale` sees the whole
rescaled local window `[-U,U]`. -/
theorem Icc_neg_subset_postKick_rescaledSourceInterval
    (x scale U : ℝ) (hscale : 0 < scale) (_hU : 0 ≤ U)
    (_hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1)
    (hright : U / scale ≤ 1 - x) :
    Icc (-U) U ⊆ Icc (scale * (-1 - x)) (scale * (1 - x)) := by
  have hscale_ne : scale ≠ 0 := ne_of_gt hscale
  have hleft' : U ≤ scale * (x + 1) := by
    apply (div_le_iff₀ hscale).mp at hleft
    nlinarith
  have hright' : U ≤ scale * (1 - x) := by
    apply (div_le_iff₀ hscale).mp at hright
    nlinarith
  intro u hu
  constructor <;> nlinarith [hu.1, hu.2, hscale_ne]

/-- The same interior-window inclusion stated for the orientation-insensitive
interval used by interval integration. -/
theorem Icc_neg_subset_postKick_rescaledSource_uIcc
    (x scale U : ℝ) (hscale : 0 < scale) (hU : 0 ≤ U)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1)
    (hright : U / scale ≤ 1 - x) :
    Icc (-U) U ⊆ uIcc (scale * (-1 - x)) (scale * (1 - x)) := by
  intro u hu
  exact Icc_subset_uIcc
    (Icc_neg_subset_postKick_rescaledSourceInterval
      x scale U hscale hU hx hleft hright hu)

/-- Exact decomposition of a rescaled source integral into its central local
window and the two boundary tails. -/
theorem intervalIntegral_postKick_rescaledSource_eq_window_add_tails
    (f : ℝ → ℝ) (x scale U : ℝ)
    (hleft : IntervalIntegrable f volume (scale * (-1 - x)) (-U))
    (hwindow : IntervalIntegrable f volume (-U) U)
    (hright : IntervalIntegrable f volume U (scale * (1 - x))) :
    (∫ u in scale * (-1 - x)..scale * (1 - x), f u) =
      (∫ u in (-U)..U, f u) +
        ((∫ u in scale * (-1 - x)..(-U), f u) +
          ∫ u in U..scale * (1 - x), f u) := by
  have hleftWindow :
      IntervalIntegrable f volume (scale * (-1 - x)) U :=
    hleft.trans hwindow
  calc
    (∫ u in scale * (-1 - x)..scale * (1 - x), f u) =
        (∫ u in scale * (-1 - x)..U, f u) +
          ∫ u in U..scale * (1 - x), f u :=
      (intervalIntegral.integral_add_adjacent_intervals hleftWindow hright).symm
    _ = ((∫ u in scale * (-1 - x)..(-U), f u) +
          ∫ u in (-U)..U, f u) +
          ∫ u in U..scale * (1 - x), f u := by
      rw [intervalIntegral.integral_add_adjacent_intervals hleft hwindow]
    _ = (∫ u in (-U)..U, f u) +
        ((∫ u in scale * (-1 - x)..(-U), f u) +
          ∫ u in U..scale * (1 - x), f u) := by
      ring

/-- The population Gaussian action written as its local `[-U,U]` contribution
plus the two exact source-boundary tails. -/
theorem postKickPopulationGaussianCovarianceAction_rescale_window_add_tails
    {r : ℕ} (Theta : ℝ → Fin r → ℝ) (h : ℝ → ℝ)
    (x scale U : ℝ) (hscale : 0 < scale)
    (hleft : IntervalIntegrable
      (fun u ↦ postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
        h (x + u / scale)) volume (scale * (-1 - x)) (-U))
    (hwindow : IntervalIntegrable
      (fun u ↦ postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
        h (x + u / scale)) volume (-U) U)
    (hright : IntervalIntegrable
      (fun u ↦ postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
        h (x + u / scale)) volume U (scale * (1 - x))) :
    postKickPopulationGaussianCovarianceAction r Theta h x =
      (1 / (2 * scale) : ℝ) *
        ((∫ u in (-U)..U,
            postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
              h (x + u / scale)) +
          ((∫ u in scale * (-1 - x)..(-U),
              postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
                h (x + u / scale)) +
            ∫ u in U..scale * (1 - x),
              postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
                h (x + u / scale))) := by
  rw [postKickPopulationGaussianCovarianceAction_rescale Theta h x scale hscale]
  rw [intervalIntegral_postKick_rescaledSource_eq_window_add_tails
    _ x scale U hleft hwindow hright]

end

end MMNNTrain
