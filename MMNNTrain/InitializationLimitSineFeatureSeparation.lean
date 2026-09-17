import Mathlib.Analysis.Real.Pi.Bounds

/-!
The elementary separation input for the limiting Gaussian-kernel argument.

The interior source frequency `1 / 2` already separates points of the
training interval through the sine feature, and its source derivative never
vanishes there.  This is the concrete first step in the manuscript's
injectivity proof for the limiting feature map.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- After scaling by the interior frequency `1 / 2`, the training interval
lies in the strict-monotonicity interval of sine. -/
theorem sin_half_mem_strictMonoInterval {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    x / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor <;> nlinarith [Real.pi_gt_three, hx.1, hx.2]

/-- The interior sine feature is strictly monotone on the training interval. -/
theorem strictMonoOn_sin_half_unitInterval :
    StrictMonoOn (fun x : ℝ ↦ Real.sin (x / 2)) (Set.Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  exact Real.strictMonoOn_sin (sin_half_mem_strictMonoInterval hx)
    (sin_half_mem_strictMonoInterval hy) (by linarith)

/-- The interior sine feature separates all distinct source points in the
training interval. -/
theorem sin_half_ne_of_ne_of_mem_unitInterval {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hxy : x ≠ y) :
    Real.sin (x / 2) ≠ Real.sin (y / 2) := by
  intro hsin
  apply hxy
  exact strictMonoOn_sin_half_unitInterval.injOn hx hy hsin

/-- The source derivative of the interior sine feature has a positive cosine
factor throughout the training interval. -/
theorem cos_half_pos_of_mem_unitInterval {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < Real.cos (x / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_gt_three, hx.1, hx.2]

/-- The separating interior feature has a nonzero source derivative at every
point of the training interval. -/
theorem hasDerivAt_sin_half (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (y / 2)) (Real.cos (x / 2) / 2) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).div_const 2
  simpa [div_eq_mul_inv, mul_comm] using hinner.sin

end

end MMNNTrain
