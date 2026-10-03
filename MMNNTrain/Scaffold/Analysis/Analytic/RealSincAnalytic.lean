import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Real analyticity of the sinc function

This file records that `Real.sinc` is real analytic, including at its removable singularity at
zero. At zero this follows by identifying `sinc` with the divided slope of `sin`; away from zero it
is the quotient `sin x / x`.
-/

open Filter Set

namespace Real

/-- The real sinc function is analytic at every point. -/
@[fun_prop]
theorem analyticAt_sinc {x : ℝ} : AnalyticAt ℝ sinc x := by
  by_cases hx : x = 0
  · subst x
    rw [sinc_eq_dslope]
    obtain ⟨p, hp⟩ := analyticAt_sin (x := 0)
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · refine (analyticAt_sin.div analyticAt_id hx).congr ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [sinc_of_ne_zero hy]

/-- The real sinc function is analytic on a neighborhood of every set. -/
@[fun_prop]
theorem analyticOnNhd_sinc {s : Set ℝ} : AnalyticOnNhd ℝ sinc s :=
  fun _ _ ↦ analyticAt_sinc

end Real
