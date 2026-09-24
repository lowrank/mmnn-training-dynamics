import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Uniform logarithmic threshold for the frozen chord-jet chart

A chart Hilbert norm of order `sqrt (C * log (log n) + 1)` is eventually
smaller than the manuscript's `log n` uniform threshold, including the
factor nine in the chart Sobolev embedding.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- A deterministic threshold that converts chart energy of logarithmic-logarithmic
size into the logarithmic uniform bound. -/
theorem frozenChordJet_uniformLogThreshold_of_log_large
    {C x : ℝ} (hC : 0 ≤ C) (hx : 486 * (C + 1) ≤ x) :
    9 * Real.sqrt (6 * (C * Real.log x + 1)) ≤ x := by
  have hxone : 1 ≤ x := by nlinarith
  have hxnonneg : 0 ≤ x := by linarith
  have hlognonneg : 0 ≤ Real.log x := Real.log_nonneg hxone
  have hlogle : Real.log x ≤ x := Real.log_le_self hxnonneg
  have harg : 0 ≤ 6 * (C * Real.log x + 1) := by positivity
  have hmajor : 6 * (C * Real.log x + 1) ≤ 6 * (C + 1) * x := by
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hlogle)]
  have hsq : 486 * (C + 1) * x ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hxnonneg]
  have hsqrt := Real.sq_sqrt harg
  have hsqrtNonneg := Real.sqrt_nonneg (6 * (C * Real.log x + 1))
  nlinarith

/-- For every fixed chart-energy constant, the eventual `log n` threshold
dominates the ninefold Sobolev bound at `log (log n)` energy. -/
theorem eventually_frozenChordJet_uniformLogThreshold (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      9 * Real.sqrt (6 * (C * Real.log (Real.log (n : ℝ)) + 1)) ≤
        Real.log (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (486 * (C + 1)))]
    with n hn
  exact frozenChordJet_uniformLogThreshold_of_log_large hC hn

#print axioms eventually_frozenChordJet_uniformLogThreshold

end

end MMNNTrain
