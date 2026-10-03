import Mathlib.MeasureTheory.Measure.Real

/-!
Conversion from a finite real-valued probability lower bound to its native
extended-nonnegative-real measure form.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A real lower bound of the form `1 - c ≤ μ.real s` converts directly to
`1 - ofReal c ≤ μ s` for a finite measure, including the vacuous case
`c ≥ 1`. -/
theorem one_sub_ofReal_le_measure_of_one_sub_le_measureReal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (h : 1 - c ≤ μ.real s) :
    1 - ENNReal.ofReal c ≤ μ s := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hc]
  calc
    ENNReal.ofReal (1 - c) ≤ ENNReal.ofReal (μ.real s) := ENNReal.ofReal_le_ofReal h
    _ = μ s := MeasureTheory.ofReal_measureReal

end

end MMNNTrain
