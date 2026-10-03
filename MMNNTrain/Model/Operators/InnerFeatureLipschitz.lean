import MMNNTrain.Model.Network.Architecture
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Deterministic chord control for the fixed inner sine features.  The bounds
are pointwise and make no distributional assertion about the frequencies.
-/

namespace MMNNTrain

noncomputable section

/-- An inner sine feature is Lipschitz in its source variable with constant
the absolute value of its fixed frequency. -/
theorem abs_innerFeature_sub_le {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) (x y : ℝ) :
    |innerFeature fixed j x - innerFeature fixed j y| ≤
      |fixed.innerFrequency j| * |x - y| := by
  unfold innerFeature
  calc
    |Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j) -
        Real.sin (fixed.innerFrequency j * y + fixed.innerPhase j)| ≤
        |(fixed.innerFrequency j * x + fixed.innerPhase j) -
          (fixed.innerFrequency j * y + fixed.innerPhase j)| :=
      Real.abs_sin_sub_sin_le _ _
    _ = |fixed.innerFrequency j| * |x - y| := by
      rw [show (fixed.innerFrequency j * x + fixed.innerPhase j) -
          (fixed.innerFrequency j * y + fixed.innerPhase j) =
          fixed.innerFrequency j * (x - y) by ring, abs_mul]

/-- Unit-bounded inner frequencies give the corresponding unit chord bound. -/
theorem abs_innerFeature_sub_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (j : Fin n) (x y : ℝ)
    (hfrequency : |fixed.innerFrequency j| ≤ 1) :
    |innerFeature fixed j x - innerFeature fixed j y| ≤ |x - y| := by
  calc
    |innerFeature fixed j x - innerFeature fixed j y| ≤
        |fixed.innerFrequency j| * |x - y| := abs_innerFeature_sub_le fixed j x y
    _ ≤ 1 * |x - y| :=
      mul_le_mul_of_nonneg_right hfrequency (abs_nonneg _)
    _ = |x - y| := one_mul _

end

end MMNNTrain
