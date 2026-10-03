import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Quantitative mesh regularity for the derivative-valued diagonal section of the
compactified inner-kernel chord.

The estimate below is pointwise and only controls variation in the first
source coordinate.  It does not assert a joint two-chord continuity theorem.
-/

namespace MMNNTrain

noncomputable section

/-- Under the unit-frequency event, the derivative-valued diagonal kernel
section is one-Lipschitz in its source coordinate. -/
theorem abs_innerKernelLeftDerivative_sub_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x y z : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelLeftDerivative fixed x z - innerKernelLeftDerivative fixed y z| ≤ |x - y| := by
  have hterm (j : Fin n) :
      |(fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)) *
          innerFeature fixed j z| ≤ |x - y| := by
    have hcos :
        |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j) -
            Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)| ≤
          |fixed.innerFrequency j| * |x - y| := by
      calc
        |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j) -
            Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)| ≤
            |(fixed.innerFrequency j * x + fixed.innerPhase j) -
              (fixed.innerFrequency j * y + fixed.innerPhase j)| :=
          Real.abs_cos_sub_cos_le _ _
        _ = |fixed.innerFrequency j| * |x - y| := by
          rw [show (fixed.innerFrequency j * x + fixed.innerPhase j) -
              (fixed.innerFrequency j * y + fixed.innerPhase j) =
              fixed.innerFrequency j * (x - y) by ring, abs_mul]
    have hfrequencySq : |fixed.innerFrequency j| * |fixed.innerFrequency j| ≤ 1 := by
      nlinarith [hfrequency j, abs_nonneg (fixed.innerFrequency j)]
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    calc
      |fixed.innerFrequency j| *
          |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j) -
            Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)| *
          |innerFeature fixed j z| ≤
          |fixed.innerFrequency j| * (|fixed.innerFrequency j| * |x - y|) *
            |innerFeature fixed j z| := by
        gcongr
      _ ≤ |fixed.innerFrequency j| * (|fixed.innerFrequency j| * |x - y|) * 1 := by
        gcongr
        exact abs_innerFeature_le_one fixed j z
      _ = (|fixed.innerFrequency j| * |fixed.innerFrequency j|) * |x - y| := by ring
      _ ≤ 1 * |x - y| := by gcongr
      _ = |x - y| := one_mul _
  have hsum :
      |∑ j, ((fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)) *
          innerFeature fixed j z)| ≤ (n : ℝ) * |x - y| := by
    calc
      |∑ j, ((fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)) *
          innerFeature fixed j z)| =
          |∑ j, ((fixed.innerFrequency j *
            Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z -
            (fixed.innerFrequency j *
              Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)) * innerFeature fixed j z)| := by
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j, |(fixed.innerFrequency j *
          Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z -
          (fixed.innerFrequency j *
            Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)) * innerFeature fixed j z| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _j : Fin n, |x - y| := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) * |x - y| := by simp [mul_comm]
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold innerKernelLeftDerivative
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  calc
    |1 / (n : ℝ)| *
        |∑ j, ((fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * y + fixed.innerPhase j)) *
          innerFeature fixed j z)| ≤
        |1 / (n : ℝ)| * ((n : ℝ) * |x - y|) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |x - y| := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp

/-- Consequently, the diagonal restriction of the compactified chord chart is
one-Lipschitz in the mesh coordinate.  This deliberately controls only the
diagonal subchart, not arbitrary simultaneous changes of two chord endpoints. -/
theorem abs_innerKernelCompactifiedChord_diagonal_sub_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x y z : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelCompactifiedChord fixed x x z - innerKernelCompactifiedChord fixed y y z| ≤
      |x - y| := by
  rw [innerKernelCompactifiedChord_eq_derivative, innerKernelCompactifiedChord_eq_derivative]
  exact abs_innerKernelLeftDerivative_sub_le_of_abs_innerFrequency_le_one fixed hn x y z hfrequency

end

end MMNNTrain
