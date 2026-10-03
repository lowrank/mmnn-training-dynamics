import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Quantitative source-variable mesh regularity for the compactified inner-kernel chord.

The proof uses the existing interval-average formula, so the bound remains
uniform when the two chord endpoints coalesce.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Under the unit-frequency event, each first-derivative kernel section is
one-Lipschitz in its integration coordinate. -/
theorem abs_innerKernelLeftDerivative_sub_right_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x z w : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelLeftDerivative fixed x z - innerKernelLeftDerivative fixed x w| ≤ |z - w| := by
  have hterm (j : Fin n) :
      |(fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j w| ≤ |z - w| := by
    have hfrequencySq : |fixed.innerFrequency j| * |fixed.innerFrequency j| ≤ 1 := by
      nlinarith [hfrequency j, abs_nonneg (fixed.innerFrequency j)]
    rw [← mul_sub, abs_mul, abs_mul]
    calc
      |fixed.innerFrequency j| * |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)| *
          |innerFeature fixed j z - innerFeature fixed j w| ≤
          |fixed.innerFrequency j| * 1 *
            (|fixed.innerFrequency j| * |z - w|) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact abs_innerFeature_sub_le fixed j z w
      _ = (|fixed.innerFrequency j| * |fixed.innerFrequency j|) * |z - w| := by ring
      _ ≤ 1 * |z - w| := by gcongr
      _ = |z - w| := one_mul _
  have hsum :
      |∑ j, ((fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j w)| ≤ (n : ℝ) * |z - w| := by
    calc
      |∑ j, ((fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j w)| =
          |∑ j, ((fixed.innerFrequency j *
            Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) * innerFeature fixed j z -
            (fixed.innerFrequency j *
              Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
                innerFeature fixed j w)| := by
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j, |(fixed.innerFrequency j *
          Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j w| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _j : Fin n, |z - w| := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) * |z - w| := by simp [mul_comm]
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold innerKernelLeftDerivative
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  calc
    |1 / (n : ℝ)| *
        |∑ j, ((fixed.innerFrequency j *
          Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j z -
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)) *
          innerFeature fixed j w)| ≤
        |1 / (n : ℝ)| * ((n : ℝ) * |z - w|) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |z - w| := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp

/-- The literal compactified chord is one-Lipschitz in its source-integration
variable on the unit-frequency event, uniformly over both chord endpoints. -/
theorem abs_innerKernelCompactifiedChord_sub_right_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x y z w : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x y w| ≤
      |z - w| := by
  rw [innerKernelCompactifiedChord_eq_integral, innerKernelCompactifiedChord_eq_integral]
  have hcontinuous (u : ℝ) : Continuous (fun t : ℝ ↦
      innerKernelLeftDerivative fixed (y + t * (x - y)) u) := by
    have hterm (j : Fin n) : Continuous (fun t : ℝ ↦
        (fixed.innerFrequency j *
          Real.cos (fixed.innerFrequency j * (y + t * (x - y)) + fixed.innerPhase j)) *
            innerFeature fixed j u) := by
      have hphase : Continuous (fun t : ℝ ↦
          fixed.innerFrequency j * (y + t * (x - y)) + fixed.innerPhase j) :=
        (continuous_const.mul
          (continuous_const.add (continuous_id.mul continuous_const))).add continuous_const
      exact (continuous_const.mul (Real.continuous_cos.comp hphase)).mul continuous_const
    unfold innerKernelLeftDerivative
    apply continuous_const.mul
    exact continuous_finsetSum Finset.univ fun j _ ↦ hterm j
  have hcont_z := hcontinuous z
  have hcont_w := hcontinuous w
  rw [← intervalIntegral.integral_sub (hcont_z.intervalIntegrable 0 1)
    (hcont_w.intervalIntegrable 0 1)]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖innerKernelLeftDerivative fixed (y + t * (x - y)) z -
          innerKernelLeftDerivative fixed (y + t * (x - y)) w‖ ≤ |z - w| := by
    intro t _
    simpa only [Real.norm_eq_abs] using
      abs_innerKernelLeftDerivative_sub_right_le_of_abs_innerFrequency_le_one fixed hn
        (y + t * (x - y)) z w hfrequency
  convert intervalIntegral.norm_integral_le_of_norm_le_const hbound using 1 <;> norm_num

end

end MMNNTrain
