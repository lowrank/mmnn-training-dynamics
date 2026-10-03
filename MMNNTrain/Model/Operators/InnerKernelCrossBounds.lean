import MMNNTrain.Model.Operators.InnerKernel
import MMNNTrain.Model.Operators.InnerFeatureLipschitz

/-!
Source-variable chord bounds for the finite normalized inner kernel.

They use only the deterministic unit frequency hypothesis and the exact Gram
representation of the kernel.
-/

namespace MMNNTrain

noncomputable section

/-- With unit-bounded inner frequencies, the normalized finite inner kernel
is one-Lipschitz in its left source variable. -/
theorem abs_innerKernel_sub_left_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (x z y : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernel fixed x y - innerKernel fixed z y| ≤ |x - z| := by
  have hterm (j : Fin n) :
      |(innerFeature fixed j x - innerFeature fixed j z) * innerFeature fixed j y| ≤
        |x - z| := by
    rw [abs_mul]
    calc
      |innerFeature fixed j x - innerFeature fixed j z| * |innerFeature fixed j y| ≤
          |x - z| * |innerFeature fixed j y| :=
        mul_le_mul_of_nonneg_right
          (abs_innerFeature_sub_le_of_abs_innerFrequency_le_one fixed j x z
            (hfrequency j))
          (abs_nonneg _)
      _ ≤ |x - z| * 1 :=
        mul_le_mul_of_nonneg_left (abs_innerFeature_le_one fixed j y)
          (abs_nonneg _)
      _ = |x - z| := by ring
  have hnumerator :
      |innerKernelNumerator fixed x y - innerKernelNumerator fixed z y| ≤
        (n : ℝ) * |x - z| := by
    have hexpand :
        innerKernelNumerator fixed x y - innerKernelNumerator fixed z y =
          ∑ j, (innerFeature fixed j x - innerFeature fixed j z) * innerFeature fixed j y := by
      calc
        innerKernelNumerator fixed x y - innerKernelNumerator fixed z y =
            (∑ j, innerFeature fixed j x * innerFeature fixed j y) -
              ∑ j, innerFeature fixed j z * innerFeature fixed j y := by
                unfold innerKernelNumerator
                ring
        _ = ∑ j, (innerFeature fixed j x * innerFeature fixed j y -
              innerFeature fixed j z * innerFeature fixed j y) := by
                rw [Finset.sum_sub_distrib]
        _ = ∑ j, (innerFeature fixed j x - innerFeature fixed j z) * innerFeature fixed j y := by
                apply Finset.sum_congr rfl
                intro j _
                ring
    rw [hexpand]
    calc
      |∑ j, (innerFeature fixed j x - innerFeature fixed j z) * innerFeature fixed j y| ≤
          ∑ j, |(innerFeature fixed j x - innerFeature fixed j z) * innerFeature fixed j y| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _j : Fin n, |x - z| :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * |x - z| := by simp
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold innerKernel
  rw [← mul_sub, abs_mul]
  calc
    |1 / (n : ℝ)| * |innerKernelNumerator fixed x y - innerKernelNumerator fixed z y| ≤
        |1 / (n : ℝ)| * ((n : ℝ) * |x - z|) :=
      mul_le_mul_of_nonneg_left hnumerator (abs_nonneg _)
    _ = |x - z| := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp

/-- The companion one-Lipschitz estimate in the right source variable follows
from symmetry of the finite inner kernel. -/
theorem abs_innerKernel_sub_right_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (x y z : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernel fixed x y - innerKernel fixed x z| ≤ |y - z| := by
  rw [innerKernel_symm fixed x y, innerKernel_symm fixed x z]
  exact abs_innerKernel_sub_left_le_of_abs_innerFrequency_le_one
    fixed hn y z x hfrequency

end

end MMNNTrain
