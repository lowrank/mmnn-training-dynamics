import MMNNTrain.InitializationUniformFixedBlockGaussianChordReferenceLimit
import MMNNTrain.InitializationUniformSineChordSeparation

/-!
Two-point strictness of the explicit diagonal Gaussian-chord limit kernel.

This is the finite-source part of the remaining limiting-kernel argument.  It
does not assert strict positivity of the induced source integral operator;
that later step must still turn finite-point separation into density against
the target-test functions.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The limiting diagonal Gaussian-chord kernel has value one half on the
source diagonal. -/
theorem diagonalGaussianChordReferenceLimitKernel_self (x : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x x = 1 / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel
  rw [uniformSineChordSqMean_self]
  norm_num

/-- The limiting diagonal Gaussian-chord kernel is symmetric. -/
theorem diagonalGaussianChordReferenceLimitKernel_comm (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y =
      diagonalGaussianChordReferenceLimitKernel y x := by
  unfold diagonalGaussianChordReferenceLimitKernel
  rw [uniformSineChordSqMean_comm]

/-- The explicit limiting Gaussian-chord kernel is nonnegative. -/
theorem diagonalGaussianChordReferenceLimitKernel_nonneg (x y : ℝ) :
    0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  exact div_nonneg (Real.exp_pos _).le (by norm_num)

/-- The explicit limiting Gaussian-chord kernel is at most one half. -/
theorem diagonalGaussianChordReferenceLimitKernel_le_half (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  have hq : 0 ≤ uniformSineChordSqMean x y := uniformSineChordSqMean_nonneg x y
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- On two distinct source points in the training interval, the limiting
Gaussian-chord kernel has a strictly positive two-by-two principal minor. -/
theorem diagonalGaussianChordReferenceLimitKernel_strict_minor_of_ne_of_mem_unitInterval
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hxy : x ≠ y) :
    0 < diagonalGaussianChordReferenceLimitKernel x x *
        diagonalGaussianChordReferenceLimitKernel y y -
      diagonalGaussianChordReferenceLimitKernel x y *
        diagonalGaussianChordReferenceLimitKernel y x := by
  have hq : 0 < uniformSineChordSqMean x y :=
    uniformSineChordSqMean_pos_of_ne_of_mem_unitInterval hx hy hxy
  have hnegative : -uniformSineChordSqMean x y / 18 < 0 := by
    nlinarith
  have hexp_lt_one : Real.exp (-uniformSineChordSqMean x y / 18) < 1 :=
    Real.exp_lt_one_iff.mpr hnegative
  have hexp_pos : 0 < Real.exp (-uniformSineChordSqMean x y / 18) := Real.exp_pos _
  have hproduct : 0 < Real.exp (-uniformSineChordSqMean x y / 18) *
      (1 - Real.exp (-uniformSineChordSqMean x y / 18)) :=
    mul_pos hexp_pos (sub_pos.mpr hexp_lt_one)
  rw [diagonalGaussianChordReferenceLimitKernel_self,
    diagonalGaussianChordReferenceLimitKernel_self,
    diagonalGaussianChordReferenceLimitKernel_comm]
  unfold diagonalGaussianChordReferenceLimitKernel
  nlinarith

end

end MMNNTrain
