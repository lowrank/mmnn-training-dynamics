import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Algebraic assembly of the interior Gaussian-parametrix defect

The rescaled nonlinear action and the exactly normalized tangent model each
split into a local window and two tails.  This file records the single
triangle inequality which assembles those three errors.  All analytic input
is supplied by the concrete Gaussian modules importing this lemma.
-/

namespace MMNNTrain

/-- If the nonlinear action and tangent reference have the same factor
`1 / 4`, their defect is bounded by the local comparison and the two tail
errors. -/
theorem abs_sub_le_one_fourth_local_add_tails
    {action reference nonlinearLocal nonlinearTail tangentLocal tangentTail
      localError nonlinearTailError tangentTailError : ℝ}
    (haction : action = (1 / 4 : ℝ) * (nonlinearLocal + nonlinearTail))
    (hreference : reference = (1 / 4 : ℝ) * (tangentLocal + tangentTail))
    (hlocal : |nonlinearLocal - tangentLocal| ≤ localError)
    (hnonlinearTail : |nonlinearTail| ≤ nonlinearTailError)
    (htangentTail : |tangentTail| ≤ tangentTailError) :
    |reference - action| ≤
      (1 / 4 : ℝ) * (localError + nonlinearTailError + tangentTailError) := by
  rw [haction, hreference]
  have hquarter : 0 ≤ (1 / 4 : ℝ) := by norm_num
  calc
    |(1 / 4 : ℝ) * (tangentLocal + tangentTail) -
        (1 / 4 : ℝ) * (nonlinearLocal + nonlinearTail)| =
        (1 / 4 : ℝ) *
          |(nonlinearLocal - tangentLocal) + nonlinearTail - tangentTail| := by
      have hfactor :
          (1 / 4 : ℝ) * (tangentLocal + tangentTail) -
              (1 / 4 : ℝ) * (nonlinearLocal + nonlinearTail) =
            (1 / 4 : ℝ) *
              (-((nonlinearLocal - tangentLocal) + nonlinearTail - tangentTail)) := by
        ring
      rw [hfactor, abs_mul, abs_of_nonneg hquarter, abs_neg]
    _ ≤ (1 / 4 : ℝ) *
        (|nonlinearLocal - tangentLocal| + |nonlinearTail| + |tangentTail|) := by
      gcongr
      calc
        |(nonlinearLocal - tangentLocal) + nonlinearTail - tangentTail| ≤
            |(nonlinearLocal - tangentLocal) + nonlinearTail| + |tangentTail| :=
          abs_sub _ _
        _ ≤ (|nonlinearLocal - tangentLocal| + |nonlinearTail|) +
            |tangentTail| := by gcongr; exact abs_add_le _ _
    _ ≤ (1 / 4 : ℝ) *
        (localError + nonlinearTailError + tangentTailError) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hlocal hnonlinearTail) htangentTail) hquarter

end MMNNTrain
