import MMNNTrain.InnerKernelCompactifiedChord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Joint continuity of the removable-singularity compactified inner-kernel chart.

The literal quotient/derivative definition is replaced by its interval-average
formula before applying Mathlib's compact parametric-integral theorem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The compactified chord is jointly continuous in its two chord endpoints
and its source variable. -/
theorem continuous_innerKernelCompactifiedChord_joint {n r : ℕ} (fixed : FixedParameters n r) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      innerKernelCompactifiedChord fixed xyz.1 xyz.2.1 xyz.2.2) := by
  have hx : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.1.1) :=
    continuous_fst.comp continuous_fst
  have hy : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hz : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦ pt.2) := continuous_snd
  have hfirst : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦
      pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) :=
    hy.add (ht.mul (hx.sub hy))
  have hjoint : Continuous (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦
      innerKernelLeftDerivative fixed (pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) pt.1.2.2) :=
    by
      unfold innerKernelLeftDerivative
      apply continuous_const.mul
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_const.mul (Real.continuous_cos.comp
          ((continuous_const.mul hfirst).add continuous_const))).mul
          ((continuous_innerFeature fixed j).comp hz))
  have hrestricted : Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1,
        innerKernelLeftDerivative fixed (xyz.2.1 + t * (xyz.1 - xyz.2.1)) xyz.2.2) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  apply hrestricted.congr
  intro xyz
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (innerKernelCompactifiedChord_eq_integral fixed xyz.1 xyz.2.1 xyz.2.2).symm

end

end MMNNTrain
