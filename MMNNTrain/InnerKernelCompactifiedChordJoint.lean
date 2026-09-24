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

private theorem continuous_intervalAverage_joint (F : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hF : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ F p.1 p.2)) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, F xyz t) := by
  have hcontinuous : Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1, F xyz t ∂volume) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  convert hcontinuous using 1
  funext xyz
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]

private theorem continuous_innerKernelLeftThirdDerivative_joint {n r : ℕ}
    (fixed : FixedParameters n r) :
    Continuous (fun xz : ℝ × ℝ ↦ innerKernelLeftThirdDerivative fixed xz.1 xz.2) := by
  unfold innerKernelLeftThirdDerivative
  apply continuous_const.mul
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_fst).add continuous_const))).mul
        ((continuous_innerFeature fixed j).comp continuous_snd))

private theorem continuous_innerKernelLeftFourthDerivative_joint {n r : ℕ}
    (fixed : FixedParameters n r) :
    Continuous (fun xz : ℝ × ℝ ↦ innerKernelLeftFourthDerivative fixed xz.1 xz.2) := by
  unfold innerKernelLeftFourthDerivative
  apply continuous_const.mul
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_fst).add continuous_const))).mul
        ((continuous_innerFeature fixed j).comp continuous_snd))

private theorem continuous_weightedKernelDerivative_joint (D : ℝ → ℝ → ℝ)
    (hD : Continuous (fun xz : ℝ × ℝ ↦ D xz.1 xz.2))
    (w : ℝ → ℝ) (hw : Continuous w) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1,
      w t * D (xyz.2.1 + t * (xyz.1 - xyz.2.1)) xyz.2.2) := by
  apply continuous_intervalAverage_joint
  have harg : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      (p.1.2.1 + p.2 * (p.1.1 - p.1.2.1), p.1.2.2)) := by
    fun_prop
  exact (hw.comp continuous_snd).mul (hD.comp harg)

/-- All ten endpoint-jet source tests are jointly continuous in both chart
endpoints and the remaining source variable. -/
theorem continuous_innerKernelCompactifiedChordEndpointJetTest_joint {n r : ℕ}
    (fixed : FixedParameters n r) (j : Fin 10) :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      innerKernelCompactifiedChordEndpointJetTest fixed xyz.1 xyz.2.1 j xyz.2.2) := by
  fin_cases j
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      continuous_innerKernelCompactifiedChord_joint fixed
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftSecondDerivative fixed)
        (continuous_innerKernelLeftSecondDerivative_joint fixed)
        (fun t ↦ t) continuous_id)
  · simpa [innerKernelCompactifiedChordEndpointJetTest, Function.comp_def] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftSecondDerivative fixed)
        (continuous_innerKernelLeftSecondDerivative_joint fixed)
        (fun t ↦ t) continuous_id).comp
        (by fun_prop : Continuous (fun xyz : ℝ × ℝ × ℝ ↦ (xyz.2.1, xyz.1, xyz.2.2)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftThirdDerivative fixed)
        (continuous_innerKernelLeftThirdDerivative_joint fixed)
        (fun t ↦ t ^ 2) (continuous_id.pow 2))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftThirdDerivative fixed)
        (continuous_innerKernelLeftThirdDerivative_joint fixed)
        (fun t ↦ t * (1 - t))
        (continuous_id.mul (continuous_const.sub continuous_id)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest, Function.comp_def] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftThirdDerivative fixed)
        (continuous_innerKernelLeftThirdDerivative_joint fixed)
        (fun t ↦ t ^ 2) (continuous_id.pow 2)).comp
        (by fun_prop : Continuous (fun xyz : ℝ × ℝ × ℝ ↦ (xyz.2.1, xyz.1, xyz.2.2)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t ^ 3) (continuous_id.pow 3))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t ^ 2 * (1 - t))
        ((continuous_id.pow 2).mul (continuous_const.sub continuous_id)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t * (1 - t) ^ 2)
        (continuous_id.mul ((continuous_const.sub continuous_id).pow 2)))
  · simpa [innerKernelCompactifiedChordEndpointJetTest, Function.comp_def] using
      (continuous_weightedKernelDerivative_joint
        (innerKernelLeftFourthDerivative fixed)
        (continuous_innerKernelLeftFourthDerivative_joint fixed)
        (fun t ↦ t ^ 3) (continuous_id.pow 3)).comp
        (by fun_prop : Continuous (fun xyz : ℝ × ℝ × ℝ ↦ (xyz.2.1, xyz.1, xyz.2.2)))

#print axioms continuous_innerKernelCompactifiedChordEndpointJetTest_joint

end

end MMNNTrain
