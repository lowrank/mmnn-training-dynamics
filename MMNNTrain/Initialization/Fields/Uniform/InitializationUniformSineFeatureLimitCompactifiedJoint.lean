import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactifiedFiveMatrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Joint continuity of the limiting compactified sine-feature chord chart.

As in the finite-width chart, the quotient/derivative definition is replaced by the average
of the first derivative along the endpoint segment.  This removes the diagonal singularity.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The limiting diagonal derivative section is jointly continuous in its base and source
variables. -/
theorem continuous_uniformSineFeatureLimitDiagonalChordSection_joint :
    Continuous (fun xz : ℝ × ℝ ↦
      uniformSineFeatureLimitDiagonalChordSection xz.1 xz.2) := by
  have hderiv : Continuous (deriv Real.sinc) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Real.analyticOnNhd_sinc.deriv t (Set.mem_univ t)).continuousAt
  rw [show (fun xz : ℝ × ℝ ↦
      uniformSineFeatureLimitDiagonalChordSection xz.1 xz.2) =
      fun xz ↦ (1 / 2 : ℝ) * deriv Real.sinc (xz.1 - xz.2) -
        (Real.sin 2 / 4) * deriv Real.sinc (xz.1 + xz.2) by
    funext xz
    exact uniformSineFeatureLimitDiagonalChordSection_eq_deriv_sinc xz.1 xz.2]
  exact (continuous_const.mul (hderiv.comp (continuous_fst.sub continuous_snd))).sub
    (continuous_const.mul (hderiv.comp (continuous_fst.add continuous_snd)))

/-- The compactified limiting chord is the average of the diagonal derivative section along
the source segment. -/
theorem uniformSineFeatureLimitCompactifiedChordSection_eq_integral (x y z : ℝ) :
    uniformSineFeatureLimitCompactifiedChordSection x y z =
      ∫ t in (0 : ℝ)..1,
        uniformSineFeatureLimitDiagonalChordSection (y + t * (x - y)) z := by
  by_cases hxy : x = y
  · subst y
    simp [uniformSineFeatureLimitCompactifiedChordSection]
  · have hcontinuous : ContinuousOn
        (fun t : ℝ ↦ uniformSineFeatureLimitDiagonalChordSection
          (y + t * (x - y)) z) (Set.Icc 0 1) := by
      exact (continuous_uniformSineFeatureLimitDiagonalChordSection_joint.comp
        ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          continuous_const)).continuousOn
    have hcontinuousS : ContinuousOn
        (fun t : ℝ ↦ uniformSineFeatureLimitDiagonalChordSection
          (y + t • (x - y)) z) (Set.Icc 0 1) := by
      simpa only [smul_eq_mul] using hcontinuous
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ uniformSineFeatureInner u z)
          (uniformSineFeatureLimitDiagonalChordSection (y + t • (x - y)) z)
          (y + t • (x - y)) := by
      intro t _
      exact hasDerivAt_uniformSineFeatureInner_left (y + t • (x - y)) z
    have hfundamental :
        (x - y) • ∫ t in (0 : ℝ)..1,
          uniformSineFeatureLimitDiagonalChordSection (y + t • (x - y)) z =
          uniformSineFeatureInner (y + (x - y)) z - uniformSineFeatureInner y z :=
      intervalIntegral.integral_unitInterval_deriv_eq_sub
        (f := fun u ↦ uniformSineFeatureInner u z)
        (f' := fun u ↦ uniformSineFeatureLimitDiagonalChordSection u z)
        (z₀ := y) (z₁ := x - y) hcontinuousS hderiv
    have hscaled :
        (x - y) * ∫ t in (0 : ℝ)..1,
          uniformSineFeatureLimitDiagonalChordSection (y + t * (x - y)) z =
          uniformSineFeatureInner x z - uniformSineFeatureInner y z := by
      have hscaled' := hfundamental
      simp only [smul_eq_mul] at hscaled'
      rw [show y + (x - y) = x by ring] at hscaled'
      exact hscaled'
    rw [uniformSineFeatureLimitCompactifiedChordSection_of_ne hxy]
    apply (div_eq_iff (sub_ne_zero.mpr hxy)).2
    simpa only [mul_comm] using hscaled.symm

/-- The limiting compactified chord section is jointly continuous in both endpoints and the
source variable. -/
theorem continuous_uniformSineFeatureLimitCompactifiedChordSection_joint :
    Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      uniformSineFeatureLimitCompactifiedChordSection xyz.1 xyz.2.1 xyz.2.2) := by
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
      uniformSineFeatureLimitDiagonalChordSection
        (pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) pt.1.2.2) :=
    by
      have hderiv : Continuous (deriv Real.sinc) := by
        rw [continuous_iff_continuousAt]
        intro t
        exact (Real.analyticOnNhd_sinc.deriv t (Set.mem_univ t)).continuousAt
      rw [show (fun pt : (ℝ × ℝ × ℝ) × ℝ ↦
          uniformSineFeatureLimitDiagonalChordSection
            (pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) pt.1.2.2) =
          fun pt ↦ (1 / 2 : ℝ) * deriv Real.sinc
              ((pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) - pt.1.2.2) -
            (Real.sin 2 / 4) * deriv Real.sinc
              ((pt.1.2.1 + pt.2 * (pt.1.1 - pt.1.2.1)) + pt.1.2.2) by
        funext pt
        exact uniformSineFeatureLimitDiagonalChordSection_eq_deriv_sinc _ _]
      exact (continuous_const.mul (hderiv.comp (hfirst.sub hz))).sub
        (continuous_const.mul (hderiv.comp (hfirst.add hz)))
  have hrestricted : Continuous (fun xyz : ℝ × ℝ × ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1,
        uniformSineFeatureLimitDiagonalChordSection
          (xyz.2.1 + t * (xyz.1 - xyz.2.1)) xyz.2.2) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  apply hrestricted.congr
  intro xyz
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (uniformSineFeatureLimitCompactifiedChordSection_eq_integral
    xyz.1 xyz.2.1 xyz.2.2).symm

end

end MMNNTrain
