import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteInteriorDecomposition
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteLocalHardCutoffUniformScalarBound
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianNonlinearRescaledTail
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianInteriorDefectAlgebra

/-!
# Concrete initialized interior population-parametrix defect

This is the pointwise interior estimate from the manuscript's population
parametrix argument.  The nonlinear action, local Taylor comparison, tangent
normalization, and both Gaussian tails are all the literal initialized
objects; no covariance-defect interface remains in the theorem.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- Interior pointwise defect of the literal initialized affine-target
hard-cutoff population parametrix. -/
theorem abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion d : ℝ)
    {lower upper scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hwindow : U / scale ≤ d)
    (hcalibration :
      let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
      M * (2 * (U / scale) * upper + M * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    let Theta := initializationPostFirstKickHiddenCurveContinuousMap
      (r := r) target expansion z
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
    let tangentLipschitz := Real.sqrt (r : ℝ) * ((n : ℝ) *
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
    let C2 := postKickPopulationLocalKernelErrorCoefficient r scale M upper U
    let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
      (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
    let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
    let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
    let tail :=
      Real.exp (-((lower / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
        Real.sqrt (Real.pi /
          ((lower / (6 * (r : ℝ) * scale ^ 2)) / 2))
    |postKickPopulationParametrixDefect r Theta v
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x| ≤
      (1 / 4 : ℝ) *
        (postKickPopulationGaussianLocalMomentErrorBound
          C1 C2 scale P a0 a1 + P * tail + P * tail) := by
  dsimp only
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let tangent := initializationPostFirstKickTangentVector target expansion z
  let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
  let tangentLipschitz := Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C2 := postKickPopulationLocalKernelErrorCoefficient r scale M upper U
  let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent v x
  let q0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
  let tail :=
    Real.exp (-((lower / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
      Real.sqrt (Real.pi /
        ((lower / (6 * (r : ℝ) * scale ^ 2)) / 2))
  let F := initializationPostFirstKickAffineHardCutoffRescaledIntegrand
    target expansion z d scale a b x
  let G : ℝ → ℝ := fun u ↦
    postKickPopulationTangentGaussianKernel scale (tangent x) u *
      postKickPopulationGaussianParametrixProfile scale tangent v x
  let nonlinearLocal := ∫ u in Icc (-U) U, F u
  let nonlinearTail :=
    (∫ u in scale * (-1 - x)..(-U), F u) +
      ∫ u in U..scale * (1 - x), F u
  let tangentLocal := ∫ u in Icc (-U) U, G u
  let tangentTail := ∫ u in gaussianTwoSidedTailSet U, G u
  have hd : 0 ≤ d := (div_nonneg hU hscale.le).trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2, hd]
  have hleft : U / scale ≤ x + 1 := by
    linarith [hxInterior.1, hwindow, hd]
  have hright : U / scale ≤ 1 - x := by
    linarith [hxInterior.2, hwindow, hd]
  have htangent : tangent x ≠ 0 := by
    exact initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzLower hx
  have hTheta : (Theta : ℝ → Fin r → ℝ) =
      hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) := rfl
  have hp0 : p0 = postKickPopulationGaussianParametrixProfile scale tangent v x := by
    simpa only [p0, v, zero_div, add_zero] using
      (postKickPopulationGaussianHardCutoffProfile_add_div_eq
        (r := r) (d := d) (scale := scale) (U := U) (x := x) (u := 0)
        (tangent := tangent) (v := v) hscale hxInterior
        (by simpa using hU) hwindow)
  have haction :
      postKickPopulationGaussianCovarianceAction r Theta
          (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x =
        (1 / 4 : ℝ) * (nonlinearLocal + nonlinearTail) := by
    have h := initializationPostFirstKick_affineHardCutoffAction_eq_local_add_tails
      hr target expansion hlower hupper hscale hU hd hzLower hzUpper
      (x := x) (U := U) (d := d) (scale := scale) (a := a) (b := b)
    simpa only [Theta, tangent, v, F, nonlinearLocal, nonlinearTail] using h
  have hreference :
      v x = (1 / 4 : ℝ) * (tangentLocal + tangentTail) := by
    have h := affineTarget_eq_one_fourth_tangentGaussian_local_add_tail
      hr hscale.ne' hU target tangent htangent
      (x := x) (U := U) (scale := scale) (a := a) (b := b)
    simpa only [v, G, tangentLocal, tangentTail] using h
  have hlocal :
      |nonlinearLocal - tangentLocal| ≤
        postKickPopulationGaussianLocalMomentErrorBound
          C1 C2 scale P a0 a1 := by
    have hq0 : 0 < q0 := by
      dsimp only [q0]
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr htangent)) (by positivity)
    have hFint : IntegrableOn F (Icc (-U) U) volume := by
      apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        ((measurable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
          target expansion z d scale a b x).aestronglyMeasurable.restrict) P
      filter_upwards with u
      rw [Real.norm_eq_abs]
      exact abs_initializationPostFirstKickAffineHardCutoffRescaledIntegrand_le
        hr target expansion hlower hupper hscale hd hzLower hzUpper u
    have hGint : IntegrableOn G (Icc (-U) U) volume := by
      apply Integrable.integrableOn
      dsimp only [G, postKickPopulationTangentGaussianKernel, q0]
      exact (integrable_exp_neg_mul_sq hq0).mul_const _
    have h :=
      abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_uniformScalar
        (a := a) (b := b) hr B A W H hB hA hW hH z hz target expansion d
          hlower hupper hscale hU hzLower hzUpper hxInterior hwindow hcalibration
    dsimp only at h
    dsimp only [nonlinearLocal, tangentLocal]
    rw [← integral_sub hFint hGint]
    dsimp only [F, G,
      initializationPostFirstKickAffineHardCutoffRescaledIntegrand]
    rw [hTheta, ← hp0]
    have hp0Bound : |p0| ≤ P := by
      dsimp only [p0, P, tangent, v]
      exact abs_initializationPostFirstKick_affineTargetHardCutoffProfile_le
        hr target expansion hlower hupper hscale hd hzLower hzUpper x
    have hP : 0 ≤ P := (abs_nonneg p0).trans hp0Bound
    have hM : 0 ≤ M := by
      dsimp only [M]
      exact mul_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (Nat.cast_nonneg n)
          (postFirstKickHiddenWeightCoordinateUpper_nonneg
            n r B A W H target expansion hB hA hW hH))
    have hC2 : 0 ≤ C2 :=
      postKickPopulationLocalKernelErrorCoefficient_nonneg
        hr hscale hM hupper hU
    calc
      _ ≤ postKickPopulationGaussianLocalMomentErrorBound
          C1 C2 scale p0 a0 a1 := by
        simpa only [tangent, v, tangentLipschitz, C1, M, C2, p0, q0,
          a0, a1, postKickPopulationTangentGaussianKernel] using h
      _ ≤ postKickPopulationGaussianLocalMomentErrorBound
          C1 C2 scale P a0 a1 := by
        unfold postKickPopulationGaussianLocalMomentErrorBound
        rw [abs_of_nonneg hP]
        gcongr
  have hnonlinearTail : |nonlinearTail| ≤ P * tail := by
    have h :=
      abs_initializationPostFirstKick_nonlinearRescaledAffineHardCutoffProfile_tails_le
        hr target expansion hlower hupper hscale hU hzLower hzUpper hx hleft hright
        (d := d) (x := x) (U := U) (scale := scale) (a := a) (b := b)
    dsimp only [nonlinearTail, F,
      initializationPostFirstKickAffineHardCutoffRescaledIntegrand]
    rw [hTheta]
    simpa only [tangent, v, P, tail] using h
  have htangentTail : |tangentTail| ≤ P * tail := by
    have h :=
      abs_integral_initializationPostFirstKick_tangentGaussian_mul_affineProfile_tail_le_uniform
        hr target expansion hlower hupper hscale hU hzLower hzUpper hx
        (x := x) (U := U) (scale := scale) (a := a) (b := b)
    simpa only [tangent, v, G, tangentTail, P, tail] using h
  unfold postKickPopulationParametrixDefect
  exact abs_sub_le_one_fourth_local_add_tails haction hreference hlocal
    hnonlinearTail htangentTail

end

end MMNNTrain
