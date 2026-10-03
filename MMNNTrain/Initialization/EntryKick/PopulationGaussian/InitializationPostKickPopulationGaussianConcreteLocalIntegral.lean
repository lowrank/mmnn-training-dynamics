import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteLocalKernelError
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixProfileVariation
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianTangentVariation
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianLocalErrorIntegral
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianMomentBounds
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickUpper

/-!
# Integrated concrete local population error

This is the local-window heart of the manuscript parametrix.  It combines the
literal post-kick curve, the explicit reciprocal-mass affine target profile,
the two-sided Taylor estimate, and the first three Gaussian moments.  The
remaining population error consists only of the Gaussian tails and the small
endpoint layer.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exact Lipschitz coefficient for the reciprocal-mass affine target
profile on a tangent shell. -/
def postKickPopulationAffineProfileVariationCoefficient
    (r : ℕ) (scale T tangentLipschitz : ℝ)
    (target : RealTrigPolynomial) (a b : ℝ) : ℝ :=
  (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|)) *
    (T * (|b| * target.lipschitzEnvelope) +
      (|a| + |b| * target.coefficientSum) * tangentLipschitz)

theorem postKickPopulationAffineProfileVariationCoefficient_nonneg
    {r : ℕ} (hr : r ≠ 0) {scale T tangentLipschitz : ℝ}
    (hscale : scale ≠ 0) (hT : 0 ≤ T)
    (hL : 0 ≤ tangentLipschitz)
    (target : RealTrigPolynomial) (a b : ℝ) :
    0 ≤ postKickPopulationAffineProfileVariationCoefficient
      r scale T tangentLipschitz target a b := by
  unfold postKickPopulationAffineProfileVariationCoefficient
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hlip : 0 ≤ target.lipschitzEnvelope := by
    unfold RealTrigPolynomial.lipschitzEnvelope
    positivity
  have hden : 0 < Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale| := by
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (abs_pos.mpr hscale)
  apply mul_nonneg (div_nonneg (by norm_num) hden.le)
  exact add_nonneg
    (mul_nonneg hT (mul_nonneg (abs_nonneg b) hlip))
    (mul_nonneg
      (add_nonneg (abs_nonneg a)
        (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)) hL)

/-- Concrete local-window integral estimate for an affine trigonometric target.
Every geometric premise is a literal initialized event or an explicit scalar
calibration; there is no covariance-defect interface in the statement. -/
theorem abs_integral_postKickPopulation_local_affineProfile_error_le
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {lower upper scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1) (hright : U / scale ≤ 1 - x)
    (hcalibration :
      let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
      M * (2 * (U / scale) * upper + M * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
      initializationPostFirstKickTangentVector target expansion z
    let Theta : ℝ → Fin r → ℝ :=
      hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion))
    let tangentLipschitz := Real.sqrt (r : ℝ) * ((n : ℝ) *
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
    let C2 := postKickPopulationLocalKernelErrorCoefficient r scale M upper U
    let K : ℝ → ℝ := fun u ↦
      2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
    let G0 : ℝ → ℝ :=
      postKickPopulationTangentGaussianKernel scale (tangent x)
    let G1 : ℝ → ℝ := fun u ↦ Real.exp (-((‖tangent x‖ ^ 2 /
      (12 * (r : ℝ) * scale ^ 2)) * u ^ 2))
    let p : ℝ → ℝ := fun u ↦
      postKickPopulationGaussianParametrixProfile scale tangent
        (fun y ↦ a + b * target.eval y) (x + u / scale)
    let p0 := postKickPopulationGaussianParametrixProfile scale tangent
      (fun y ↦ a + b * target.eval y) x
    |∫ u, (K u * p u - G0 u * p0) ∂(volume.restrict (Icc (-U) U))| ≤
      (C1 / scale) *
          (∫ u, |u| * G0 u ∂(volume.restrict (Icc (-U) U))) +
        (C2 * |p0|) *
          (∫ u, |u| ^ 2 * G1 u ∂(volume.restrict (Icc (-U) U))) +
        (C1 * C2 / scale) *
          (∫ u, |u| ^ 3 * G1 u ∂(volume.restrict (Icc (-U) U))) := by
  dsimp only
  let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
    initializationPostFirstKickTangentVector target expansion z
  let Theta : ℝ → Fin r → ℝ :=
    hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion))
  let tangentLipschitz := Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C2 := postKickPopulationLocalKernelErrorCoefficient r scale M upper U
  let K : ℝ → ℝ := fun u ↦
    2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
  let G0 : ℝ → ℝ := postKickPopulationTangentGaussianKernel scale (tangent x)
  let G1 : ℝ → ℝ := fun u ↦ Real.exp (-((‖tangent x‖ ^ 2 /
    (12 * (r : ℝ) * scale ^ 2)) * u ^ 2))
  let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianParametrixProfile
    scale tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let p0 := postKickPopulationGaussianParametrixProfile scale tangent
    (fun y ↦ a + b * target.eval y) x
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hscale0 : scale ≠ 0 := hscale.ne'
  have htangentLipschitz : 0 ≤ tangentLipschitz := by
    dsimp only [tangentLipschitz]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg n)
        (postFirstKickHiddenWeightCoordinateUpper_nonneg
          n r B A W H target expansion hB hA hW hH))
  have hC1 : 0 ≤ C1 := by
    exact postKickPopulationAffineProfileVariationCoefficient_nonneg
      hr hscale0 hupper htangentLipschitz target a b
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg (Nat.cast_nonneg n)
        (postFirstKickHiddenWeightCoordinateUpper_nonneg
          n r B A W H target expansion hB hA hW hH))
  have hC2 : 0 ≤ C2 := by
    exact postKickPopulationLocalKernelErrorCoefficient_nonneg
      hr hscale hM hupper hU
  have hy_of_window (u : ℝ) (hu : |u| ≤ U) :
      x + u / scale ∈ Icc (-1 : ℝ) 1 := by
    have hulower : -U ≤ u := (abs_le.mp hu).1
    have huupper : u ≤ U := (abs_le.mp hu).2
    have hulowerDiv : -(U / scale) ≤ u / scale := by
      calc
        -(U / scale) = (-U) / scale := by ring
        _ ≤ u / scale := div_le_div_of_nonneg_right hulower hscale.le
    have huupperDiv : u / scale ≤ U / scale :=
      div_le_div_of_nonneg_right huupper hscale.le
    constructor
    · linarith
    · linarith
  have htangent_ne (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : tangent y ≠ 0 := by
    dsimp only [tangent]
    exact initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzLower hy
  have htangent_norm_le (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      ‖tangent y‖ ≤ upper := by
    let k : CompactifiedChordEndpoint := ⟨(y, y), hy, hy⟩
    simpa only [tangent, initializationPostFirstKickTangentVector, k] using hzUpper k
  have hG0 : ∀ u, |u| ≤ U → 0 ≤ G0 u := by
    intro u _
    dsimp only [G0]
    unfold postKickPopulationTangentGaussianKernel
    positivity
  have hG1 : ∀ u, |u| ≤ U → 0 ≤ G1 u := by
    intro u _
    dsimp only [G1]
    positivity
  have hkernel : ∀ u, |u| ≤ U →
      |K u - G0 u| ≤ C2 * |u| ^ 2 * G1 u := by
    intro u hu
    have hy := hy_of_window u hu
    dsimp only [K, G0, G1, C2, M, Theta, tangent]
    exact abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted
      hr B A W H hB hA hW hH z hz target expansion hscale
      (Real.sqrt_nonneg lower) hupper hU hu hx hy
      (norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
        hlower.le hzLower hx)
      (htangent_norm_le x hx) hcalibration
  have hprofile : ∀ u, |u| ≤ U →
      |p u - p0| ≤ C1 * |u| / scale := by
    intro u hu
    have hy := hy_of_window u hu
    have hvariation :=
      norm_initializationPostFirstKickTangentVector_add_div_sub_le
        B A W H hB hA hW hH z hz target expansion scale u hx hy
    have hraw := abs_postKickPopulationGaussianParametrixProfile_affineTarget_sub_le
      hr hscale0 tangent target a b x (x + u / scale) upper tangentLipschitz
      (htangent_ne x hx) (htangent_ne (x + u / scale) hy) hupper
      htangentLipschitz (htangent_norm_le x hx)
      (htangent_norm_le (x + u / scale) hy) (by
        rw [show x + u / scale - x = u / scale by ring]
        simpa only [tangent, tangentLipschitz] using hvariation)
    dsimp only [p, p0]
    rw [show x + u / scale - x = u / scale by ring,
      abs_div, abs_of_pos hscale] at hraw
    dsimp only [C1, postKickPopulationAffineProfileVariationCoefficient]
    rw [abs_of_pos hscale]
    simpa only [div_eq_mul_inv, mul_assoc] using hraw
  let a0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  let a1 := ‖tangent x‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (htangent_ne x hx))) (by positivity)
  have ha1 : 0 < a1 := by
    dsimp only [a1]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (htangent_ne x hx))) (by positivity)
  apply abs_integral_kernel_profile_local_error_le_twoWeight_gaussian_moments
    K G0 G1 p p0 C1 C2 scale U hscale hC1 hC2 hG0 hG1 hkernel hprofile
  · simpa only [G0, postKickPopulationTangentGaussianKernel, a0] using
      (integrable_abs_mul_exp_neg_mul_sq ha0).mono_measure
        (Measure.restrict_le_self : volume.restrict (Icc (-U) U) ≤ volume)
  · simpa only [G1, a1, sq_abs, neg_mul] using
      (integrable_sq_mul_exp_neg_mul_sq ha1).mono_measure
        (Measure.restrict_le_self : volume.restrict (Icc (-U) U) ≤ volume)
  · simpa only [G1, a1, neg_mul] using
      (integrable_abs_pow_three_mul_exp_neg_mul_sq ha1).mono_measure
        (Measure.restrict_le_self : volume.restrict (Icc (-U) U) ≤ volume)

end

end MMNNTrain
