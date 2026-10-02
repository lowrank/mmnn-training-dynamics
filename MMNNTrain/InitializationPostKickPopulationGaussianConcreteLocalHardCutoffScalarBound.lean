import MMNNTrain.InitializationPostKickPopulationGaussianConcreteLocalHardCutoffIntegral

/-!
# Explicit scalar local error for the hard-cutoff population parametrix

This module replaces the three restricted Gaussian moments in the concrete
local error by their established full-line scalar bounds.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The explicit scalar expression obtained from the first moment at `q0`
and the second and third moments at the broader coefficient `q1`. -/
def postKickPopulationGaussianLocalMomentErrorBound
    (C1 C2 scale p0 q0 q1 : ℝ) : ℝ :=
  (C1 / scale) *
      (Real.sqrt (Real.pi / q0) +
        (2 / q0) * Real.sqrt (Real.pi / (q0 / 2))) +
    (C2 * |p0|) *
      ((2 / q1) * Real.sqrt (Real.pi / (q1 / 2))) +
    (C1 * C2 / scale) *
      ((2 / q1) * (Real.sqrt (Real.pi / (q1 / 2)) +
        (4 / q1) * Real.sqrt (Real.pi / (q1 / 4))))

/-- The three moment budgets give the manuscript's fifth power of the
shell size. The mixed term is absorbed using `S^2 ≤ scale`, rather than
charging an additional logarithmic exponent. -/
theorem postKickPopulationGaussianLocalMomentErrorBound_le_shellPower
    {C1 C2 scale p0 q0 q1 S c1 c2 p m1 m2 m3 : ℝ}
    (hS : 1 ≤ S) (hscale : 0 < scale) (hdominance : S ^ 2 ≤ scale)
    (_hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hp : 0 ≤ p)
    (hm1 : 0 ≤ m1) (_hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hC1cap : C1 ≤ c1 * S) (hC2cap : C2 ≤ c2 * S / scale)
    (hpCap : |p0| ≤ p * S)
    (hfirst : Real.sqrt (Real.pi / q0) +
      (2 / q0) * Real.sqrt (Real.pi / (q0 / 2)) ≤ m1 * S ^ 3)
    (hsecond : (2 / q1) * Real.sqrt (Real.pi / (q1 / 2)) ≤ m2 * S ^ 3)
    (hthird : (2 / q1) * (Real.sqrt (Real.pi / (q1 / 2)) +
      (4 / q1) * Real.sqrt (Real.pi / (q1 / 4))) ≤ m3 * S ^ 5) :
    postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale p0 q0 q1 ≤
      (c1 * m1 + c2 * p * m2 + c1 * c2 * m3) * S ^ 5 / scale := by
  have hSpos : 0 < S := by linarith
  have hpowers : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ hS (by omega)
  have hratio : S ^ 2 / scale ≤ 1 := (div_le_one hscale).mpr hdominance
  calc
    _ ≤ (c1 * S / scale) * (m1 * S ^ 3) +
        ((c2 * S / scale) * (p * S)) * (m2 * S ^ 3) +
        (c1 * S * (c2 * S / scale) / scale) * (m3 * S ^ 5) := by
      unfold postKickPopulationGaussianLocalMomentErrorBound
      gcongr
    _ = c1 * m1 * S ^ 4 / scale + c2 * p * m2 * S ^ 5 / scale +
        (c1 * c2 * m3 * S ^ 5 / scale) * (S ^ 2 / scale) := by ring
    _ ≤ c1 * m1 * S ^ 5 / scale + c2 * p * m2 * S ^ 5 / scale +
        (c1 * c2 * m3 * S ^ 5 / scale) * 1 := by gcongr
    _ = _ := by ring

#print axioms postKickPopulationGaussianLocalMomentErrorBound_le_shellPower

/-- Fully scalar local-window error bound for the literal hard-cutoff affine
target parametrix. -/
theorem abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_scalar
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
    let p : ℝ → ℝ := fun u ↦
      postKickPopulationGaussianHardCutoffProfile d scale tangent
        (fun y ↦ a + b * target.eval y) (x + u / scale)
    let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
      (fun y ↦ a + b * target.eval y) x
    let q0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
    let q1 := ‖tangent x‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)
    |∫ u, (K u * p u - Real.exp (-q0 * u ^ 2) * p0)
        ∂(volume.restrict (Icc (-U) U))| ≤
      postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale p0 q0 q1 := by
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
  let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianHardCutoffProfile
    d scale tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
    (fun y ↦ a + b * target.eval y) x
  let q0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  let q1 := ‖tangent x‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)
  have hd : 0 ≤ d :=
    (div_nonneg hU hscale.le).trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2, hd]
  have htangent_ne : tangent x ≠ 0 := by
    dsimp only [tangent]
    exact initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzLower hx
  have hq0 : 0 < q0 := by
    dsimp only [q0]
    have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr htangent_ne)) (by positivity)
  have hq1 : 0 < q1 := by
    dsimp only [q1]
    have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr htangent_ne)) (by positivity)
  have hC1 : 0 ≤ C1 := by
    apply postKickPopulationAffineProfileVariationCoefficient_nonneg
      hr hscale.ne' hupper
    · dsimp only [tangentLipschitz]
      exact mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Nat.cast_nonneg n)
          (postFirstKickHiddenWeightCoordinateUpper_nonneg
            n r B A W H target expansion hB hA hW hH))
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
  have hfirst :
      (∫ u, |u| * Real.exp (-q0 * u ^ 2)
          ∂(volume.restrict (Icc (-U) U))) ≤
        Real.sqrt (Real.pi / q0) +
          (2 / q0) * Real.sqrt (Real.pi / (q0 / 2)) := by
    refine (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun u ↦ mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      (integrable_abs_mul_exp_neg_mul_sq hq0)).trans ?_
    exact integral_abs_mul_exp_neg_mul_sq_le hq0
  have hsecond :
      (∫ u, |u| ^ 2 * Real.exp (-q1 * u ^ 2)
          ∂(volume.restrict (Icc (-U) U))) ≤
        (2 / q1) * Real.sqrt (Real.pi / (q1 / 2)) := by
    have hrestrict :
        (∫ u, |u| ^ 2 * Real.exp (-q1 * u ^ 2)
            ∂(volume.restrict (Icc (-U) U))) ≤
          ∫ u, u ^ 2 * Real.exp (-q1 * u ^ 2) := by
      simpa only [sq_abs] using integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun u ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        (integrable_sq_mul_exp_neg_mul_sq hq1)
    exact hrestrict.trans (integral_sq_mul_exp_neg_mul_sq_le hq1)
  have hthird :
      (∫ u, |u| ^ 3 * Real.exp (-q1 * u ^ 2)
          ∂(volume.restrict (Icc (-U) U))) ≤
        (2 / q1) * (Real.sqrt (Real.pi / (q1 / 2)) +
          (4 / q1) * Real.sqrt (Real.pi / (q1 / 4))) := by
    refine (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun u ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _)
        (Real.exp_nonneg _))
      (integrable_abs_pow_three_mul_exp_neg_mul_sq hq1)).trans ?_
    exact integral_abs_pow_three_mul_exp_neg_mul_sq_le hq1
  have hlocal :=
    abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le
      (a := a) (b := b) hr B A W H hB hA hW hH z hz target expansion d
        hlower hupper hscale hU hzLower hzUpper hxInterior hwindow hcalibration
  dsimp only at hlocal
  have hG0 :
      postKickPopulationTangentGaussianKernel scale (tangent x) =
        fun u ↦ Real.exp (-q0 * u ^ 2) := by
    funext u
    rfl
  rw [hG0] at hlocal
  change |(∫ u, (K u * p u - Real.exp (-q0 * u ^ 2) * p0)
      ∂(volume.restrict (Icc (-U) U)))| ≤ _
  calc
    _ ≤
        (C1 / scale) *
            (∫ u, |u| * Real.exp (-q0 * u ^ 2)
              ∂(volume.restrict (Icc (-U) U))) +
          (C2 * |p0|) *
            (∫ u, |u| ^ 2 * Real.exp (-q1 * u ^ 2)
              ∂(volume.restrict (Icc (-U) U))) +
          (C1 * C2 / scale) *
            (∫ u, |u| ^ 3 * Real.exp (-q1 * u ^ 2)
              ∂(volume.restrict (Icc (-U) U))) := by
      simpa only [tangent, Theta, tangentLipschitz, C1, M, C2, K, p, p0, q0, q1,
        postKickPopulationTangentGaussianKernel, neg_mul] using hlocal
    _ ≤ postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale p0 q0 q1 := by
      unfold postKickPopulationGaussianLocalMomentErrorBound
      gcongr

end

end MMNNTrain
