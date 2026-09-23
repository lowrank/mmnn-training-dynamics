import MMNNTrain.InitializationPostKickPopulationGaussianConcreteLocalHardCutoffScalarBound

/-!
# Uniform scalar local error for the hard-cutoff population parametrix

The lower compactified-chord event replaces the point-dependent tangent
Gaussian coefficients by uniform coefficients determined by `lower`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

theorem integral_restrict_abs_mul_exp_neg_mul_sq_le_of_coeff_le
    {a q U : ℝ} (ha : 0 < a) (haq : a ≤ q) :
    (∫ u, |u| * Real.exp (-q * u ^ 2) ∂(volume.restrict (Icc (-U) U))) ≤
      Real.sqrt (Real.pi / a) +
        (2 / a) * Real.sqrt (Real.pi / (a / 2)) := by
  have hq : 0 < q := ha.trans_le haq
  have hrestrict :
      (∫ u, |u| * Real.exp (-q * u ^ 2) ∂(volume.restrict (Icc (-U) U))) ≤
        ∫ u, |u| * Real.exp (-a * u ^ 2) ∂(volume.restrict (Icc (-U) U)) := by
    apply integral_mono_ae
    · exact (integrable_abs_mul_exp_neg_mul_sq hq).integrableOn
    · exact (integrable_abs_mul_exp_neg_mul_sq ha).integrableOn
    · filter_upwards with u
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg u)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg u]
  refine hrestrict.trans ((integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun u ↦ mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    (integrable_abs_mul_exp_neg_mul_sq ha)).trans ?_)
  exact integral_abs_mul_exp_neg_mul_sq_le ha

theorem integral_restrict_sq_mul_exp_neg_mul_sq_le_of_coeff_le
    {a q U : ℝ} (ha : 0 < a) (haq : a ≤ q) :
    (∫ u, |u| ^ 2 * Real.exp (-q * u ^ 2) ∂(volume.restrict (Icc (-U) U))) ≤
      (2 / a) * Real.sqrt (Real.pi / (a / 2)) := by
  have hq : 0 < q := ha.trans_le haq
  have hrestrict :
      (∫ u, |u| ^ 2 * Real.exp (-q * u ^ 2) ∂(volume.restrict (Icc (-U) U))) ≤
        ∫ u, |u| ^ 2 * Real.exp (-a * u ^ 2)
          ∂(volume.restrict (Icc (-U) U)) := by
    apply integral_mono_ae
    · change IntegrableOn (fun u ↦ |u| ^ 2 * Real.exp (-q * u ^ 2))
          (Icc (-U) U) volume
      simpa only [sq_abs] using (integrable_sq_mul_exp_neg_mul_sq hq).integrableOn
    · change IntegrableOn (fun u ↦ |u| ^ 2 * Real.exp (-a * u ^ 2))
          (Icc (-U) U) volume
      simpa only [sq_abs] using (integrable_sq_mul_exp_neg_mul_sq ha).integrableOn
    · filter_upwards with u
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg |u|)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg u]
  have hfull :
      (∫ u, |u| ^ 2 * Real.exp (-a * u ^ 2) ∂(volume.restrict (Icc (-U) U))) ≤
        ∫ u, u ^ 2 * Real.exp (-a * u ^ 2) := by
    simpa only [sq_abs] using integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun u ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (integrable_sq_mul_exp_neg_mul_sq ha)
  exact hrestrict.trans (hfull.trans (integral_sq_mul_exp_neg_mul_sq_le ha))

theorem integral_restrict_abs_pow_three_mul_exp_neg_mul_sq_le_of_coeff_le
    {a q U : ℝ} (ha : 0 < a) (haq : a ≤ q) :
    (∫ u, |u| ^ 3 * Real.exp (-q * u ^ 2) ∂(volume.restrict (Icc (-U) U))) ≤
      (2 / a) * (Real.sqrt (Real.pi / (a / 2)) +
        (4 / a) * Real.sqrt (Real.pi / (a / 4))) := by
  have hq : 0 < q := ha.trans_le haq
  have hrestrict :
      (∫ u, |u| ^ 3 * Real.exp (-q * u ^ 2) ∂(volume.restrict (Icc (-U) U))) ≤
        ∫ u, |u| ^ 3 * Real.exp (-a * u ^ 2)
          ∂(volume.restrict (Icc (-U) U)) := by
    apply integral_mono_ae
    · exact (integrable_abs_pow_three_mul_exp_neg_mul_sq hq).integrableOn
    · exact (integrable_abs_pow_three_mul_exp_neg_mul_sq ha).integrableOn
    · filter_upwards with u
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg u) 3)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg u]
  refine hrestrict.trans ((integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun u ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _)
      (Real.exp_nonneg _))
    (integrable_abs_pow_three_mul_exp_neg_mul_sq ha)).trans ?_)
  exact integral_abs_pow_three_mul_exp_neg_mul_sq_le ha

/-- The hard-cutoff local error with Gaussian moments uniform over every
source point covered by the lower chord event. -/
theorem abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_uniformScalar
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
    let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
    let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
    |∫ u, (K u * p u - Real.exp (-q0 * u ^ 2) * p0)
        ∂(volume.restrict (Icc (-U) U))| ≤
      postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale p0 a0 a1 := by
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
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
  have hd : 0 ≤ d := (div_nonneg hU hscale.le).trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2, hd]
  have hnorm := norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
    hlower.le hzLower hx
  have hnormSq : lower ≤ ‖tangent x‖ ^ 2 := by
    have hsqrtSq : (Real.sqrt lower) ^ 2 = lower := Real.sq_sqrt hlower.le
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg lower)
      (norm_nonneg (initializationPostFirstKickTangentVector target expansion z x))).mpr hnorm
    dsimp only [tangent]
    simpa only [hsqrtSq] using hsquare
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    exact div_pos hlower (by positivity)
  have ha1 : 0 < a1 := by
    dsimp only [a1]
    have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    exact div_pos hlower (by positivity)
  have ha0q0 : a0 ≤ q0 := by
    dsimp only [a0, q0]
    exact div_le_div_of_nonneg_right hnormSq (by positivity)
  have ha1q1 : a1 ≤ q1 := by
    dsimp only [a1, q1]
    exact div_le_div_of_nonneg_right hnormSq (by positivity)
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
  have hC2 : 0 ≤ C2 :=
    postKickPopulationLocalKernelErrorCoefficient_nonneg hr hscale hM hupper hU
  have hfirst := integral_restrict_abs_mul_exp_neg_mul_sq_le_of_coeff_le ha0 ha0q0
    (U := U)
  have hsecond := integral_restrict_sq_mul_exp_neg_mul_sq_le_of_coeff_le ha1 ha1q1
    (U := U)
  have hthird := integral_restrict_abs_pow_three_mul_exp_neg_mul_sq_le_of_coeff_le
    ha1 ha1q1 (U := U)
  have hlocal :=
    abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le
      (a := a) (b := b) hr B A W H hB hA hW hH z hz target expansion d
        hlower hupper hscale hU hzLower hzUpper hxInterior hwindow hcalibration
  dsimp only at hlocal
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
    _ ≤ postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale p0 a0 a1 := by
      unfold postKickPopulationGaussianLocalMomentErrorBound
      gcongr

end

end MMNNTrain
