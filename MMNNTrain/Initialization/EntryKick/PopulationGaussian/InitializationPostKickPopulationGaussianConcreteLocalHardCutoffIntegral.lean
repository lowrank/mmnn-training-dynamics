import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteLocalIntegral
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffAction

/-!
# Concrete local error for the hard-cutoff population parametrix

On an interior local window the hard-cutoff profile is literally the uncut
reciprocal-mass profile.  This transfers the concrete local Gaussian error
estimate without changing any of its explicit moment terms.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On an interior local window, inserting the hard cutoff leaves any
kernel/profile error integral unchanged. -/
theorem integral_local_hardCutoffProfile_error_eq_uncut
    {r : ℕ} (K G : ℝ → ℝ) (d scale U x : ℝ)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r)) (v : ℝ → ℝ)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hx : x ∈ Icc (-1 + 2 * d) (1 - 2 * d)) (hwindow : U / scale ≤ d) :
    (∫ u, (K u * postKickPopulationGaussianHardCutoffProfile d scale tangent v
          (x + u / scale) - G u * postKickPopulationGaussianHardCutoffProfile d scale
          tangent v x) ∂(volume.restrict (Icc (-U) U))) =
      ∫ u, (K u * postKickPopulationGaussianParametrixProfile scale tangent v
          (x + u / scale) - G u * postKickPopulationGaussianParametrixProfile scale
          tangent v x) ∂(volume.restrict (Icc (-U) U)) := by
  have hx0 : postKickPopulationGaussianHardCutoffProfile d scale tangent v x =
      postKickPopulationGaussianParametrixProfile scale tangent v x := by
    simpa only [zero_div, add_zero] using
      (postKickPopulationGaussianHardCutoffProfile_add_div_eq
        hscale hx (by simpa using hU) hwindow (u := 0) (tangent := tangent) (v := v))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [postKickPopulationGaussianHardCutoffProfile_add_div_eq
    hscale hx (abs_le.mpr hu) hwindow, hx0]

#print axioms integral_local_hardCutoffProfile_error_eq_uncut

/-- The local affine-profile error estimate with the literal hard cutoff.
The interior-window hypotheses eliminate the cutoff pointwise on the
restricted integration domain, so the right-hand side is unchanged. -/
theorem abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le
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
    let G0 : ℝ → ℝ :=
      postKickPopulationTangentGaussianKernel scale (tangent x)
    let G1 : ℝ → ℝ := fun u ↦ Real.exp (-((‖tangent x‖ ^ 2 /
      (12 * (r : ℝ) * scale ^ 2)) * u ^ 2))
    let p : ℝ → ℝ := fun u ↦
      postKickPopulationGaussianHardCutoffProfile d scale tangent
        (fun y ↦ a + b * target.eval y) (x + u / scale)
    let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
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
  let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianHardCutoffProfile
    d scale tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
    (fun y ↦ a + b * target.eval y) x
  let q : ℝ → ℝ := fun u ↦ postKickPopulationGaussianParametrixProfile
    scale tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let q0 := postKickPopulationGaussianParametrixProfile scale tangent
    (fun y ↦ a + b * target.eval y) x
  have hd : 0 ≤ d := by
    have hUdiv : 0 ≤ U / scale := div_nonneg hU hscale.le
    exact hUdiv.trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2]
  have hleft : U / scale ≤ x + 1 := by
    linarith [hxInterior.1, hwindow, hd]
  have hright : U / scale ≤ 1 - x := by
    linarith [hxInterior.2, hwindow, hd]
  have hp0 : p0 = q0 := by
    simpa only [p0, q0, zero_div, add_zero] using
      (postKickPopulationGaussianHardCutoffProfile_add_div_eq
        (r := r) (d := d) (scale := scale) (U := U) (x := x) (u := 0)
        (tangent := tangent) (v := fun y ↦ a + b * target.eval y)
        hscale hxInterior (by simpa using hU) hwindow)
  have hp0Literal :
      postKickPopulationGaussianHardCutoffProfile d scale tangent
          (fun y ↦ a + b * target.eval y) x =
        postKickPopulationGaussianParametrixProfile scale tangent
          (fun y ↦ a + b * target.eval y) x := by
    simpa only [p0, q0] using hp0
  have hpq : ∀ᵐ u ∂(volume.restrict (Icc (-U) U)), p u = q u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have huAbs : |u| ≤ U := (abs_le).2 hu
    exact postKickPopulationGaussianHardCutoffProfile_add_div_eq
      (r := r) (d := d) (scale := scale) (U := U) (x := x) (u := u)
      (tangent := tangent) (v := fun y ↦ a + b * target.eval y)
      hscale hxInterior huAbs hwindow
  have hintegral :
      (∫ u, (K u * p u - G0 u * p0) ∂(volume.restrict (Icc (-U) U))) =
        ∫ u, (K u * q u - G0 u * q0) ∂(volume.restrict (Icc (-U) U)) := by
    apply integral_congr_ae
    filter_upwards [hpq] with u hu
    rw [hu, hp0]
  have hmain := abs_integral_postKickPopulation_local_affineProfile_error_le
    (a := a) (b := b)
      hr B A W H hB hA hW hH z hz target expansion hlower hupper hscale hU
      hzLower hzUpper hx hleft hright hcalibration
  dsimp only at hmain
  change |(∫ u, (K u * p u - G0 u * p0)
      ∂(volume.restrict (Icc (-U) U)))| ≤ _
  rw [hintegral, hp0Literal]
  simpa only [tangent, Theta, tangentLipschitz, C1, M, C2, K, G0, G1, q, q0]
    using hmain

end

end MMNNTrain
