import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceTwoSidedTangentChord
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianWeightedTangentComparison

/-!
# Concrete weighted local-kernel error

This module combines the literal two-sided chord Taylor estimate with the
Gaussian-weighted exponential comparison.  A single displayed calibration
ensures that the Taylor remainder is at most half the tangent chord, exactly
as in the manuscript, and the result has the weighted quadratic form needed
for Gaussian-moment integration.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The coefficient multiplying `|u|²` in the local nonlinear-kernel error. -/
def postKickPopulationLocalKernelErrorCoefficient
    (r : ℕ) (scale M T U : ℝ) : ℝ :=
  (M / (6 * (r : ℝ) * scale ^ 2)) *
    (2 * (U / scale) * T + M * (U / scale) ^ 2)

theorem postKickPopulationLocalKernelErrorCoefficient_nonneg
    {r : ℕ} (hr : r ≠ 0) {scale M T U : ℝ}
    (hscale : 0 < scale) (hM : 0 ≤ M) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    0 ≤ postKickPopulationLocalKernelErrorCoefficient r scale M T U := by
  unfold postKickPopulationLocalKernelErrorCoefficient
  positivity

/-- Weighted Gaussian local error with an arbitrary calibrated Taylor
majorant, allowing the sharp tube remainder in place of a width cap. -/
theorem abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_chordError
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ)
    (tangent : EuclideanSpace ℝ (Fin r)) {scale L M T U u x : ℝ}
    (hscale : 0 < scale) (hL : 0 ≤ L) (hM : 0 ≤ M) (_hT : 0 ≤ T)
    (hU : 0 ≤ U) (hu : |u| ≤ U)
    (htangentLower : L ≤ ‖tangent‖) (htangentUpper : ‖tangent‖ ≤ T)
    (hcalibration : M * (2 * (U / scale) * T + M * (U / scale) ^ 2) ≤ L ^ 2 / 2)
    (hchordError : |postKickHiddenCurveChordSq r Theta x (x + u / scale) -
      (u / scale) ^ 2 * ‖tangent‖ ^ 2| ≤
      (M * (u / scale) ^ 2) * (2 * |u / scale| * ‖tangent‖ + M * (u / scale) ^ 2)) :
    |2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale tangent u| ≤
      postKickPopulationLocalKernelErrorCoefficient r scale M T U * |u| ^ 2 *
        Real.exp (-((‖tangent‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
  let E := (M * (u / scale) ^ 2) *
    (2 * |u / scale| * ‖tangent‖ + M * (u / scale) ^ 2)
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have huScale : |u / scale| ≤ U / scale := by
    rw [abs_div, abs_of_pos hscale]
    exact div_le_div_of_nonneg_right hu hscale.le
  have huScaleSq : (u / scale) ^ 2 ≤ (U / scale) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) huScale 2
  have hbracket :
      2 * |u / scale| * ‖tangent‖ + M * (u / scale) ^ 2 ≤
        2 * (U / scale) * T + M * (U / scale) ^ 2 := by
    apply add_le_add
    · exact mul_le_mul
        (mul_le_mul_of_nonneg_left huScale (by norm_num)) htangentUpper
        (norm_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_left huScaleSq hM
  have hE : |postKickHiddenCurveChordSq r Theta x (x + u / scale) -
      (u / scale) ^ 2 * ‖tangent‖ ^ 2| ≤ E := hchordError
  have hE_nonneg : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hEupper : E ≤
      (u / scale) ^ 2 *
        (M * (2 * (U / scale) * T + M * (U / scale) ^ 2)) := by
    dsimp only [E]
    calc
      (M * (u / scale) ^ 2) *
          (2 * |u / scale| * ‖tangent‖ + M * (u / scale) ^ 2) ≤
          (M * (u / scale) ^ 2) *
            (2 * (U / scale) * T + M * (U / scale) ^ 2) := by
        gcongr
      _ = (u / scale) ^ 2 *
          (M * (2 * (U / scale) * T + M * (U / scale) ^ 2)) := by ring
  have hrelative : E ≤ (u / scale) ^ 2 * ‖tangent‖ ^ 2 / 2 := by
    calc
      E ≤ (u / scale) ^ 2 *
          (M * (2 * (U / scale) * T + M * (U / scale) ^ 2)) := hEupper
      _ ≤ (u / scale) ^ 2 * (L ^ 2 / 2) := by
        gcongr
      _ ≤ (u / scale) ^ 2 * (‖tangent‖ ^ 2 / 2) := by
        gcongr
      _ = (u / scale) ^ 2 * ‖tangent‖ ^ 2 / 2 := by ring
  have hweighted :=
    abs_postKickGaussianKernel_sub_tangentKernel_le_weighted_of_chordSq
      hr scale hscale.ne' Theta tangent x u E hE_nonneg hE hrelative
  have hcoefficient : E / (6 * (r : ℝ)) ≤
      postKickPopulationLocalKernelErrorCoefficient r scale M T U * |u| ^ 2 := by
    calc
      E / (6 * (r : ℝ)) ≤
          ((u / scale) ^ 2 *
            (M * (2 * (U / scale) * T + M * (U / scale) ^ 2))) /
              (6 * (r : ℝ)) :=
        div_le_div_of_nonneg_right hEupper (by positivity)
      _ = postKickPopulationLocalKernelErrorCoefficient r scale M T U * |u| ^ 2 := by
        unfold postKickPopulationLocalKernelErrorCoefficient
        rw [sq_abs]
        field_simp [hscale.ne', ne_of_gt hrPos]
  calc
    |2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale tangent u| ≤
      (E / (6 * (r : ℝ))) *
        Real.exp (-((‖tangent‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) :=
      hweighted
    _ ≤ (postKickPopulationLocalKernelErrorCoefficient r scale M T U * |u| ^ 2) *
        Real.exp (-((‖tangent‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
      gcongr
    _ = postKickPopulationLocalKernelErrorCoefficient r scale M T U * |u| ^ 2 *
        Real.exp (-((‖tangent‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := rfl

#print axioms abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_chordError

/-- Literal local error for the post-first-kick hidden curve.  The calibration
is the precise finite-scale version of `R ≤ z₀/2` in the LaTeX proof. -/
theorem abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {scale L T U u x : ℝ} (hscale : 0 < scale)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hU : 0 ≤ U) (hu : |u| ≤ U)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : x + u / scale ∈ Icc (-1 : ℝ) 1)
    (htangentLower : L ≤
      ‖initializationPostFirstKickTangentVector target expansion z x‖)
    (htangentUpper :
      ‖initializationPostFirstKickTangentVector target expansion z x‖ ≤ T)
    (hcalibration :
      let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
      M * (2 * (U / scale) * T + M * (U / scale) ^ 2) ≤ L ^ 2 / 2) :
    |2 * postKickPopulationGaussianCovarianceKernel r
          (hiddenCurve (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion))) x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale
          (initializationPostFirstKickTangentVector target expansion z x) u| ≤
      postKickPopulationLocalKernelErrorCoefficient r scale
          (2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
            postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion))
          T U * |u| ^ 2 *
        Real.exp (-((
          ‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2 /
            (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
  have hM : 0 ≤ 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg (Nat.cast_nonneg n)
        (postFirstKickHiddenWeightCoordinateUpper_nonneg
          n r B A W H target expansion hB hA hW hH))
  exact abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_chordError
    hr _ _ hscale hL hM hT hU hu htangentLower htangentUpper hcalibration
    (abs_postFirstKickHiddenCurveChordSq_sub_scaled_tangent_sq_le
      B A W H hB hA hW hH z hz target expansion scale u hx hy)

/-- The sharp tangent Lipschitz bound feeds the weighted local Gaussian
error directly, without a width-dependent second-derivative majorant. -/
theorem abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_tangentLipschitz
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) {scale L M T U u x : ℝ}
    (hscale : 0 < scale) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hu : |u| ≤ U)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : x + u / scale ∈ Icc (-1 : ℝ) 1)
    (hlip : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖initializationPostFirstKickTangentVector target expansion z t -
          initializationPostFirstKickTangentVector target expansion z s‖ ≤ M * |t - s|)
    (htangentLower : L ≤ ‖initializationPostFirstKickTangentVector target expansion z x‖)
    (htangentUpper : ‖initializationPostFirstKickTangentVector target expansion z x‖ ≤ T)
    (hcalibration : M * (2 * (U / scale) * T + M * (U / scale) ^ 2) ≤ L ^ 2 / 2) :
    |2 * postKickPopulationGaussianCovarianceKernel r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) (etaKick n r expansion)))
          x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale
          (initializationPostFirstKickTangentVector target expansion z x) u| ≤
      postKickPopulationLocalKernelErrorCoefficient r scale M T U * |u| ^ 2 *
        Real.exp (-((‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2 /
          (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
  apply abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_chordError
    hr _ _ hscale hL hM hT hU hu htangentLower htangentUpper hcalibration
  simpa only [add_sub_cancel_left] using
    abs_postFirstKickHiddenCurveChordSq_sub_tangent_sq_le_of_tangentLipschitz
      target expansion z hM hx hy hlip

#print axioms abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted
#print axioms abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_tangentLipschitz

end

end MMNNTrain
