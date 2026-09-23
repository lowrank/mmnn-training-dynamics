import MMNNTrain.InitializationPostKickPopulationGaussianCovarianceTwoSidedTangentChord
import MMNNTrain.InitializationPostKickPopulationGaussianWeightedTangentComparison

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
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let tangent := initializationPostFirstKickTangentVector target expansion z x
  let Theta := hiddenCurve (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval)
      (etaKick n r expansion))
  let E := (M * (u / scale) ^ 2) *
    (2 * |u / scale| * ‖tangent‖ + M * (u / scale) ^ 2)
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg (Nat.cast_nonneg n)
        (postFirstKickHiddenWeightCoordinateUpper_nonneg
          n r B A W H target expansion hB hA hW hH))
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
      (u / scale) ^ 2 * ‖tangent‖ ^ 2| ≤ E := by
    dsimp only [Theta, tangent, E, M]
    exact abs_postFirstKickHiddenCurveChordSq_sub_scaled_tangent_sq_le
      B A W H hB hA hW hH z hz target expansion scale u hx hy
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

end

end MMNNTrain
