import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordProfileMean
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfile

/-!
The diagonal Gaussian product factor at its exact deterministic profile center.

After the finite profile mean is normalized, both initialization variances
cancel explicitly.  The remaining factor is the elementary diagonal product
whose exponential limit is the next analytic step.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The common two-uniform-coordinate squared sine-chord expectation is
nonnegative. -/
theorem uniformSineChordSqMean_nonneg (x y : ℝ) :
    0 ≤ uniformSineChordSqMean x y := by
  unfold uniformSineChordSqMean
  exact integral_nonneg fun u ↦ sq_nonneg _

/-- At positive diagonal width, the profile factor evaluated at its exact
finite mean is the displayed elementary product. -/
theorem initializationUniformFixedBlockGaussianChordProfileFactor_profileMean_eq
    {t : ℕ} (ht : t ≠ 0) (x y : ℝ) :
    initializationUniformFixedBlockGaussianChordProfileFactor t t
      (initializationUniformFixedBlockHiddenChordProfileMean t t x y) =
      (Real.sqrt (1 + uniformSineChordSqMean x y / (9 * (t : ℝ))))⁻¹ ^ t / 2 := by
  let q : ℝ := uniformSineChordSqMean x y
  have hq : 0 ≤ q := uniformSineChordSqMean_nonneg x y
  have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hvariance : (Real.toNNReal ((trainableVariance t : ℝ) *
      initializationUniformFixedBlockHiddenChordProfileMean t t x y) : ℝ) = q / 3 := by
    rw [initializationUniformFixedBlockHiddenChordProfileMean_eq_width_mul,
      trainableVariance_coe]
    have hscaled : 1 / (3 * (t : ℝ)) * ((t : ℝ) * q) = q / 3 := by
      field_simp [htReal]
    rw [hscaled, Real.coe_toNNReal]
    exact div_nonneg hq (by norm_num)
  unfold initializationUniformFixedBlockGaussianChordProfileFactor
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hvariance,
    outerWeightVariance_coe]
  congr 4
  field_simp [htReal]
  ring

end

end MMNNTrain
