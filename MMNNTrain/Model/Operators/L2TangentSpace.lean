import MMNNTrain.Model.Calculus.ResidualRegularity
import Mathlib.MeasureTheory.Function.L2Space

/-!
The actual `L²` realization of a continuous MMNN residual on the normalized
source interval.  This is the concrete Hilbert space in which the source
paper's entry filter will eventually act; no spectral assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A continuous MMNN residual belongs to the concrete normalized `L²`
space. -/
theorem residualMemLpTwo {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    MemLp (residual fixed parameters target) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_residual fixed parameters htarget).aestronglyMeasurable]
  exact integrable_residual_sq_normalizedIntervalMeasure fixed parameters htarget

/-- The residual as an element of the actual normalized source `L²` space. -/
def residualL2 {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) : Lp ℝ 2 normalizedIntervalMeasure :=
  (residualMemLpTwo fixed parameters htarget).toLp
    (residual fixed parameters target)

/-- The `L²` representative agrees almost everywhere with the pointwise
residual used by the finite-width network. -/
theorem residualL2_coeFn_ae {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    residualL2 fixed parameters htarget =ᵐ[normalizedIntervalMeasure]
      residual fixed parameters target :=
  (residualMemLpTwo fixed parameters htarget).coeFn_toLp

/-- The concrete `L²` inner square is the pre-existing population squared
norm of the pointwise residual. -/
theorem residualL2_inner_self_eq_populationNormSq {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    inner ℝ (residualL2 fixed parameters htarget)
      (residualL2 fixed parameters htarget) =
      populationNormSq (residual fixed parameters target) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [residualL2_coeFn_ae fixed parameters htarget] with x hx
  rw [hx]
  rw [Real.inner_apply]
  ring

/-- The source loss is half the squared norm of the actual normalized
residual in `L²`. -/
theorem residualL2_inner_self_eq_two_populationLoss {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    inner ℝ (residualL2 fixed parameters htarget)
      (residualL2 fixed parameters htarget) =
      2 * populationLoss fixed parameters target := by
  rw [residualL2_inner_self_eq_populationNormSq fixed parameters htarget]
  unfold populationLoss
  ring

end

end MMNNTrain
