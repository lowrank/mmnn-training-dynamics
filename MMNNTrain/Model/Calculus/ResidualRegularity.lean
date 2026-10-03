import MMNNTrain.Model.Target.TargetRegularity
import MMNNTrain.Model.Calculus.PopulationLoss

/-!
Continuity and compact-source integrability of the concrete MMNN residual.

The architecture is a finite composition of affine maps, finite sums, and
`sin`; Mathlib's continuity API therefore supplies these facts without any
model-specific analytic assumptions.  The results below are deliberately
stated for an arbitrary continuous target, so the trigonometric-target case
is obtained by `RealTrigPolynomial.continuous_eval`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Each fixed inner sine feature is continuous in the source variable. -/
theorem continuous_innerFeature {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) : Continuous (innerFeature fixed j) := by
  unfold innerFeature
  fun_prop

/-- Each coordinate of the learned hidden curve is continuous in the source
variable. -/
theorem continuous_hiddenCoordinate {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) :
    Continuous (hiddenCoordinate fixed trainable i) := by
  unfold hiddenCoordinate
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun j _ =>
    continuous_const.mul (continuous_innerFeature fixed j)

/-- The learned finite-dimensional hidden curve is coordinatewise continuous. -/
theorem continuous_hiddenCurve_apply {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) :
    Continuous (fun x => hiddenCurve fixed trainable x i) := by
  simpa only [hiddenCurve] using continuous_hiddenCoordinate fixed trainable i

/-- Each fixed outer affine phase is continuous in the source variable. -/
theorem continuous_outerPhase {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) :
    Continuous (outerPhase fixed trainable k) := by
  unfold outerPhase hiddenCurve
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_const.mul (continuous_hiddenCoordinate fixed trainable i)

/-- Each moving outer sine feature is continuous in the source variable. -/
theorem continuous_outerFeature {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) :
    Continuous (outerFeature fixed trainable k) := by
  unfold outerFeature
  exact Real.continuous_sin.comp (continuous_outerPhase fixed trainable k)

/-- The concrete MMNN network output is continuous in its one-dimensional
input. -/
theorem continuous_network {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) :
    Continuous (network fixed trainable) := by
  unfold network
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun k _ =>
    continuous_const.mul (continuous_outerFeature fixed trainable k)

/-- Subtracting a continuous target preserves continuity of the MMNN
residual. -/
theorem continuous_residual {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    Continuous (residual fixed trainable target) := by
  unfold residual
  exact (continuous_network fixed trainable).sub htarget

/-- The residual is integrable over the source interval for a continuous
target. -/
theorem integrableOn_residual_Icc {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    IntegrableOn (residual fixed trainable target) (Set.Icc (-1 : ℝ) 1) volume :=
  (continuous_residual fixed trainable htarget).integrableOn_Icc

/-- The residual is integrable for the normalized source measure. -/
theorem integrable_residual_normalizedIntervalMeasure {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Integrable (residual fixed trainable target) normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (integrableOn_residual_Icc fixed trainable htarget).smul_measure (by norm_num)

/-- The squared residual is integrable for the normalized source measure. -/
theorem integrable_residual_sq_normalizedIntervalMeasure {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Integrable (fun x => residual fixed trainable target x ^ 2)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact ((continuous_residual fixed trainable htarget).pow 2).integrableOn_Icc.smul_measure
    (by norm_num)

/-- The manuscript's trigonometric targets give an integrable MMNN residual
without a separate regularity hypothesis. -/
theorem integrable_residual_trig_normalizedIntervalMeasure {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (target : RealTrigPolynomial) :
    Integrable (residual fixed trainable target.eval) normalizedIntervalMeasure :=
  integrable_residual_normalizedIntervalMeasure fixed trainable target.continuous_eval

/-- The squared residual against a manuscript target is integrable for the
normalized source measure. -/
theorem integrable_residual_sq_trig_normalizedIntervalMeasure {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (target : RealTrigPolynomial) :
    Integrable (fun x => residual fixed trainable target.eval x ^ 2)
      normalizedIntervalMeasure :=
  integrable_residual_sq_normalizedIntervalMeasure fixed trainable target.continuous_eval

end

end MMNNTrain
