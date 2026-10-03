import MMNNTrain.Model.Calculus.PopulationLossCandidateTaylor
import MMNNTrain.Model.Calculus.PopulationLossSecondVariation

/-!
Affine-line population-loss calculus at every line time.  The identities here
make a later candidate-segment Hessian bound applicable at all fractions; no
such quantitative bound or Taylor inequality is asserted.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The exact population-loss second-variation integral at one affine-line
time. -/
def populationLossLineSecondVariationAlong {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (target : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2 +
    residual fixed (parameterPerturb parameters direction t) target x *
      networkSecondVariationAlong fixed parameters direction t x
      ∂normalizedIntervalMeasure

/-- Re-centering an affine line preserves its explicit loss derivative. -/
theorem populationLossLineDerivative_recenter {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (target : ℝ → ℝ) (t u : ℝ) :
    populationLossLineDerivative fixed parameters direction target (t + u) =
      populationLossLineDerivative fixed (parameterPerturb parameters direction t) direction
        target u := by
  unfold populationLossLineDerivative networkFirstVariationAlong
  rw [parameterPerturb_add]

/-- Re-centering an affine line preserves its literal second-variation
integral. -/
theorem populationLossLineSecondVariationAlong_recenter {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (t u : ℝ) :
    populationLossLineSecondVariationAlong fixed parameters direction target (t + u) =
      populationLossLineSecondVariationAlong fixed (parameterPerturb parameters direction t)
        direction target u := by
  unfold populationLossLineSecondVariationAlong networkFirstVariationAlong
    networkSecondVariationAlong
  rw [parameterPerturb_add]

/-- Population loss has its explicit line derivative at every affine-line
time, by recentering the established base-point derivative. -/
theorem hasDerivAt_populationLoss_parameterPerturb_along_line {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (t : ℝ) :
    HasDerivAt
      (fun u => populationLoss fixed (parameterPerturb parameters direction u) target)
      (populationLossLineDerivative fixed parameters direction target t) t := by
  have hscalar : HasDerivAt (fun u : ℝ => u - t) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const t
  have hbase := hasDerivAt_populationLoss_parameterPerturb_with_lineDerivative fixed
    (parameterPerturb parameters direction t) direction htarget
  have hcomposed := hbase.comp_of_eq t hscalar (by ring_nf)
  have hderivative :
      populationLossLineDerivative fixed parameters direction target t =
        populationLossLineDerivative fixed (parameterPerturb parameters direction t) direction
          target 0 := by
    simpa only [add_zero] using
      (populationLossLineDerivative_recenter fixed parameters direction target t 0)
  rw [show (fun u => populationLoss fixed (parameterPerturb parameters direction u) target) =
      fun u => populationLoss fixed
        (parameterPerturb (parameterPerturb parameters direction t) direction (u - t)) target by
          funext u
          rw [← parameterPerturb_add]
          congr 1
          ring_nf]
  rw [hderivative]
  simpa only [Function.comp_def, mul_one] using hcomposed

/-- The explicit population-loss line derivative has the literal
second-variation integral as its derivative at every line time. -/
theorem hasDerivAt_populationLossLineDerivative_along {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (t : ℝ) :
    HasDerivAt (populationLossLineDerivative fixed parameters direction target)
      (populationLossLineSecondVariationAlong fixed parameters direction target t) t := by
  have hscalar : HasDerivAt (fun u : ℝ => u - t) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const t
  have hbase := hasDerivAt_populationLossLineDerivative fixed
    (parameterPerturb parameters direction t) direction htarget
  have hcomposed := hbase.comp_of_eq t hscalar (by ring_nf)
  have hsecond :
      populationLossLineSecondVariationAlong fixed parameters direction target t =
        populationLossLineSecondVariation fixed (parameterPerturb parameters direction t) direction
          target := by
    simpa only [populationLossLineSecondVariationAlong, populationLossLineSecondVariation,
      parameterPerturb_zero, networkFirstVariationAlong_zero, add_zero] using
      (populationLossLineSecondVariationAlong_recenter fixed parameters direction target t 0)
  rw [show populationLossLineDerivative fixed parameters direction target =
      fun u => populationLossLineDerivative fixed (parameterPerturb parameters direction t)
        direction target (u - t) by
        funext u
        have htime : t + (u - t) = u := by ring_nf
        simpa only [htime] using
          (populationLossLineDerivative_recenter fixed parameters direction target t (u - t))]
  rw [hsecond]
  simpa only [Function.comp_def, mul_one] using hcomposed

end

end MMNNTrain
