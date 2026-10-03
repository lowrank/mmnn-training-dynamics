import MMNNTrain.Model.Operators.L2TangentSpace
import MMNNTrain.Model.Target.TargetL2Space

/-!
The exact normalized `L²` decomposition of a residual into its network and
target representatives.  This is a Hilbert-space translation of the pointwise
definition, with no analytic bound or approximation claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A concrete MMNN network output belongs to the normalized source `L²`
space. -/
theorem network_memLpTwo {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    MemLp (network fixed parameters) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_network fixed parameters).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_network fixed parameters).pow 2).integrableOn_Icc.smul_measure
    (by norm_num)

/-- The concrete MMNN network output as an element of the normalized source
`L²` space. -/
def networkL2 {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) : Lp ℝ 2 normalizedIntervalMeasure :=
  (network_memLpTwo fixed parameters).toLp (network fixed parameters)

/-- The `L²` network representative agrees almost everywhere with pointwise
network evaluation. -/
theorem networkL2_coeFn_ae {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    networkL2 fixed parameters =ᵐ[normalizedIntervalMeasure] network fixed parameters :=
  (network_memLpTwo fixed parameters).coeFn_toLp

/-- The concrete residual is exactly network minus target in normalized
`L²`. -/
theorem residualL2_eq_networkL2_sub_evalL2 {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : RealTrigPolynomial) :
    residualL2 fixed parameters target.continuous_eval =
      networkL2 fixed parameters - target.evalL2 := by
  rw [Lp.ext_iff]
  filter_upwards [residualL2_coeFn_ae fixed parameters target.continuous_eval,
    Lp.coeFn_sub (networkL2 fixed parameters) target.evalL2,
    networkL2_coeFn_ae fixed parameters, target.evalL2_coeFn_ae] with x hres hsub hnetwork htarget
  rw [hres, hsub]
  change residual fixed parameters target.eval x =
    (networkL2 fixed parameters : ℝ → ℝ) x - (target.evalL2 : ℝ → ℝ) x
  rw [hnetwork, htarget]
  rfl

end

end MMNNTrain
