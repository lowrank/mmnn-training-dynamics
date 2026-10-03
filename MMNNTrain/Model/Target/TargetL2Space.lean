import MMNNTrain.Model.Target.TargetExactPopulationNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
The concrete normalized `L²` realization of the fixed trigonometric target.
The exact finite Parseval formula is inherited from `TargetExactPopulationNorm`;
this file only places that pointwise target in the Hilbert space used by the
tangent-operator formulation.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A fixed trigonometric target belongs to the normalized source `L²` space. -/
theorem eval_memLpTwo (target : RealTrigPolynomial) :
    MemLp target.eval 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq target.continuous_eval.aestronglyMeasurable]
  exact target.integrable_eval_sq_normalizedIntervalMeasure

/-- The fixed target as an element of the concrete normalized source `L²` space. -/
def evalL2 (target : RealTrigPolynomial) : Lp ℝ 2 normalizedIntervalMeasure :=
  (target.eval_memLpTwo).toLp target.eval

/-- The `L²` target representative agrees almost everywhere with pointwise
trigonometric evaluation. -/
theorem evalL2_coeFn_ae (target : RealTrigPolynomial) :
    target.evalL2 =ᵐ[normalizedIntervalMeasure] target.eval :=
  target.eval_memLpTwo.coeFn_toLp

/-- The concrete `L²` inner square is the existing population squared norm. -/
theorem evalL2_inner_self_eq_populationNormSq (target : RealTrigPolynomial) :
    inner ℝ target.evalL2 target.evalL2 = populationNormSq target.eval := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [target.evalL2_coeFn_ae] with x hx
  rw [hx]
  rw [Real.inner_apply]
  ring

/-- Exact finite Parseval formula for the concrete normalized `L²` target. -/
theorem evalL2_inner_self_eq_coefficient_sq (target : RealTrigPolynomial) :
    inner ℝ target.evalL2 target.evalL2 = target.cosine 0 ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.cosine k.succ ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.sine k ^ 2 := by
  rw [target.evalL2_inner_self_eq_populationNormSq]
  exact target.populationNormSq_eval_eq_coefficient_sq

end RealTrigPolynomial

end

end MMNNTrain
