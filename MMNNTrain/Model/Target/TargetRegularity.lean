import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Regularity facts for the fixed trigonometric target used by the MMNN theorem.

All results here are direct finite-sum consequences of Mathlib's continuity
and compact-interval integrability theorems.  Keeping this module small lets
later population-loss arguments use the target without reproving analysis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Evaluation of a fixed real trigonometric polynomial is continuous. -/
theorem continuous_eval (target : RealTrigPolynomial) : Continuous target.eval := by
  unfold eval
  fun_prop

/-- Evaluation is continuous on every subset of the source line. -/
theorem continuousOn_eval (target : RealTrigPolynomial) (s : Set ℝ) :
    ContinuousOn target.eval s :=
  target.continuous_eval.continuousOn

/-- The coefficient `ℓ¹` norm uniformly bounds trigonometric evaluation. -/
theorem norm_eval_le_coefficient_sum (target : RealTrigPolynomial) (x : ℝ) :
    ‖target.eval x‖ ≤
      (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ := by
  unfold eval
  calc
    ‖(∑ k, target.cosine k * Real.cos (Real.pi * (k : ℝ) * x)) +
        ∑ k, target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x)‖ ≤
        ‖∑ k, target.cosine k * Real.cos (Real.pi * (k : ℝ) * x)‖ +
          ‖∑ k, target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x)‖ :=
      norm_add_le _ _
    _ ≤ (∑ k, ‖target.cosine k * Real.cos (Real.pi * (k : ℝ) * x)‖) +
          ∑ k, ‖target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x)‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ := by
      gcongr with k
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_cos_le_one _)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_sin_le_one _)

/-- A fixed trigonometric target is integrable on the manuscript's source
interval with respect to Lebesgue measure. -/
theorem integrableOn_eval_Icc (target : RealTrigPolynomial) :
    IntegrableOn target.eval (Set.Icc (-1 : ℝ) 1) volume :=
  target.continuous_eval.integrableOn_Icc

/-- A fixed trigonometric target is integrable for the normalized source
measure. -/
theorem integrable_eval_normalizedIntervalMeasure (target : RealTrigPolynomial) :
    Integrable target.eval normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact target.integrableOn_eval_Icc.smul_measure (by norm_num)

/-- The square of a fixed trigonometric target is integrable for the
normalized source measure. -/
theorem integrable_eval_sq_normalizedIntervalMeasure (target : RealTrigPolynomial) :
    Integrable (fun x => target.eval x ^ 2) normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (target.continuous_eval.pow 2).integrableOn_Icc.smul_measure (by norm_num)

end RealTrigPolynomial

end

end MMNNTrain
