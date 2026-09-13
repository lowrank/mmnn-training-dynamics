import MMNNTrain.InitializationMarginals
import MMNNTrain.PhaseLaw

/-!
The full-period phase covariance transferred from its scalar marginal to an
actual coordinate of the finite-product initialization.  This is the exact
one-coordinate averaging step used before the later conditional/shell
analysis.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- Averaging one actual initialized outer phase gives the exact sine-feature
covariance kernel. -/
theorem initialization_outerBias_sin_add_mul_sin_add_integral (n r : ℕ)
    (k : Fin n) (a b : ℝ) :
    (∫ z, Real.sin (a + z (.outerBias k : InitializationCoordinate n r)) *
      Real.sin (b + z (.outerBias k : InitializationCoordinate n r))
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))) =
      Real.cos (a - b) / 2 := by
  let f : ℝ → ℝ := fun φ => Real.sin (a + φ) * Real.sin (b + φ)
  calc
    (∫ z, Real.sin (a + z (.outerBias k : InitializationCoordinate n r)) *
        Real.sin (b + z (.outerBias k : InitializationCoordinate n r))
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))) =
        ∫ φ, f φ ∂fullPeriodUniformMeasure := by
          simpa only [f, Function.comp_apply] using
            (initialization_outerBias_hasLaw n r k).integral_comp
              ((by fun_prop : AEStronglyMeasurable f fullPeriodUniformMeasure))
    _ = Real.cos (a - b) / 2 :=
      integral_sin_add_mul_sin_add_fullPeriodUniformMeasure a b

end

end MMNNTrain
