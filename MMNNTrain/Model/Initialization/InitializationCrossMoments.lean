import MMNNTrain.Model.Initialization.InitializationIndependence
import MMNNTrain.Model.Initialization.InitializationMoments
import Mathlib.Probability.Independence.Integration

/-!
Exact cross moments for a row of initialized outer Gaussian weights.

These are finite-product consequences: distinct row entries are independent
and centered, while a diagonal entry has its prescribed Gaussian variance.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- Distinct entries in a fixed initialized outer-weight row have zero product
expectation. -/
theorem initialization_outerWeight_cross_moment_zero
    (n r : ℕ) (k : Fin n) {i j : Fin r} (hij : i ≠ j) :
    ∫ z, z (.outerWeight k i : InitializationCoordinate n r) *
      z (.outerWeight k j : InitializationCoordinate n r)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  have htags : (.outerWeight k i : InitializationCoordinate n r) ≠ .outerWeight k j := by
    intro h
    apply hij
    injection h
  have hIndep := initialization_indepFun n r htags
  calc
    (∫ z, z (.outerWeight k i : InitializationCoordinate n r) *
        z (.outerWeight k j : InitializationCoordinate n r)
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))) =
        (∫ z, z (.outerWeight k i : InitializationCoordinate n r)
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))) *
        ∫ z, z (.outerWeight k j : InitializationCoordinate n r)
          ∂(initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)) := by
      simpa only [Pi.mul_apply] using hIndep.integral_mul_eq_mul_integral
        (measurable_pi_apply _).aestronglyMeasurable
        (measurable_pi_apply _).aestronglyMeasurable
    _ = 0 := by
      rw [initialization_outerWeight_mean n r k i,
        initialization_outerWeight_mean n r k j]
      norm_num

/-- The diagonal second moment of an initialized outer-weight coordinate is
its exact Gaussian variance `(3r)⁻¹`. -/
theorem initialization_outerWeight_second_moment
    (n r : ℕ) (k : Fin n) (i : Fin r) :
    ∫ z, z (.outerWeight k i : InitializationCoordinate n r) ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = (outerWeightVariance r : ℝ) := by
  have hVariance : Var[Function.eval (.outerWeight k i : InitializationCoordinate n r);
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] =
      ∫ z, (Function.eval (.outerWeight k i : InitializationCoordinate n r) z) ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) :=
    variance_of_integral_eq_zero (measurable_pi_apply _).aemeasurable
      (initialization_outerWeight_mean n r k i)
  calc
    (∫ z, z (.outerWeight k i : InitializationCoordinate n r) ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))) =
        Var[Function.eval (.outerWeight k i : InitializationCoordinate n r);
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))] := hVariance.symm
    _ = (outerWeightVariance r : ℝ) := initialization_outerWeight_variance n r k i

end

end MMNNTrain
