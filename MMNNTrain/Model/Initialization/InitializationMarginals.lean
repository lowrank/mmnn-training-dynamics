import MMNNTrain.Model.Initialization.Initialization

/-!
Verified one-coordinate marginals of the manuscript initialization product
space.  These use `MeasureTheory.measurePreserving_eval` through
`initializationCoordinate_measurePreserving`; no independence predicate is
postulated here.  Pairwise/product-event statements can later be derived
directly from `Measure.pi_pi` when a specific event is needed.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- Every coordinate projection maps the initialization product law to its
selected marginal measure. -/
theorem initializationCoordinate_map_eq (n r : ℕ)
    (i : InitializationCoordinate n r) :
    Measure.map (Function.eval i)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      (initializationMarginal n r i : Measure ℝ) :=
  (initializationCoordinate_measurePreserving n r i).map_eq

/-- An inner frequency coordinate has the continuous uniform law on
`[-1,1]`. -/
theorem initialization_innerFrequency_map_eq (n r : ℕ) (j : Fin n) :
    Measure.map (Function.eval (.innerFrequency j : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      normalizedIntervalMeasure := by
  change Measure.map (Function.eval (.innerFrequency j : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      (unitIntervalUniform : Measure ℝ)
  exact initializationCoordinate_map_eq n r (.innerFrequency j)

/-- An outer phase coordinate has the continuous uniform law on the full
period `[-π,π]`. -/
theorem initialization_outerBias_map_eq (n r : ℕ) (k : Fin n) :
    Measure.map (Function.eval (.outerBias k : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      fullPeriodUniformMeasure := by
  change Measure.map (Function.eval (.outerBias k : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      (fullPeriodUniform : Measure ℝ)
  exact initializationCoordinate_map_eq n r (.outerBias k)

/-- An outer matrix coordinate has Mathlib's centered Gaussian law with
variance `(3r)⁻¹`. -/
theorem initialization_outerWeight_map_eq (n r : ℕ) (k : Fin n) (i : Fin r) :
    Measure.map (Function.eval (.outerWeight k i : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      gaussianReal 0 (outerWeightVariance r) := by
  change Measure.map (Function.eval (.outerWeight k i : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      (outerWeightGaussian r : Measure ℝ)
  exact initializationCoordinate_map_eq n r (.outerWeight k i)

/-- An initially trainable output amplitude has Mathlib's centered Gaussian
law with variance `(3n)⁻¹`. -/
theorem initialization_outputAmplitude_map_eq (n r : ℕ) (k : Fin n) :
    Measure.map (Function.eval (.outputAmplitude k : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      gaussianReal 0 (trainableVariance n) := by
  change Measure.map (Function.eval (.outputAmplitude k : InitializationCoordinate n r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      (trainableGaussian n : Measure ℝ)
  exact initializationCoordinate_map_eq n r (.outputAmplitude k)

/-- The four representative source marginals can equivalently be recorded as
`HasLaw` facts, suitable for Mathlib expectation and variance APIs. -/
theorem initialization_innerFrequency_hasLaw (n r : ℕ) (j : Fin n) :
    HasLaw (Function.eval (.innerFrequency j : InitializationCoordinate n r))
      normalizedIntervalMeasure
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  refine ⟨?_, initialization_innerFrequency_map_eq n r j⟩
  exact (measurable_pi_apply _).aemeasurable

theorem initialization_outerBias_hasLaw (n r : ℕ) (k : Fin n) :
    HasLaw (Function.eval (.outerBias k : InitializationCoordinate n r))
      fullPeriodUniformMeasure
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  refine ⟨?_, initialization_outerBias_map_eq n r k⟩
  exact (measurable_pi_apply _).aemeasurable

theorem initialization_outerWeight_hasLaw (n r : ℕ) (k : Fin n) (i : Fin r) :
    HasLaw (Function.eval (.outerWeight k i : InitializationCoordinate n r))
      (gaussianReal 0 (outerWeightVariance r))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  refine ⟨?_, initialization_outerWeight_map_eq n r k i⟩
  exact (measurable_pi_apply _).aemeasurable

theorem initialization_outputAmplitude_hasLaw (n r : ℕ) (k : Fin n) :
    HasLaw (Function.eval (.outputAmplitude k : InitializationCoordinate n r))
      (gaussianReal 0 (trainableVariance n))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  refine ⟨?_, initialization_outputAmplitude_map_eq n r k⟩
  exact (measurable_pi_apply _).aemeasurable

end

end MMNNTrain
