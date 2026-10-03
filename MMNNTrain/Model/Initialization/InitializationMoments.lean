import MMNNTrain.Model.Initialization.InitializationMarginals

/-!
First and second moments of the Gaussian coordinates in the actual finite
product initialization.  These are direct consequences of Mathlib's law,
mean, and variance theorems, kept separate from the genuinely quantitative
concentration estimates still required by the manuscript.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The output-bias coordinate has its prescribed centered Gaussian law. -/
theorem initialization_outputBias_hasLaw (n r : ℕ) :
    HasLaw (Function.eval (.outputBias : InitializationCoordinate n r))
      (gaussianReal 0 (trainableVariance n))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasLaw (Function.eval (.outputBias : InitializationCoordinate n r))
    (trainableGaussian n : Measure ℝ)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
  exact initializationCoordinate_hasLaw n r .outputBias

/-- A hidden-bias coordinate has its prescribed centered Gaussian law. -/
theorem initialization_hiddenBias_hasLaw (n r : ℕ) (i : Fin r) :
    HasLaw (Function.eval (.hiddenBias i : InitializationCoordinate n r))
      (gaussianReal 0 (trainableVariance n))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasLaw (Function.eval (.hiddenBias i : InitializationCoordinate n r))
    (trainableGaussian n : Measure ℝ)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
  exact initializationCoordinate_hasLaw n r (.hiddenBias i)

/-- A hidden-weight coordinate has its prescribed centered Gaussian law. -/
theorem initialization_hiddenWeight_hasLaw (n r : ℕ) (i : Fin r) (j : Fin n) :
    HasLaw (Function.eval (.hiddenWeight i j : InitializationCoordinate n r))
      (gaussianReal 0 (trainableVariance n))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasLaw (Function.eval (.hiddenWeight i j : InitializationCoordinate n r))
    (trainableGaussian n : Measure ℝ)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
  exact initializationCoordinate_hasLaw n r (.hiddenWeight i j)

/-- Every initialized outer Gaussian coordinate has mean zero. -/
theorem initialization_outerWeight_mean (n r : ℕ) (k : Fin n) (i : Fin r) :
    ∫ z, z (.outerWeight k i : InitializationCoordinate n r)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  rw [(initialization_outerWeight_hasLaw n r k i).integral_eq]
  simp

/-- The initialized outer Gaussian coordinate has exactly the manuscript
variance `(3r)⁻¹`, in Mathlib's `NNReal` variance convention. -/
theorem initialization_outerWeight_variance (n r : ℕ) (k : Fin n) (i : Fin r) :
    Var[Function.eval (.outerWeight k i : InitializationCoordinate n r);
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] = outerWeightVariance r := by
  calc
    Var[Function.eval (.outerWeight k i : InitializationCoordinate n r);
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] =
        Var[id; gaussianReal 0 (outerWeightVariance r)] :=
      (initialization_outerWeight_hasLaw n r k i).variance_eq
    _ = outerWeightVariance r := variance_id_gaussianReal

/-- Every initially trainable Gaussian coordinate has mean zero. -/
theorem initialization_outputAmplitude_mean (n r : ℕ) (k : Fin n) :
    ∫ z, z (.outputAmplitude k : InitializationCoordinate n r)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  rw [(initialization_outputAmplitude_hasLaw n r k).integral_eq]
  simp

/-- The output-amplitude coordinate has exactly the manuscript variance
`(3n)⁻¹`.  The same result can be transferred to the other trainable blocks
from their `HasLaw` facts above. -/
theorem initialization_outputAmplitude_variance (n r : ℕ) (k : Fin n) :
    Var[Function.eval (.outputAmplitude k : InitializationCoordinate n r);
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] = trainableVariance n := by
  calc
    Var[Function.eval (.outputAmplitude k : InitializationCoordinate n r);
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] =
        Var[id; gaussianReal 0 (trainableVariance n)] :=
      (initialization_outputAmplitude_hasLaw n r k).variance_eq
    _ = trainableVariance n := variance_id_gaussianReal

end

end MMNNTrain
