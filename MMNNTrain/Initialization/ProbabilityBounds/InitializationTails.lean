import MMNNTrain.Model.Initialization.InitializationMoments
import Mathlib.Probability.Moments.SubGaussian

/-!
One-coordinate Gaussian tail bounds for the actual finite-product
initialization.  These are exact Mathlib sub-Gaussian transfers through the
proved coordinate laws; they intentionally stop before the high-dimensional
and conditional concentration estimates in the manuscript.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory
open scoped NNReal

noncomputable section

/-- A centered real Gaussian is sub-Gaussian with its variance parameter. -/
theorem hasSubgaussianMGF_id_centeredGaussian (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ => x) v (gaussianReal 0 v) := by
  constructor
  · intro t
    simpa using (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
  · intro t
    rw [mgf_fun_id_gaussianReal]
    simp

/-- An outer-weight coordinate is sub-Gaussian with the source variance. -/
theorem initialization_outerWeight_hasSubgaussianMGF (n r : ℕ)
    (k : Fin n) (i : Fin r) :
    HasSubgaussianMGF (Function.eval (.outerWeight k i : InitializationCoordinate n r))
      (outerWeightVariance r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply (HasSubgaussianMGF.id_map_iff
    (initialization_outerWeight_hasLaw n r k i).aemeasurable).mp
  rw [(initialization_outerWeight_hasLaw n r k i).map_eq]
  exact hasSubgaussianMGF_id_centeredGaussian (outerWeightVariance r)

/-- A trainable output-amplitude coordinate is sub-Gaussian with the source
variance. -/
theorem initialization_outputAmplitude_hasSubgaussianMGF (n r : ℕ) (k : Fin n) :
    HasSubgaussianMGF (Function.eval (.outputAmplitude k : InitializationCoordinate n r))
      (trainableVariance n)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply (HasSubgaussianMGF.id_map_iff
    (initialization_outputAmplitude_hasLaw n r k).aemeasurable).mp
  rw [(initialization_outputAmplitude_hasLaw n r k).map_eq]
  exact hasSubgaussianMGF_id_centeredGaussian (trainableVariance n)

/-- The exact one-sided Gaussian upper-tail estimate for an initialized
outer-weight coordinate. -/
theorem initialization_outerWeight_measure_ge_le (n r : ℕ)
    (k : Fin n) (i : Fin r) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ z (.outerWeight k i)} ≤
      Real.exp (-ε ^ 2 / (2 * (outerWeightVariance r : ℝ))) :=
  (initialization_outerWeight_hasSubgaussianMGF n r k i).measure_ge_le hε

/-- The exact one-sided Gaussian upper-tail estimate for an initialized
output-amplitude coordinate. -/
theorem initialization_outputAmplitude_measure_ge_le (n r : ℕ)
    (k : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ z (.outputAmplitude k)} ≤
      Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) :=
  (initialization_outputAmplitude_hasSubgaussianMGF n r k).measure_ge_le hε

end

end MMNNTrain
