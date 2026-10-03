import MMNNTrain.Model.Calculus.NetworkL2OutputDecomposition

/-!
The exact normalized `L²` residual decomposition into the output bias, outer
feature synthesis, and fixed target.  This is algebra only and has no
covariance or ridge estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The trigonometric-target residual is exactly its output bias and outer
feature synthesis, minus the fixed target, in normalized `L²`. -/
theorem residualL2_eq_outputBias_smul_oneL2_add_synthesis_sub_evalL2 {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : RealTrigPolynomial) :
    residualL2 fixed parameters target.continuous_eval =
      parameters.outputBias • RealTrigPolynomial.oneL2 +
        outerFeatureSynthesis fixed parameters parameters.outputAmplitude - target.evalL2 := by
  rw [residualL2_eq_networkL2_sub_evalL2 fixed parameters target,
    networkL2_eq_outputBias_smul_oneL2_add_sum fixed parameters]
  rfl

end

end MMNNTrain
