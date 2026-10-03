import MMNNTrain.Model.Calculus.PopulationGradient
import MMNNTrain.Model.Calculus.PopulationLossDifferentiability

/-!
The concrete MMNN population gradient satisfies the project's trainable
gradient interface.  This closes the calculus bridge from exact simultaneous
updates to the population loss, while leaving quantitative trajectory
estimates to later modules.
-/

namespace MMNNTrain

noncomputable section

/-- For every continuous target, integrating the residual against the
pointwise tangent feature gives the actual Euclidean/Frobenius gradient of
the MMNN population loss. -/
theorem isPopulationGradientAt_populationGradient {n r : ℕ}
    (fixed : FixedParameters n r) (target : ℝ → ℝ)
    (parameters : TrainableParameters n r) (htarget : Continuous target) :
    IsPopulationGradientAt fixed target parameters
      (populationGradient fixed parameters target) := by
  intro direction
  simpa only [trainableInner_populationGradient fixed parameters direction htarget] using
    hasDerivAt_populationLoss_parameterPerturb fixed parameters direction htarget

/-- A trajectory satisfying the concrete coordinatewise update is exact
simultaneous GD for the population-gradient field. -/
theorem isExactSimultaneousGD_populationGradient_of_update {n r : ℕ}
    (fixed : FixedParameters n r) (target : ℝ → ℝ)
    (learningRate : ℕ → ℝ) (trajectory : ℕ → TrainableParameters n r)
    (hupdate : ∀ m, trajectory (m + 1) =
      simultaneousStep (trajectory m) (populationGradient fixed (trajectory m) target)
        (learningRate m)) :
    IsExactSimultaneousGD (fun parameters => populationGradient fixed parameters target)
      learningRate trajectory :=
  hupdate

end

end MMNNTrain
