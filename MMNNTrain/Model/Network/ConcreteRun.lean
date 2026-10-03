import MMNNTrain.Model.Calculus.PopulationGradientTheorem
import MMNNTrain.Model.Network.Run

/-!
The concrete scheduled MMNN experiment obtained by using the proved
population gradient in the exact simultaneous update.  This small wrapper
connects the generic trajectory API to the actual trigonometric-target loss.
-/

namespace MMNNTrain

noncomputable section

/-- A scheduled MMNN run whose update field is the concrete population
gradient.  The supplied trajectory equation is the only construction input. -/
def concreteScheduledMMNNRun {n r : ℕ} (fixed : FixedParameters n r)
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (trajectory : ℕ → TrainableParameters n r)
    (hupdate : ∀ m, trajectory (m + 1) =
      simultaneousStep (trajectory m) (populationGradient fixed (trajectory m) target.eval)
        (learningRate etaKick etaInfinity m)) :
    ScheduledMMNNRun n r :=
  { fixed := fixed
    target := target
    etaKick := etaKick
    etaInfinity := etaInfinity
    parameterGradient := fun parameters => populationGradient fixed parameters target.eval
    trajectory := trajectory
    exact_update := isExactSimultaneousGD_populationGradient_of_update
      fixed target.eval (learningRate etaKick etaInfinity) trajectory hupdate }

/-- The concrete construction follows exact simultaneous GD for the
population-gradient field. -/
theorem concreteScheduledMMNNRun_exact_update {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (trajectory : ℕ → TrainableParameters n r)
    (hupdate : ∀ m, trajectory (m + 1) =
      simultaneousStep (trajectory m) (populationGradient fixed (trajectory m) target.eval)
        (learningRate etaKick etaInfinity m)) :
    IsExactSimultaneousGD (fun parameters => populationGradient fixed parameters target.eval)
      (learningRate etaKick etaInfinity) trajectory :=
  isExactSimultaneousGD_populationGradient_of_update fixed target.eval
    (learningRate etaKick etaInfinity) trajectory hupdate

/-- At every iterate, the gradient selected by the concrete run satisfies
the population-gradient interface for the actual trigonometric target. -/
theorem concreteScheduledMMNNRun_gradient_interface {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (trajectory : ℕ → TrainableParameters n r)
    (hupdate : ∀ m, trajectory (m + 1) =
      simultaneousStep (trajectory m) (populationGradient fixed (trajectory m) target.eval)
        (learningRate etaKick etaInfinity m)) (m : ℕ) :
    IsPopulationGradientAt
      (concreteScheduledMMNNRun fixed target etaKick etaInfinity trajectory hupdate).fixed
      (concreteScheduledMMNNRun fixed target etaKick etaInfinity trajectory hupdate).target.eval
      ((concreteScheduledMMNNRun fixed target etaKick etaInfinity trajectory hupdate).trajectory m)
      ((concreteScheduledMMNNRun fixed target etaKick etaInfinity trajectory hupdate).parameterGradient
        ((concreteScheduledMMNNRun fixed target etaKick etaInfinity trajectory hupdate).trajectory m)) := by
  simpa only [concreteScheduledMMNNRun] using
    isPopulationGradientAt_populationGradient fixed target.eval (trajectory m)
      target.continuous_eval

/-- The post-entry trajectory of the concrete run retains the concrete
population-gradient update and the shifted schedule. -/
theorem concreteScheduledMMNNRun_postEntry_exact_update {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (trajectory : ℕ → TrainableParameters n r)
    (hupdate : ∀ m, trajectory (m + 1) =
      simultaneousStep (trajectory m) (populationGradient fixed (trajectory m) target.eval)
        (learningRate etaKick etaInfinity m)) :
    IsExactSimultaneousGD (fun parameters => populationGradient fixed parameters target.eval)
      (fun t => learningRate etaKick etaInfinity (t + 1))
      (concreteScheduledMMNNRun fixed target etaKick etaInfinity trajectory hupdate).postEntryTrajectory := by
  simpa only [concreteScheduledMMNNRun] using
    (concreteScheduledMMNNRun fixed target etaKick etaInfinity trajectory hupdate).postEntry_exact_update

end

end MMNNTrain
