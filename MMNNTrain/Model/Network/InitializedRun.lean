import MMNNTrain.Model.Network.ConcreteRun
import MMNNTrain.Dynamics.Descent.FirstStepKernel
import MMNNTrain.Model.Initialization.Initialization

/-!
## Mathematical correspondence

Role: Actual GD-definition scaffold.
Mathematical content: Population-gradient trajectories are defined recursively by the exact
simultaneous step, with the actual initialized state as time zero.
Lean entry: `initializedPopulationGradientRun`.
Manuscript references (secondary): `eq: gd`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
The actual (non-implicit) MMNN population-gradient trajectory and its
pullback to the finite-product initialization space.  Defining the recurrence
by natural recursion is preferable to choosing a trajectory: it makes every
realization of the manuscript's randomized experiment a concrete exact GD
run before any probability estimate is invoked.
-/

namespace MMNNTrain

noncomputable section

/-- The exact population-gradient trajectory starting from `initial`.
The rate at index zero is the manuscript's kick rate. -/
def populationGradientTrajectory {n r : ℕ} (fixed : FixedParameters n r)
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (initial : TrainableParameters n r) : ℕ → TrainableParameters n r
  | 0 => initial
  | m + 1 => simultaneousStep
      (populationGradientTrajectory fixed target etaKick etaInfinity initial m)
      (populationGradient fixed
        (populationGradientTrajectory fixed target etaKick etaInfinity initial m)
        target.eval)
      (learningRate etaKick etaInfinity m)

/-- The recursively defined trajectory obeys the exact simultaneous update. -/
theorem populationGradientTrajectory_exact_update {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r) (m : ℕ) :
    populationGradientTrajectory fixed target etaKick etaInfinity initial (m + 1) =
      simultaneousStep
        (populationGradientTrajectory fixed target etaKick etaInfinity initial m)
        (populationGradient fixed
          (populationGradientTrajectory fixed target etaKick etaInfinity initial m)
          target.eval)
        (learningRate etaKick etaInfinity m) := rfl

/-- A deterministic realization of the exact population-gradient MMNN run. -/
def exactPopulationGradientRun {n r : ℕ} (fixed : FixedParameters n r)
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (initial : TrainableParameters n r) : ScheduledMMNNRun n r :=
  concreteScheduledMMNNRun fixed target etaKick etaInfinity
    (populationGradientTrajectory fixed target etaKick etaInfinity initial)
    (populationGradientTrajectory_exact_update fixed target etaKick etaInfinity initial)

/-- The deterministic recursive run has the concrete population-gradient
interface at every iterate. -/
theorem exactPopulationGradientRun_gradient_interface {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r) (m : ℕ) :
    IsPopulationGradientAt fixed target.eval
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).trajectory m)
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).parameterGradient
        ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).trajectory m)) := by
  apply concreteScheduledMMNNRun_gradient_interface

/-- The initial point of the recursive run is exactly the supplied point. -/
theorem exactPopulationGradientRun_trajectory_zero {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r) :
    (exactPopulationGradientRun fixed target etaKick etaInfinity initial).trajectory 0 = initial := rfl

/-- The first update of the recursive run has the exact population-gradient
form before any analytic estimate is applied. -/
theorem exactPopulationGradientRun_first_update {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r) :
    (exactPopulationGradientRun fixed target etaKick etaInfinity initial).trajectory 1 =
      simultaneousStep initial (populationGradient fixed initial target.eval) etaKick := by
  change simultaneousStep initial (populationGradient fixed initial target.eval)
      (learningRate etaKick etaInfinity 0) = _
  rw [learningRate_zero]

/-- The initialization-space random map into exact population-gradient runs.
Its law is still the explicit finite product from `Initialization.lean`; no
independence or concentration assertion is packaged into this definition. -/
def initializedPopulationGradientRun {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) :
    (InitializationCoordinate n r → ℝ) → ScheduledMMNNRun n r :=
  fun z => exactPopulationGradientRun (decodeInitialization z).1 target etaKick etaInfinity
    (decodeInitialization z).2

/-- At every sample, the decoded trainable parameters are the zeroth iterate
of the initialized exact run. -/
theorem initializedPopulationGradientRun_trajectory_zero {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    (initializedPopulationGradientRun target etaKick etaInfinity z).trajectory 0 =
      (decodeInitialization z).2 := rfl

/-- Every sampled trajectory has the proved concrete population-gradient
interface, pointwise in the finite-product sample. -/
theorem initializedPopulationGradientRun_gradient_interface {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) :
    IsPopulationGradientAt (decodeInitialization z).1 target.eval
      ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory m)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).parameterGradient
        ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory m)) := by
  apply exactPopulationGradientRun_gradient_interface

/-- The sampled first hidden coordinate is exactly the finite inner-kernel
kick from the source calculation.  This is a pointwise identity on the
actual product sample space, not a statement about a surrogate trajectory. -/
theorem initializedPopulationGradientRun_hiddenCoordinate_one_eq_integral_innerKernel
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hn : n ≠ 0) (x : ℝ) (i : Fin r) :
    hiddenCoordinate (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory 1) i x =
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        (n : ℝ) * etaKick *
          ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            hiddenTangentCoefficient (decodeInitialization z).1
              (decodeInitialization z).2 i y *
            innerKernel (decodeInitialization z).1 x y ∂normalizedIntervalMeasure := by
  change hiddenCoordinate (decodeInitialization z).1
      ((exactPopulationGradientRun (decodeInitialization z).1 target etaKick etaInfinity
        (decodeInitialization z).2).trajectory 1) i x = _
  rw [exactPopulationGradientRun_first_update]
  exact hiddenCoordinate_populationGradientStep_eq_integral_innerKernel
    (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval hn etaKick x i

end

end MMNNTrain
