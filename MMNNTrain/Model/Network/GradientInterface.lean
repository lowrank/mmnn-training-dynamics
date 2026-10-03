import MMNNTrain.Model.Calculus.PopulationLoss
import MMNNTrain.Model.Network.TrainableSpace
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
The directional-derivative interface for the four-block MMNN parameter
space.  This is the precise contract which the later population-loss
calculus must satisfy; it does not assume that contract as a theorem.
-/

namespace MMNNTrain

noncomputable section

/-- Affine perturbation of all four trainable blocks in one direction. -/
def parameterPerturb {n r : ℕ}
    (parameters direction : TrainableParameters n r) (t : ℝ) :
    TrainableParameters n r :=
  simultaneousStep parameters direction (-t)

/-- The perturbation has the expected affine coordinate formula. -/
theorem parameterPerturb_outputBias {n r : ℕ}
    (parameters direction : TrainableParameters n r) (t : ℝ) :
    (parameterPerturb parameters direction t).outputBias =
      parameters.outputBias + t * direction.outputBias := by
  simp only [parameterPerturb, simultaneousStep]
  ring

/-- At negative time, affine perturbation is the simultaneous descent step. -/
theorem parameterPerturb_neg_eq_simultaneousStep {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    parameterPerturb parameters gradient (-eta) =
      simultaneousStep parameters gradient eta := by
  unfold parameterPerturb
  simp only [neg_neg]

/-- `gradient` is the Euclidean/Frobenius gradient of `loss` at
`parameters` when every directional derivative is its trainable inner
product with that direction. -/
def HasTrainableGradientAt {n r : ℕ}
    (loss : TrainableParameters n r → ℝ)
    (parameters gradient : TrainableParameters n r) : Prop :=
  ∀ direction : TrainableParameters n r,
    HasDerivAt (fun t => loss (parameterPerturb parameters direction t))
      (trainableInner gradient direction) 0

/-- The concrete population-gradient predicate for the MMNN loss. -/
def IsPopulationGradientAt {n r : ℕ} (fixed : FixedParameters n r)
    (target : ℝ → ℝ) (parameters gradient : TrainableParameters n r) : Prop :=
  HasTrainableGradientAt (fun theta => populationLoss fixed theta target)
    parameters gradient

end

end MMNNTrain
