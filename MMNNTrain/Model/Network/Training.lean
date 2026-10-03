import MMNNTrain.Model.Network.Architecture

/-!
Exact simultaneous gradient descent for the trainable MMNN blocks.

The gradient itself is intentionally an argument at this layer.  The future
population-loss calculus module must identify it with the derivative of the
concrete loss, while this file fixes the update rule and rules out blockwise
alternation by construction.
-/

namespace MMNNTrain

/-- Apply one common scalar step to every trainable MMNN coordinate. -/
def simultaneousStep {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    TrainableParameters n r where
  outputBias := parameters.outputBias - eta * gradient.outputBias
  outputAmplitude := fun k =>
    parameters.outputAmplitude k - eta * gradient.outputAmplitude k
  hiddenBias := fun i =>
    parameters.hiddenBias i - eta * gradient.hiddenBias i
  hiddenWeight := fun i j =>
    parameters.hiddenWeight i j - eta * gradient.hiddenWeight i j

/-- A trajectory follows exact simultaneous GD for a supplied gradient
field and scalar learning-rate schedule. -/
def IsExactSimultaneousGD {n r : ℕ}
    (gradient : TrainableParameters n r → TrainableParameters n r)
    (learningRate : ℕ → ℝ) (trajectory : ℕ → TrainableParameters n r) : Prop :=
  ∀ m, trajectory (m + 1) =
    simultaneousStep (trajectory m) (gradient (trajectory m)) (learningRate m)

/-- The output bias is updated by the same rate as every other block. -/
theorem simultaneousStep_outputBias {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    (simultaneousStep parameters gradient eta).outputBias =
      parameters.outputBias - eta * gradient.outputBias := rfl

/-- The output amplitudes are updated coordinatewise with the common rate. -/
theorem simultaneousStep_outputAmplitude {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) (k : Fin n) :
    (simultaneousStep parameters gradient eta).outputAmplitude k =
      parameters.outputAmplitude k - eta * gradient.outputAmplitude k := rfl

/-- The hidden biases are updated coordinatewise with the common rate. -/
theorem simultaneousStep_hiddenBias {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) (i : Fin r) :
    (simultaneousStep parameters gradient eta).hiddenBias i =
      parameters.hiddenBias i - eta * gradient.hiddenBias i := rfl

/-- The hidden matrix is updated coordinatewise with the common rate. -/
theorem simultaneousStep_hiddenWeight {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ)
    (i : Fin r) (j : Fin n) :
    (simultaneousStep parameters gradient eta).hiddenWeight i j =
      parameters.hiddenWeight i j - eta * gradient.hiddenWeight i j := rfl

end MMNNTrain
