import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
## Mathematical correspondence

Role: MMNN model-definition scaffold.
Mathematical content: Defines the sine-network output, its hidden curve, and the fixed and trainable
parameter blocks.
Lean entry: `network`.
Manuscript references (secondary): `eq: model introduction`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
The finite-width MMNN architecture in `eq: model introduction`.

The fixed and trainable blocks are separated at the type level: the future
gradient-descent development can therefore update only `TrainableParameters`
while keeping the sampled frequency, phase, and outer-map blocks fixed.
-/

namespace MMNNTrain

noncomputable section

/-- The sampled blocks which remain fixed throughout training. -/
structure FixedParameters (n r : ℕ) where
  innerFrequency : Fin n → ℝ
  innerPhase : Fin n → ℝ
  outerWeight : Fin n → Fin r → ℝ
  outerBias : Fin n → ℝ

/-- The four blocks updated simultaneously by gradient descent. -/
structure TrainableParameters (n r : ℕ) where
  outputBias : ℝ
  outputAmplitude : Fin n → ℝ
  hiddenBias : Fin r → ℝ
  hiddenWeight : Fin r → Fin n → ℝ

/-- The fixed inner sine features. -/
def innerFeature {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) (x : ℝ) : ℝ :=
  Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j)

/-- One coordinate of the learned rank-`r` hidden curve. -/
def hiddenCoordinate {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (x : ℝ) : ℝ :=
  trainable.hiddenBias i +
    ∑ j, trainable.hiddenWeight i j * innerFeature fixed j x

/-- The learned hidden curve `Theta(x)`. -/
def hiddenCurve {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (x : ℝ) : Fin r → ℝ :=
  fun i => hiddenCoordinate fixed trainable i x

/-- The fixed outer affine phase map evaluated on the learned curve. -/
def outerPhase {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (x : ℝ) : ℝ :=
  fixed.outerBias k +
    ∑ i, fixed.outerWeight k i * hiddenCurve fixed trainable x i

/-- The moving outer sine features. -/
def outerFeature {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (x : ℝ) : ℝ :=
  Real.sin (outerPhase fixed trainable k x)

/-- The one-dimensional MMNN output. -/
def network {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (x : ℝ) : ℝ :=
  trainable.outputBias +
    ∑ k, trainable.outputAmplitude k * outerFeature fixed trainable k x

/-- The effective matrix between the two sine layers.  Its factorization
through `Fin r` is the formal finite-rank statement. -/
def effectiveWeight {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (j : Fin n) : ℝ :=
  ∑ i, fixed.outerWeight k i * trainable.hiddenWeight i j

/-- Expanding the outer phase exposes its factorization through the learned
rank-`r` hidden coordinates. -/
theorem outerPhase_expanded {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    outerPhase fixed trainable k x =
      fixed.outerBias k +
        ∑ i, fixed.outerWeight k i * trainable.hiddenBias i +
        ∑ j, effectiveWeight fixed trainable k j * innerFeature fixed j x := by
  simp only [outerPhase, hiddenCurve, hiddenCoordinate, effectiveWeight,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  ring

end

end MMNNTrain
