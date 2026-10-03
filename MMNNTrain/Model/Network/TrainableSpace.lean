import MMNNTrain.Model.Network.Training

/-!
The Euclidean/Frobenius geometry on the trainable MMNN blocks.

The manuscript uses this product geometry for the exact gradient update and
Taylor remainder.  Keeping it as four finite sums is more economical than
introducing an equivalence with a single coordinate space: it is definitionally
aligned with `TrainableParameters` and retains the named network blocks.
-/

namespace MMNNTrain

noncomputable section

/-- The Euclidean/Frobenius inner product on the four trainable blocks. -/
def trainableInner {n r : ℕ}
    (u v : TrainableParameters n r) : ℝ :=
  u.outputBias * v.outputBias +
    ∑ k, u.outputAmplitude k * v.outputAmplitude k +
    ∑ i, u.hiddenBias i * v.hiddenBias i +
    ∑ i, ∑ j, u.hiddenWeight i j * v.hiddenWeight i j

/-- Squared Euclidean/Frobenius norm of a trainable parameter direction. -/
def trainableNormSq {n r : ℕ} (u : TrainableParameters n r) : ℝ :=
  trainableInner u u

/-- Squared Euclidean/Frobenius distance, with the second argument minus the
first in every coordinate. -/
def trainableDistanceSq {n r : ℕ}
    (u v : TrainableParameters n r) : ℝ :=
  (v.outputBias - u.outputBias) ^ 2 +
    ∑ k, (v.outputAmplitude k - u.outputAmplitude k) ^ 2 +
    ∑ i, (v.hiddenBias i - u.hiddenBias i) ^ 2 +
    ∑ i, ∑ j, (v.hiddenWeight i j - u.hiddenWeight i j) ^ 2

/-- The dimension `1 + n + r + rn` of the trainable MMNN space. -/
def trainableDimension (n r : ℕ) : ℕ := 1 + n + r + r * n

/-- The block count agrees with the manuscript's `(r + 1)(n + 1)`. -/
theorem trainableDimension_eq (n r : ℕ) :
    trainableDimension n r = (r + 1) * (n + 1) := by
  simp [trainableDimension, Nat.add_mul, Nat.mul_add,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The product inner product is symmetric. -/
theorem trainableInner_comm {n r : ℕ} (u v : TrainableParameters n r) :
    trainableInner u v = trainableInner v u := by
  have hAmplitude :
      (∑ k, u.outputAmplitude k * v.outputAmplitude k) =
        ∑ k, v.outputAmplitude k * u.outputAmplitude k := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hBias :
      (∑ i, u.hiddenBias i * v.hiddenBias i) =
        ∑ i, v.hiddenBias i * u.hiddenBias i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hWeight :
      (∑ i, ∑ j, u.hiddenWeight i j * v.hiddenWeight i j) =
        ∑ i, ∑ j, v.hiddenWeight i j * u.hiddenWeight i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [trainableInner, hAmplitude, hBias, hWeight]
  ring

/-- Expanding the squared norm displays the four sums of coordinate squares. -/
theorem trainableNormSq_eq_sum_squares {n r : ℕ}
    (u : TrainableParameters n r) :
    trainableNormSq u =
      u.outputBias ^ 2 +
        ∑ k, u.outputAmplitude k ^ 2 +
        ∑ i, u.hiddenBias i ^ 2 +
        ∑ i, ∑ j, u.hiddenWeight i j ^ 2 := by
  simp only [trainableNormSq, trainableInner, pow_two]

/-- Squared parameter norms are nonnegative. -/
theorem trainableNormSq_nonneg {n r : ℕ} (u : TrainableParameters n r) :
    0 ≤ trainableNormSq u := by
  rw [trainableNormSq_eq_sum_squares]
  positivity

/-- Squared parameter distances are nonnegative. -/
theorem trainableDistanceSq_nonneg {n r : ℕ}
    (u v : TrainableParameters n r) : 0 ≤ trainableDistanceSq u v := by
  unfold trainableDistanceSq
  positivity

/-- Applying a simultaneous step in the left slot is affine in the direction. -/
theorem trainableInner_simultaneousStep_left {n r : ℕ}
    (parameters gradient direction : TrainableParameters n r) (eta : ℝ) :
    trainableInner (simultaneousStep parameters gradient eta) direction =
      trainableInner parameters direction - eta * trainableInner gradient direction := by
  have hAmplitude :
      (∑ k, eta * gradient.outputAmplitude k * direction.outputAmplitude k) =
        eta * ∑ k, gradient.outputAmplitude k * direction.outputAmplitude k := by
    calc
      (∑ k, eta * gradient.outputAmplitude k * direction.outputAmplitude k) =
          ∑ k, eta * (gradient.outputAmplitude k * direction.outputAmplitude k) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = eta * ∑ k, gradient.outputAmplitude k * direction.outputAmplitude k := by
        rw [Finset.mul_sum]
  have hBias :
      (∑ i, eta * gradient.hiddenBias i * direction.hiddenBias i) =
        eta * ∑ i, gradient.hiddenBias i * direction.hiddenBias i := by
    calc
      (∑ i, eta * gradient.hiddenBias i * direction.hiddenBias i) =
          ∑ i, eta * (gradient.hiddenBias i * direction.hiddenBias i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = eta * ∑ i, gradient.hiddenBias i * direction.hiddenBias i := by
        rw [Finset.mul_sum]
  have hWeight :
      (∑ i, ∑ j, eta * gradient.hiddenWeight i j * direction.hiddenWeight i j) =
        eta * ∑ i, ∑ j, gradient.hiddenWeight i j * direction.hiddenWeight i j := by
    calc
      (∑ i, ∑ j, eta * gradient.hiddenWeight i j * direction.hiddenWeight i j) =
          ∑ i, ∑ j, eta * (gradient.hiddenWeight i j * direction.hiddenWeight i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, eta * ∑ j,
          gradient.hiddenWeight i j * direction.hiddenWeight i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = eta * ∑ i, ∑ j,
          gradient.hiddenWeight i j * direction.hiddenWeight i j := by
        rw [Finset.mul_sum]
  simp only [trainableInner, simultaneousStep, sub_mul,
    Finset.sum_sub_distrib, hAmplitude, hBias, hWeight]
  ring

/-- Applying a simultaneous step in the right slot is affine in the direction. -/
theorem trainableInner_simultaneousStep_right {n r : ℕ}
    (parameters gradient direction : TrainableParameters n r) (eta : ℝ) :
    trainableInner direction (simultaneousStep parameters gradient eta) =
      trainableInner direction parameters - eta * trainableInner direction gradient := by
  rw [trainableInner_comm, trainableInner_simultaneousStep_left,
    trainableInner_comm parameters direction, trainableInner_comm gradient direction]

/-- The exact gradient-direction pairing after one simultaneous step. -/
theorem trainableInner_step_gradient {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    trainableInner (simultaneousStep parameters gradient eta) gradient =
      trainableInner parameters gradient - eta * trainableNormSq gradient := by
  simpa only [trainableNormSq] using
    trainableInner_simultaneousStep_left parameters gradient gradient eta

/-- The squared norm of a simultaneous step has the exact polarization
expansion needed for movement and Taylor estimates. -/
theorem trainableNormSq_simultaneousStep {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    trainableNormSq (simultaneousStep parameters gradient eta) =
      trainableNormSq parameters -
        2 * eta * trainableInner parameters gradient + eta ^ 2 * trainableNormSq gradient := by
  unfold trainableNormSq
  calc
    trainableInner (simultaneousStep parameters gradient eta)
        (simultaneousStep parameters gradient eta) =
      trainableInner parameters (simultaneousStep parameters gradient eta) -
        eta * trainableInner gradient (simultaneousStep parameters gradient eta) :=
      trainableInner_simultaneousStep_left parameters gradient
        (simultaneousStep parameters gradient eta) eta
    _ = (trainableInner parameters parameters - eta * trainableInner parameters gradient) -
        eta * (trainableInner gradient parameters - eta * trainableInner gradient gradient) := by
      rw [trainableInner_simultaneousStep_right parameters gradient parameters,
        trainableInner_simultaneousStep_right parameters gradient gradient]
    _ = trainableInner parameters parameters -
        2 * eta * trainableInner parameters gradient + eta ^ 2 * trainableInner gradient gradient := by
      rw [trainableInner_comm gradient parameters]
      ring

/-- The exact squared length of the simultaneous-GD displacement. -/
theorem trainableDistanceSq_simultaneousStep {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    trainableDistanceSq parameters (simultaneousStep parameters gradient eta) =
      eta ^ 2 * trainableNormSq gradient := by
  have hAmplitude :
      (∑ k, eta ^ 2 * gradient.outputAmplitude k ^ 2) =
        eta ^ 2 * ∑ k, gradient.outputAmplitude k ^ 2 := by
    rw [Finset.mul_sum]
  have hBias :
      (∑ i, eta ^ 2 * gradient.hiddenBias i ^ 2) =
        eta ^ 2 * ∑ i, gradient.hiddenBias i ^ 2 := by
    rw [Finset.mul_sum]
  have hWeight :
      (∑ i, ∑ j, eta ^ 2 * gradient.hiddenWeight i j ^ 2) =
        eta ^ 2 * ∑ i, ∑ j, gradient.hiddenWeight i j ^ 2 := by
    calc
      (∑ i, ∑ j, eta ^ 2 * gradient.hiddenWeight i j ^ 2) =
          ∑ i, eta ^ 2 * ∑ j, gradient.hiddenWeight i j ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = eta ^ 2 * ∑ i, ∑ j, gradient.hiddenWeight i j ^ 2 := by
        rw [Finset.mul_sum]
  simp only [trainableDistanceSq, simultaneousStep, trainableNormSq,
    trainableInner, sub_sub_cancel_left]
  ring_nf
  rw [hAmplitude, hBias, hWeight]

end

end MMNNTrain
