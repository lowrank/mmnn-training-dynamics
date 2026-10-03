import MMNNTrain.Model.Calculus.FirstVariation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
The pointwise tangent feature of the MMNN output.  This is finite-sum
algebra: it identifies the directional derivative already proved in
`FirstVariation.lean` with the four-block Euclidean pairing.
-/

namespace MMNNTrain

noncomputable section

/-- The coefficient of the `i`th hidden-coordinate variation in the
pointwise first variation of the network output. -/
def hiddenTangentCoefficient {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (i : Fin r) (x : ℝ) : ℝ :=
  ∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
    fixed.outerWeight k i

/-- The four-block parameter-space tangent feature of the network at `x`. -/
def networkTangentFeature {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x : ℝ) : TrainableParameters n r where
  outputBias := 1
  outputAmplitude := fun k => outerFeature fixed parameters k x
  hiddenBias := fun i => hiddenTangentCoefficient fixed parameters i x
  hiddenWeight := fun i j =>
    hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x

/-- The pointwise first variation is exactly the Euclidean/Frobenius pairing
of the tangent feature with the trainable direction. -/
theorem networkFirstVariation_eq_trainableInner
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (x : ℝ) :
    networkFirstVariation fixed parameters direction x =
      trainableInner (networkTangentFeature fixed parameters x) direction := by
  have hBias :
      (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i * direction.hiddenBias i) =
      ∑ i, hiddenTangentCoefficient fixed parameters i x * direction.hiddenBias i := by
    calc
      (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i * direction.hiddenBias i) =
          ∑ k, ∑ i, parameters.outputAmplitude k *
            Real.cos (outerPhase fixed parameters k x) *
              (fixed.outerWeight k i * direction.hiddenBias i) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum]
      _ = ∑ i, ∑ k, parameters.outputAmplitude k *
            Real.cos (outerPhase fixed parameters k x) *
              (fixed.outerWeight k i * direction.hiddenBias i) := by
            rw [Finset.sum_comm]
      _ = ∑ i, ∑ k, (parameters.outputAmplitude k *
            Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i) *
              direction.hiddenBias i := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = ∑ i, hiddenTangentCoefficient fixed parameters i x * direction.hiddenBias i := by
            unfold hiddenTangentCoefficient
            simp only [Finset.sum_mul]
  have hWeight :
      (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i *
          ∑ j, direction.hiddenWeight i j * innerFeature fixed j x) =
      ∑ i, ∑ j, (hiddenTangentCoefficient fixed parameters i x *
        innerFeature fixed j x) * direction.hiddenWeight i j := by
    calc
      (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i *
          ∑ j, direction.hiddenWeight i j * innerFeature fixed j x) =
          ∑ k, ∑ i, ∑ j, parameters.outputAmplitude k *
            Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i *
              (direction.hiddenWeight i j * innerFeature fixed j x) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            calc
              parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
                  (fixed.outerWeight k i *
                    ∑ j, direction.hiddenWeight i j * innerFeature fixed j x) =
                (parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
                  fixed.outerWeight k i) *
                    ∑ j, direction.hiddenWeight i j * innerFeature fixed j x := by ring
              _ = ∑ j, (parameters.outputAmplitude k *
                  Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i) *
                    (direction.hiddenWeight i j * innerFeature fixed j x) := by
                rw [Finset.mul_sum]
      _ = ∑ i, ∑ k, ∑ j, parameters.outputAmplitude k *
            Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i *
              (direction.hiddenWeight i j * innerFeature fixed j x) := by
            rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ∑ k, parameters.outputAmplitude k *
            Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i *
              (direction.hiddenWeight i j * innerFeature fixed j x) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (hiddenTangentCoefficient fixed parameters i x *
            innerFeature fixed j x) * direction.hiddenWeight i j := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            unfold hiddenTangentCoefficient
            calc
              (∑ k, parameters.outputAmplitude k *
                  Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i *
                    (direction.hiddenWeight i j * innerFeature fixed j x)) =
                  ∑ k, (parameters.outputAmplitude k *
                    Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i *
                      innerFeature fixed j x) * direction.hiddenWeight i j := by
                    apply Finset.sum_congr rfl
                    intro k _
                    ring
              _ = (∑ k, parameters.outputAmplitude k *
                    Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i *
                      innerFeature fixed j x) * direction.hiddenWeight i j := by
                    rw [Finset.sum_mul]
              _ = ((∑ k, parameters.outputAmplitude k *
                    Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i) *
                      innerFeature fixed j x) * direction.hiddenWeight i j := by
                    congr 1
                    rw [Finset.sum_mul]
  unfold networkFirstVariation trainableInner networkTangentFeature
    outerPhaseDirectionalVariation hiddenDirectionalVariation
  simp only [one_mul]
  have hExpansion (k : Fin n) :
      parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i *
          (direction.hiddenBias i +
            ∑ j, direction.hiddenWeight i j * innerFeature fixed j x) =
      parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i * direction.hiddenBias i +
      parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i *
          ∑ j, direction.hiddenWeight i j * innerFeature fixed j x := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hPhase :
      (∑ k, parameters.outputAmplitude k * (Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i *
          (direction.hiddenBias i +
            ∑ j, direction.hiddenWeight i j * innerFeature fixed j x))) =
      (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i * direction.hiddenBias i) +
      (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i *
          ∑ j, direction.hiddenWeight i j * innerFeature fixed j x) := by
    calc
      (∑ k, parameters.outputAmplitude k * (Real.cos (outerPhase fixed parameters k x) *
        ∑ i, fixed.outerWeight k i *
          (direction.hiddenBias i +
            ∑ j, direction.hiddenWeight i j * innerFeature fixed j x))) =
          ∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
            ∑ i, fixed.outerWeight k i *
              (direction.hiddenBias i +
                ∑ j, direction.hiddenWeight i j * innerFeature fixed j x) := by
              apply Finset.sum_congr rfl
              intro k _
              ring
      _ = (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
          ∑ i, fixed.outerWeight k i * direction.hiddenBias i) +
        (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
          ∑ i, fixed.outerWeight k i *
            ∑ j, direction.hiddenWeight i j * innerFeature fixed j x) := by
              rw [Finset.sum_congr rfl (fun k _ => hExpansion k),
                Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib, hPhase]
  rw [hBias, hWeight]
  have hAmplitude :
      (∑ k, direction.outputAmplitude k * outerFeature fixed parameters k x) =
        ∑ k, outerFeature fixed parameters k x * direction.outputAmplitude k := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hAmplitude]
  ring

end

end MMNNTrain
