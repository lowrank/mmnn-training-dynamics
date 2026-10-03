import MMNNTrain.Dynamics.Descent.FirstStepKernel
import MMNNTrain.Model.Operators.InnerKernel
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTangentBounds
import MMNNTrain.Model.Target.NormalizedIntegralBounds

/-!
An explicit deterministic one-step displacement envelope for a hidden curve at
a full-entry initialization point.  This is only an upper bound for the first
population-gradient kick; it makes no lower-shell or concentration claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the full entry event, one population-gradient kick moves each hidden
coordinate by at most the product of the width, step size, normalized kernel
envelope, hidden tangent envelope, and residual envelope. -/
theorem fullEntryEvent_abs_hiddenCoordinate_populationGradientStep_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (eta x : ℝ) (i : Fin r) :
    |hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤
      2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by
  let residualEnvelope : ℝ := B + (n : ℝ) * A + target.coefficientSum
  let tangentEnvelope : ℝ := (n : ℝ) * A * W
  have hresidualEnvelope : 0 ≤ residualEnvelope := by
    dsimp [residualEnvelope]
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have htangentEnvelope : 0 ≤ tangentEnvelope := by
    dsimp [tangentEnvelope]
    positivity
  have hkernel (y : ℝ) :
      |innerKernel (decodeInitialization z).1 x y| ≤ 2 :=
    abs_innerKernel_le_two (decodeInitialization z).1 (Nat.pos_of_ne_zero hn) x y
  have hintegrand (y : ℝ) :
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
          hiddenTangentCoefficient (decodeInitialization z).1 (decodeInitialization z).2 i y *
          innerKernel (decodeInitialization z).1 x y| ≤
        residualEnvelope * tangentEnvelope * 2 := by
    rw [abs_mul, abs_mul]
    calc
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| *
          |hiddenTangentCoefficient (decodeInitialization z).1 (decodeInitialization z).2 i y| *
          |innerKernel (decodeInitialization z).1 x y| =
          |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| *
            (|hiddenTangentCoefficient (decodeInitialization z).1
              (decodeInitialization z).2 i y| * |innerKernel (decodeInitialization z).1 x y|) := by
            ring
      _ ≤ residualEnvelope *
          (|hiddenTangentCoefficient (decodeInitialization z).1
            (decodeInitialization z).2 i y| * |innerKernel (decodeInitialization z).1 x y|) :=
          mul_le_mul_of_nonneg_right
            (by
              simpa only [residualEnvelope] using
                fullEntryEvent_abs_decodedInitialization_residual_le
                  B A W H hB hA z hz target y)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (residualEnvelope *
          |hiddenTangentCoefficient (decodeInitialization z).1
            (decodeInitialization z).2 i y|) * |innerKernel (decodeInitialization z).1 x y| := by
          ring
      _ ≤ (residualEnvelope * tangentEnvelope) *
          |innerKernel (decodeInitialization z).1 x y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (by
                simpa only [tangentEnvelope] using
                  fullEntryEvent_abs_hiddenTangentCoefficient_le_scalar
                    B A W H hA hW z hz i y)
              hresidualEnvelope)
            (abs_nonneg _)
      _ ≤ (residualEnvelope * tangentEnvelope) * 2 :=
          mul_le_mul_of_nonneg_left (hkernel y)
            (mul_nonneg hresidualEnvelope htangentEnvelope)
  have hintegral :
      |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
          hiddenTangentCoefficient (decodeInitialization z).1 (decodeInitialization z).2 i y *
          innerKernel (decodeInitialization z).1 x y ∂normalizedIntervalMeasure| ≤
        residualEnvelope * tangentEnvelope * 2 :=
    abs_integral_normalizedIntervalMeasure_le_of_abs_le hintegrand
  rw [hiddenCoordinate_populationGradientStep_eq_integral_innerKernel
    (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval hn eta x i]
  calc
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        (n : ℝ) * eta *
          ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            hiddenTangentCoefficient (decodeInitialization z).1
              (decodeInitialization z).2 i y * innerKernel (decodeInitialization z).1 x y
              ∂normalizedIntervalMeasure -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| =
        |(n : ℝ) * eta *
          ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            hiddenTangentCoefficient (decodeInitialization z).1
              (decodeInitialization z).2 i y * innerKernel (decodeInitialization z).1 x y
              ∂normalizedIntervalMeasure| := by
        rw [show hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
            (n : ℝ) * eta *
              ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
                hiddenTangentCoefficient (decodeInitialization z).1
                  (decodeInitialization z).2 i y * innerKernel (decodeInitialization z).1 x y
                  ∂normalizedIntervalMeasure -
            hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x =
            -((n : ℝ) * eta *
              ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
                hiddenTangentCoefficient (decodeInitialization z).1
                  (decodeInitialization z).2 i y * innerKernel (decodeInitialization z).1 x y
                  ∂normalizedIntervalMeasure) by ring, abs_neg]
    _ = (n : ℝ) * |eta| *
        |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
          hiddenTangentCoefficient (decodeInitialization z).1
            (decodeInitialization z).2 i y * innerKernel (decodeInitialization z).1 x y
            ∂normalizedIntervalMeasure| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (n : ℝ) * |eta| * (residualEnvelope * tangentEnvelope * 2) :=
        mul_le_mul_of_nonneg_left hintegral
          (mul_nonneg (by positivity) (abs_nonneg _))
    _ = 2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by
        simp only [residualEnvelope, tangentEnvelope]
        ring

end

end MMNNTrain
