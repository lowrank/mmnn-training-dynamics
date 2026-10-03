import MMNNTrain.Dynamics.Descent.FirstStepAlgebra
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenGradientBounds

/-!
Exact one-step parameter-coordinate movement bounds for the hidden trainable
block on the full initialization entry event.  These are coordinate bounds,
not hidden-curve or lower-shell estimates.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, a population-gradient step changes each hidden
bias parameter by at most `|eta|` times the explicit hidden-gradient envelope. -/
theorem fullEntryEvent_abs_hiddenBias_populationGradientStep_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) (i : Fin r) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenBias i - (decodeInitialization z).2.hiddenBias i| ≤
      |eta| * ((n : ℝ) * A * W) * (B + (n : ℝ) * A + target.coefficientSum) := by
  rw [simultaneousStep_hiddenBias]
  calc
    |(decodeInitialization z).2.hiddenBias i - eta *
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenBias i -
        (decodeInitialization z).2.hiddenBias i| =
        |-(eta * (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenBias i)| := by
      congr 1
      ring
    _ = |eta * (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenBias i| := abs_neg _
    _ = |eta| * |(populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenBias i| := abs_mul _ _
    _ ≤ |eta| * (((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum)) :=
      mul_le_mul_of_nonneg_left
        (fullEntryEvent_abs_decodedPopulationGradient_hiddenBias_le
          B A W H hB hA hW z hz target i)
        (abs_nonneg _)
    _ = |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by ring

/-- On the full entry event, a population-gradient step changes each hidden
weight parameter by the same explicit coordinate envelope. -/
theorem fullEntryEvent_abs_hiddenWeight_populationGradientStep_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) (i : Fin r) (j : Fin n) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenWeight i j - (decodeInitialization z).2.hiddenWeight i j| ≤
      |eta| * ((n : ℝ) * A * W) * (B + (n : ℝ) * A + target.coefficientSum) := by
  rw [simultaneousStep_hiddenWeight]
  calc
    |(decodeInitialization z).2.hiddenWeight i j - eta *
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenWeight i j -
        (decodeInitialization z).2.hiddenWeight i j| =
        |-(eta * (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenWeight i j)| := by
      congr 1
      ring
    _ = |eta * (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenWeight i j| := abs_neg _
    _ = |eta| * |(populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval).hiddenWeight i j| := abs_mul _ _
    _ ≤ |eta| * (((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum)) :=
      mul_le_mul_of_nonneg_left
        (fullEntryEvent_abs_decodedPopulationGradient_hiddenWeight_le
          B A W H hB hA hW z hz target i j)
        (abs_nonneg _)
    _ = |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by ring

end

end MMNNTrain
