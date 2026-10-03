import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryOutputGradientBounds
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenGradientBounds

/-!
An explicit finite upper bound for the concrete population-gradient norm on
the full initialization entry event.  This is only an upper bound; it makes no
Polyak--Lojasiewicz or gradient-shell assertion.
-/

namespace MMNNTrain

noncomputable section

/-- The squared trainable norm of the decoded population gradient is bounded
by the four block counts times the squared coordinate envelopes on the full
entry event. -/
theorem fullEntryEvent_trainableNormSq_decodedPopulationGradient_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) ≤
      (B + (n : ℝ) * A + target.coefficientSum) ^ 2 +
        (n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 +
        (r : ℝ) * (((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
        (r : ℝ) * (n : ℝ) * (((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 := by
  let fixed := (decodeInitialization z).1
  let parameters := (decodeInitialization z).2
  let gradient := populationGradient fixed parameters target.eval
  let S : ℝ := B + (n : ℝ) * A + target.coefficientSum
  let T : ℝ := (n : ℝ) * A * W
  have hS : 0 ≤ S := by
    dsimp [S]
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  have hOutputBias : |gradient.outputBias| ≤ S := by
    dsimp [gradient, fixed, parameters, S]
    exact fullEntryEvent_abs_decodedPopulationGradient_outputBias_le
      B A W H hB hA z hz target
  have hOutputAmplitude (k : Fin n) : |gradient.outputAmplitude k| ≤ S := by
    dsimp [gradient, fixed, parameters, S]
    exact fullEntryEvent_abs_decodedPopulationGradient_outputAmplitude_le
      B A W H hB hA z hz target k
  have hHiddenBias (i : Fin r) : |gradient.hiddenBias i| ≤ T * S := by
    dsimp [gradient, fixed, parameters, T, S]
    exact fullEntryEvent_abs_decodedPopulationGradient_hiddenBias_le
      B A W H hB hA hW z hz target i
  have hHiddenWeight (i : Fin r) (j : Fin n) :
      |gradient.hiddenWeight i j| ≤ T * S := by
    dsimp [gradient, fixed, parameters, T, S]
    exact fullEntryEvent_abs_decodedPopulationGradient_hiddenWeight_le
      B A W H hB hA hW z hz target i j
  have hTS : 0 ≤ T * S := mul_nonneg hT hS
  have hOutputBiasSq : gradient.outputBias ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hS).2 hOutputBias
  have hOutputAmplitudeSq (k : Fin n) : gradient.outputAmplitude k ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hS).2 (hOutputAmplitude k)
  have hHiddenBiasSq (i : Fin r) : gradient.hiddenBias i ^ 2 ≤ (T * S) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hTS).2 (hHiddenBias i)
  have hHiddenWeightSq (i : Fin r) (j : Fin n) :
      gradient.hiddenWeight i j ^ 2 ≤ (T * S) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hTS).2 (hHiddenWeight i j)
  have hOutputAmplitudeSum :
      (∑ k, gradient.outputAmplitude k ^ 2) ≤ (n : ℝ) * S ^ 2 := by
    calc
      (∑ k, gradient.outputAmplitude k ^ 2) ≤ ∑ _k : Fin n, S ^ 2 := by
        exact Finset.sum_le_sum fun k _ => hOutputAmplitudeSq k
      _ = (n : ℝ) * S ^ 2 := by simp
  have hHiddenBiasSum :
      (∑ i, gradient.hiddenBias i ^ 2) ≤ (r : ℝ) * (T * S) ^ 2 := by
    calc
      (∑ i, gradient.hiddenBias i ^ 2) ≤ ∑ _i : Fin r, (T * S) ^ 2 := by
        exact Finset.sum_le_sum fun i _ => hHiddenBiasSq i
      _ = (r : ℝ) * (T * S) ^ 2 := by simp
  have hHiddenWeightSum :
      (∑ i, ∑ j, gradient.hiddenWeight i j ^ 2) ≤
        (r : ℝ) * (n : ℝ) * (T * S) ^ 2 := by
    calc
      (∑ i, ∑ j, gradient.hiddenWeight i j ^ 2) ≤
          ∑ _i : Fin r, ∑ _j : Fin n, (T * S) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum fun j _ => hHiddenWeightSq i j
      _ = (r : ℝ) * (n : ℝ) * (T * S) ^ 2 := by simp [mul_assoc]
  change trainableNormSq gradient ≤
    S ^ 2 + (n : ℝ) * S ^ 2 + (r : ℝ) * (T * S) ^ 2 +
      (r : ℝ) * (n : ℝ) * (T * S) ^ 2
  rw [trainableNormSq_eq_sum_squares]
  exact add_le_add (add_le_add (add_le_add hOutputBiasSq hOutputAmplitudeSum)
    hHiddenBiasSum) hHiddenWeightSum

end

end MMNNTrain
