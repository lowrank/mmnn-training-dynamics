import MMNNTrain.InitializationFirstKickOutputBounds
import MMNNTrain.ResidualBounds

/-!
Pointwise network and residual envelopes after one exact population-gradient
kick from the full initialization entry event.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, the network after one exact population-gradient
kick is bounded by the entry output envelope plus the accumulated output-block
movement envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_network_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (x : ℝ) :
    |network (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta) x| ≤
      B + (n : ℝ) * A + ((n : ℝ) + 1) * |eta| *
        (B + (n : ℝ) * A + target.coefficientSum) := by
  let fixed := (decodeInitialization z).1
  let parameters := (decodeInitialization z).2
  let updated := simultaneousStep parameters (populationGradient fixed parameters target.eval) eta
  let S : ℝ := B + (n : ℝ) * A + target.coefficientSum
  have hBias : |updated.outputBias| ≤ B + |eta| * S := by
    dsimp [updated, parameters, fixed, S]
    exact fullEntryEvent_abs_populationGradientStep_outputBias_le
      B A W H eta hB hA z hz target
  have hAmplitude (k : Fin n) : |updated.outputAmplitude k| ≤ A + |eta| * S := by
    dsimp [updated, parameters, fixed, S]
    exact fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
      B A W H eta hB hA z hz target k
  have hAmplitudeSum :
      (∑ k, |updated.outputAmplitude k|) ≤ (n : ℝ) * (A + |eta| * S) := by
    calc
      (∑ k, |updated.outputAmplitude k|) ≤ ∑ _k : Fin n, (A + |eta| * S) :=
        Finset.sum_le_sum fun k _ => hAmplitude k
      _ = (n : ℝ) * (A + |eta| * S) := by
        simp
        ring
  change |network fixed updated x| ≤ B + (n : ℝ) * A + ((n : ℝ) + 1) * |eta| * S
  calc
    |network fixed updated x| ≤ |updated.outputBias| + ∑ k, |updated.outputAmplitude k| :=
      abs_network_le_outputBias_add_amplitudeSum fixed updated x
    _ ≤ (B + |eta| * S) + (n : ℝ) * (A + |eta| * S) :=
      add_le_add hBias hAmplitudeSum
    _ = B + (n : ℝ) * A + ((n : ℝ) + 1) * |eta| * S := by ring

/-- On the full entry event, the residual after one exact population-gradient
kick is bounded by the corresponding post-kick network envelope plus the
fixed target coefficient envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_residual_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (x : ℝ) :
    |residual (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta)
        target.eval x| ≤
      B + (n : ℝ) * A + ((n : ℝ) + 1) * |eta| *
        (B + (n : ℝ) * A + target.coefficientSum) + target.coefficientSum := by
  let fixed := (decodeInitialization z).1
  let parameters := (decodeInitialization z).2
  let updated := simultaneousStep parameters (populationGradient fixed parameters target.eval) eta
  let S : ℝ := B + (n : ℝ) * A + target.coefficientSum
  have hBias : |updated.outputBias| ≤ B + |eta| * S := by
    dsimp [updated, parameters, fixed, S]
    exact fullEntryEvent_abs_populationGradientStep_outputBias_le
      B A W H eta hB hA z hz target
  have hAmplitude (k : Fin n) : |updated.outputAmplitude k| ≤ A + |eta| * S := by
    dsimp [updated, parameters, fixed, S]
    exact fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
      B A W H eta hB hA z hz target k
  have hAmplitudeSum :
      (∑ k, |updated.outputAmplitude k|) ≤ (n : ℝ) * (A + |eta| * S) := by
    calc
      (∑ k, |updated.outputAmplitude k|) ≤ ∑ _k : Fin n, (A + |eta| * S) :=
        Finset.sum_le_sum fun k _ => hAmplitude k
      _ = (n : ℝ) * (A + |eta| * S) := by
        simp
        ring
  change |residual fixed updated target.eval x| ≤
    B + (n : ℝ) * A + ((n : ℝ) + 1) * |eta| * S + target.coefficientSum
  calc
    |residual fixed updated target.eval x| ≤
        |updated.outputBias| + ∑ k, |updated.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ :=
      abs_residual_trig_le_outputBias_add_amplitudeSum_add_coefficientSum fixed updated target x
    _ = (|updated.outputBias| + ∑ k, |updated.outputAmplitude k|) +
        target.coefficientSum := by
          unfold RealTrigPolynomial.coefficientSum
          ring
    _ ≤ ((B + |eta| * S) + (n : ℝ) * (A + |eta| * S)) + target.coefficientSum :=
      add_le_add (add_le_add hBias hAmplitudeSum) (le_refl _)
    _ = B + (n : ℝ) * A + ((n : ℝ) + 1) * |eta| * S +
        target.coefficientSum := by ring

end

end MMNNTrain
