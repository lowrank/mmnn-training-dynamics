import MMNNTrain.InitializationFirstKickOutputBounds
import MMNNTrain.InitializationFirstKickTrainableBounds
import MMNNTrain.InitializationBasicEntryUniformChord
import MMNNTrain.ResidualChordBounds

/-!
Deterministic network and residual chord envelopes after the first exact
population-gradient kick.  They use only the full-entry parameter bounds and
do not provide the missing lower shell geometry.
-/

namespace MMNNTrain

noncomputable section

private theorem fullEntryEvent_networkLipschitzEnvelope_populationGradientStep_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    networkLipschitzEnvelope (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) ≤
      (n : ℝ) ^ 2 * (r : ℝ) *
        (A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)) * W *
        (H + |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) := by
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta
  let outputEnvelope : ℝ := A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)
  let hiddenEnvelope : ℝ := H + |eta| * ((n : ℝ) * A * W) *
    (B + (n : ℝ) * A + target.coefficientSum)
  have hresidual : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have houtput_nonneg : 0 ≤ outputEnvelope := by
    dsimp [outputEnvelope]
    exact add_nonneg hA (mul_nonneg (abs_nonneg eta) hresidual)
  have houtput (k : Fin n) : |updated.outputAmplitude k| ≤ outputEnvelope := by
    simpa only [updated, outputEnvelope] using
      fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
        B A W H eta hB hA z hz target k
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  have hhidden (i : Fin r) (j : Fin n) :
      |updated.hiddenWeight i j| ≤ hiddenEnvelope := by
    simpa only [updated, hiddenEnvelope] using
      fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
        B A W H eta hB hA hW z hz target i j
  have hinner (i : Fin r) :
      ∑ j, |updated.hiddenWeight i j| ≤ (n : ℝ) * hiddenEnvelope := by
    calc
      ∑ j, |updated.hiddenWeight i j| ≤ ∑ _j : Fin n, hiddenEnvelope := by
        apply Finset.sum_le_sum
        intro j _
        exact hhidden i j
      _ = (n : ℝ) * hiddenEnvelope := by simp
  have houterSum (k : Fin n) :
      ∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |updated.hiddenWeight i j| ≤
        (r : ℝ) * W * ((n : ℝ) * hiddenEnvelope) := by
    calc
      ∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |updated.hiddenWeight i j| ≤
          ∑ _i : Fin r, W * ((n : ℝ) * hiddenEnvelope) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul (houter k i) (hinner i)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW
      _ = (r : ℝ) * W * ((n : ℝ) * hiddenEnvelope) := by simp [mul_assoc]
  change ∑ k, |updated.outputAmplitude k| *
      (∑ i, |(decodeInitialization z).1.outerWeight k i| *
        ∑ j, |updated.hiddenWeight i j|) ≤ _
  calc
    ∑ k, |updated.outputAmplitude k| *
        (∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |updated.hiddenWeight i j|) ≤
        ∑ _k : Fin n, outputEnvelope *
          ((r : ℝ) * W * ((n : ℝ) * hiddenEnvelope)) := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul (houtput k) (houterSum k)
              (Finset.sum_nonneg fun i _ =>
                mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
              houtput_nonneg
    _ = (n : ℝ) ^ 2 * (r : ℝ) * outputEnvelope * W * hiddenEnvelope := by
      simp [mul_assoc]
      ring
    _ = _ := by rfl

/-- On full entry, the network after one exact population-gradient kick has
the scalar source-chord envelope obtained from the post-kick block bounds. -/
theorem fullEntryEvent_abs_populationGradientStep_network_sub_le_scalar
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (x y : ℝ) :
    |network (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) x -
      network (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) y| ≤
      ((n : ℝ) ^ 2 * (r : ℝ) *
        (A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)) * W *
        (H + |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) * |x - y| := by
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hraw := abs_network_sub_le_weighted_outer_hidden_sum_of_abs_innerFrequency_le_one
    (decodeInitialization z).1 updated x y hfrequency
  have henvelope := fullEntryEvent_networkLipschitzEnvelope_populationGradientStep_le
    B A W H eta hB hA hW z hz target
  calc
    |network (decodeInitialization z).1 updated x -
        network (decodeInitialization z).1 updated y| ≤
        |x - y| * networkLipschitzEnvelope (decodeInitialization z).1 updated := by
          simpa only [networkLipschitzEnvelope, mul_comm] using hraw
    _ ≤ |x - y| *
        ((n : ℝ) ^ 2 * (r : ℝ) *
          (A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)) * W *
          (H + |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))) :=
      mul_le_mul_of_nonneg_left henvelope (abs_nonneg _)
    _ = _ := by ring

/-- The corresponding first-kick residual source-chord envelope is obtained
by adding the fixed target Lipschitz envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_residual_sub_le_scalar
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (x y : ℝ) :
    |residual (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) target.eval x -
      residual (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) target.eval y| ≤
      (((n : ℝ) ^ 2 * (r : ℝ) *
          (A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)) * W *
          (H + |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))) +
        target.lipschitzEnvelope) * |x - y| := by
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hraw := abs_residual_sub_le_network_add_target_lipschitzEnvelope
    (decodeInitialization z).1 updated target x y hfrequency
  have henvelope := fullEntryEvent_networkLipschitzEnvelope_populationGradientStep_le
    B A W H eta hB hA hW z hz target
  calc
    |residual (decodeInitialization z).1 updated target.eval x -
        residual (decodeInitialization z).1 updated target.eval y| ≤
        (networkLipschitzEnvelope (decodeInitialization z).1 updated +
          target.lipschitzEnvelope) * |x - y| := hraw
    _ ≤ (((n : ℝ) ^ 2 * (r : ℝ) *
          (A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)) * W *
          (H + |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))) +
          target.lipschitzEnvelope) * |x - y| :=
      mul_le_mul_of_nonneg_right (add_le_add henvelope le_rfl) (abs_nonneg _)

end

end MMNNTrain
