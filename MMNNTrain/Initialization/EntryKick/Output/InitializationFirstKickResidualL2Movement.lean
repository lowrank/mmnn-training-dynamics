import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickResidualL2Split
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickOuterFeatureMovement
import MMNNTrain.Model.Operators.OuterCovarianceUpperBound

/-!
An explicit normalized-`L²` displacement estimate for the literal first
population-gradient residual.  This is the deterministic input needed to
transport a lower covariance form at the raw residual to the post-kick
residual; it makes no such lower-form or probability assertion itself.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On full entry, the exact first population-gradient update moves the
residual in normalized source `L²` by the displayed finite scalar.  The three
terms respectively control the hidden-feature motion, output-bias correction,
and output-amplitude correction in the exact first-kick decomposition. -/
theorem fullEntryEvent_norm_sub_residualL2_populationGradientStep_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (eta : ℝ) :
    ‖residualL2 (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.continuous_eval -
      residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |eta| *
          (B + (n : ℝ) * A + target.coefficientSum) := by
  let R : ℝ := B + (n : ℝ) * A + target.coefficientSum
  let E : ℝ := (r : ℝ) * W *
    (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) * R)
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    eta
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact mul_nonneg (mul_nonneg (by positivity) hW)
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num) (by positivity))
            (abs_nonneg _))
          (mul_nonneg (mul_nonneg (by positivity) hA) hW))
        hR)
  have hfeature (k : Fin n) :
      ‖outerFeatureL2 (decodeInitialization z).1 updated k -
        outerFeatureL2 (decodeInitialization z).1 (decodeInitialization z).2 k‖ ≤ E := by
    dsimp only [updated, E]
    rw [norm_sub_rev]
    simpa only [R] using
      fullEntryEvent_norm_sub_outerFeatureL2_populationGradientStep_le
        B A W H hB hA hW z hz target hn eta k
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hsynthesis :
      ‖outerFeatureSynthesis (decodeInitialization z).1 updated
          (decodeInitialization z).2.outputAmplitude -
        outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
          (decodeInitialization z).2.outputAmplitude‖ ≤
        (n : ℝ) * A * E := by
    calc
      ‖outerFeatureSynthesis (decodeInitialization z).1 updated
          (decodeInitialization z).2.outputAmplitude -
        outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
          (decodeInitialization z).2.outputAmplitude‖ ≤
          ∑ k, |(decodeInitialization z).2.outputAmplitude k| * E :=
        norm_sub_outerFeatureSynthesis_le_of_outerFeatureL2_close
          (decodeInitialization z).1 (decodeInitialization z).2 updated
          (decodeInitialization z).2.outputAmplitude E hfeature
      _ ≤ ∑ _k : Fin n, A * E := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (houtput.2 k) hE
      _ = (n : ℝ) * A * E := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hresidual (y : ℝ) :
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| ≤ R := by
    simpa only [R] using
      fullEntryEvent_abs_decodedInitialization_residual_le B A W H hB hA z hz target y
  have hintegral :
      |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
        ∂normalizedIntervalMeasure| ≤ R :=
    abs_integral_normalizedIntervalMeasure_le_of_abs_le hresidual
  have hcorrection (k : Fin n) :
      |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
        ∂normalizedIntervalMeasure| ≤ R := by
    apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
    intro y
    rw [abs_mul]
    calc
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| *
          |outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y| ≤ R * 1 :=
        mul_le_mul (hresidual y)
          (abs_outerFeature_le_one (decodeInitialization z).1 (decodeInitialization z).2 k y)
          (abs_nonneg _) hR
      _ = R := by ring
  have hcorrectionSynthesis :
      ‖outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
        ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
          outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
          ∂normalizedIntervalMeasure)‖ ≤ (n : ℝ) * R := by
    calc
      ‖outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
        ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
          outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
          ∂normalizedIntervalMeasure)‖ ≤
          ∑ k, |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
            ∂normalizedIntervalMeasure| :=
        norm_outerFeatureSynthesis_le_sum_abs (decodeInitialization z).1 updated _
      _ ≤ ∑ _k : Fin n, R := Finset.sum_le_sum fun k _ => hcorrection k
      _ = (n : ℝ) * R := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbiasCorrection :
      ‖(eta * ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
          ∂normalizedIntervalMeasure) • RealTrigPolynomial.oneL2‖ ≤ |eta| * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc
      |eta| * |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
          ∂normalizedIntervalMeasure| * ‖RealTrigPolynomial.oneL2‖ ≤
          (|eta| * R) * ‖RealTrigPolynomial.oneL2‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hintegral (abs_nonneg _)) (norm_nonneg _)
      _ ≤ (|eta| * R) * 1 :=
        mul_le_mul_of_nonneg_left RealTrigPolynomial.norm_oneL2_le_one
          (mul_nonneg (abs_nonneg _) hR)
      _ = |eta| * R := by ring
  have hscaledCorrection :
      ‖eta • outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
        ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
          outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
          ∂normalizedIntervalMeasure)‖ ≤ |eta| * ((n : ℝ) * R) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hcorrectionSynthesis (abs_nonneg _)
  have hdiff :
      residualL2 (decodeInitialization z).1 updated target.continuous_eval -
        residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval =
        (outerFeatureSynthesis (decodeInitialization z).1 updated
          (decodeInitialization z).2.outputAmplitude -
          outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
            (decodeInitialization z).2.outputAmplitude) -
          (eta * ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
            ∂normalizedIntervalMeasure) • RealTrigPolynomial.oneL2 -
          eta • outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
            ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
              outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
              ∂normalizedIntervalMeasure) := by
    dsimp only [updated]
    rw [residualL2_populationGradientStep_outputBlock_split_expanded,
      residualL2_eq_outputBias_smul_oneL2_add_synthesis_sub_evalL2]
    abel
  rw [show residualL2 (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta) target.continuous_eval =
      residualL2 (decodeInitialization z).1 updated target.continuous_eval by rfl, hdiff]
  calc
    ‖(outerFeatureSynthesis (decodeInitialization z).1 updated
          (decodeInitialization z).2.outputAmplitude -
        outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
          (decodeInitialization z).2.outputAmplitude) -
        (eta * ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
          ∂normalizedIntervalMeasure) • RealTrigPolynomial.oneL2 -
        eta • outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
          ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
            ∂normalizedIntervalMeasure)‖ ≤
        ‖outerFeatureSynthesis (decodeInitialization z).1 updated
            (decodeInitialization z).2.outputAmplitude -
          outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
            (decodeInitialization z).2.outputAmplitude‖ +
          ‖(eta * ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
            ∂normalizedIntervalMeasure) • RealTrigPolynomial.oneL2‖ +
          ‖eta • outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
            ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
              outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
              ∂normalizedIntervalMeasure)‖ := by
      calc
        _ ≤ ‖(outerFeatureSynthesis (decodeInitialization z).1 updated
              (decodeInitialization z).2.outputAmplitude -
            outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
              (decodeInitialization z).2.outputAmplitude) -
            (eta * ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
              ∂normalizedIntervalMeasure) • RealTrigPolynomial.oneL2‖ +
            ‖eta • outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
              ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
                outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
                ∂normalizedIntervalMeasure)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) (le_refl _)
    _ ≤ (n : ℝ) * A * E + |eta| * R + |eta| * ((n : ℝ) * R) := by
      gcongr
    _ = (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |eta| *
          (B + (n : ℝ) * A + target.coefficientSum) := by
      dsimp only [E, R]
      ring

end

end MMNNTrain
