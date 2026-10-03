import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryStoppedBallCaps
import MMNNTrain.Model.Operators.OuterFeatureL2StoppedBall
import MMNNTrain.Model.Calculus.ResidualL2OutputDecomposition

/-!
The decoded full-entry initialization controls the normalized `L²` motion of
the actual residual on a trainable Euclidean/Frobenius ball.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The change in outer-feature synthesis from a decoded full-entry center is
bounded by output-amplitude and outer-feature stopped-ball motion. -/
theorem fullEntryEvent_norm_sub_outerFeatureSynthesis_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius) :
    ‖outerFeatureSynthesis (decodeInitialization z).1 parameters parameters.outputAmplitude -
        outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
          (decodeInitialization z).2.outputAmplitude‖ ≤
      (n : ℝ) * radius +
        (n : ℝ) * A * ((r : ℝ) * W * ((n : ℝ) + 1) * radius) := by
  let fixed := (decodeInitialization z).1
  let center := (decodeInitialization z).2
  let featureCap : ℝ := (r : ℝ) * W * ((n : ℝ) + 1) * radius
  have hdistance : 0 ≤ trainableEuclideanDistance center parameters := by
    unfold trainableEuclideanDistance
    exact dist_nonneg
  have hradius : 0 ≤ radius := hdistance.trans hball
  have hfeatureCap : 0 ≤ featureCap := by
    dsimp only [featureCap]
    positivity
  have hrow (k : Fin n) : ∑ i, |fixed.outerWeight k i| ≤ (r : ℝ) * W := by
    dsimp only [fixed]
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeature (k : Fin n) :
      ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ≤ featureCap := by
    rw [norm_sub_rev]
    calc
      ‖outerFeatureL2 fixed center k - outerFeatureL2 fixed parameters k‖ ≤
          (∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1) * radius :=
        norm_sub_outerFeatureL2_le_of_trainableEuclideanDistance_le
          fixed center parameters k radius hball
      _ ≤ ((r : ℝ) * W) * ((n : ℝ) + 1) * radius := by
        calc
          (∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1) * radius =
              (∑ i, |fixed.outerWeight k i|) * (((n : ℝ) + 1) * radius) := by
            ring
          _ ≤ ((r : ℝ) * W) * (((n : ℝ) + 1) * radius) := by
            exact mul_le_mul_of_nonneg_right (hrow k)
              (mul_nonneg (by positivity) hradius)
          _ = ((r : ℝ) * W) * ((n : ℝ) + 1) * radius := by
            ring
      _ = featureCap := by
        dsimp only [featureCap]
  have hcenter (k : Fin n) : |center.outputAmplitude k| ≤ A := by
    dsimp only [center]
    exact (fullEntryEvent_decoded_outputBlock_bounds B A W H z hz).2 k
  have hampEq :
      outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
          outerFeatureSynthesis fixed parameters center.outputAmplitude =
        outerFeatureSynthesis fixed parameters
          (fun k ↦ parameters.outputAmplitude k - center.outputAmplitude k) := by
    unfold outerFeatureSynthesis
    rw [← Finset.sum_sub_distrib]
    simp only [sub_smul]
  have hamp :
      ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
          outerFeatureSynthesis fixed parameters center.outputAmplitude‖ ≤
        (n : ℝ) * radius := by
    rw [hampEq]
    calc
      ‖outerFeatureSynthesis fixed parameters
          (fun k ↦ parameters.outputAmplitude k - center.outputAmplitude k)‖ ≤
          ∑ k, |parameters.outputAmplitude k - center.outputAmplitude k| :=
        norm_outerFeatureSynthesis_le_sum_abs fixed parameters _
      _ ≤ ∑ _k : Fin n, radius := by
        apply Finset.sum_le_sum
        intro k _
        exact
          (abs_outputAmplitude_sub_le_trainableEuclideanDistance center parameters k).trans hball
      _ = (n : ℝ) * radius := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeatureSynthesis :
      ‖outerFeatureSynthesis fixed parameters center.outputAmplitude -
          outerFeatureSynthesis fixed center center.outputAmplitude‖ ≤
        (n : ℝ) * A * featureCap := by
    calc
      ‖outerFeatureSynthesis fixed parameters center.outputAmplitude -
          outerFeatureSynthesis fixed center center.outputAmplitude‖ ≤
          ∑ k, |center.outputAmplitude k| * featureCap :=
        norm_sub_outerFeatureSynthesis_le_of_outerFeatureL2_close
          fixed center parameters center.outputAmplitude featureCap hfeature
      _ ≤ ∑ _k : Fin n, A * featureCap := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (hcenter k) hfeatureCap
      _ = (n : ℝ) * A * featureCap := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hsplit :
      outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
          outerFeatureSynthesis fixed center center.outputAmplitude =
        (outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
          outerFeatureSynthesis fixed parameters center.outputAmplitude) +
          (outerFeatureSynthesis fixed parameters center.outputAmplitude -
            outerFeatureSynthesis fixed center center.outputAmplitude) := by
    abel
  rw [hsplit]
  calc
    ‖(outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
        outerFeatureSynthesis fixed parameters center.outputAmplitude) +
        (outerFeatureSynthesis fixed parameters center.outputAmplitude -
          outerFeatureSynthesis fixed center center.outputAmplitude)‖ ≤
        ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
          outerFeatureSynthesis fixed parameters center.outputAmplitude‖ +
          ‖outerFeatureSynthesis fixed parameters center.outputAmplitude -
            outerFeatureSynthesis fixed center center.outputAmplitude‖ := norm_add_le _ _
    _ ≤ (n : ℝ) * radius + (n : ℝ) * A * featureCap := by
      gcongr
    _ = (n : ℝ) * radius +
        (n : ℝ) * A * ((r : ℝ) * W * ((n : ℝ) + 1) * radius) := by
      rfl

/-- The full residual changes by at most the output-bias motion plus the
stopped-ball synthesis displacement. -/
theorem fullEntryEvent_norm_sub_residualL2_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius)
    (target : RealTrigPolynomial) :
    ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval‖ ≤
      radius + ((n : ℝ) * radius +
        (n : ℝ) * A * ((r : ℝ) * W * ((n : ℝ) + 1) * radius)) := by
  let fixed := (decodeInitialization z).1
  let center := (decodeInitialization z).2
  have hdistance : 0 ≤ trainableEuclideanDistance center parameters := by
    unfold trainableEuclideanDistance
    exact dist_nonneg
  have hradius : 0 ≤ radius := hdistance.trans hball
  have hbiasAbs : |parameters.outputBias - center.outputBias| ≤ radius :=
    (abs_outputBias_sub_le_trainableEuclideanDistance center parameters).trans hball
  have hbias :
      ‖(parameters.outputBias - center.outputBias) • RealTrigPolynomial.oneL2‖ ≤ radius := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |parameters.outputBias - center.outputBias| * ‖RealTrigPolynomial.oneL2‖ ≤
          radius * ‖RealTrigPolynomial.oneL2‖ := by
        exact mul_le_mul_of_nonneg_right hbiasAbs (norm_nonneg _)
      _ ≤ radius * 1 := by
        exact mul_le_mul_of_nonneg_left RealTrigPolynomial.norm_oneL2_le_one hradius
      _ = radius := by ring
  have hsynthesis :=
    fullEntryEvent_norm_sub_outerFeatureSynthesis_le_of_trainableEuclideanDistance_le
      B A W H radius hW z hz parameters hball
  have hsplit :
      residualL2 fixed parameters target.continuous_eval -
          residualL2 fixed center target.continuous_eval =
        (parameters.outputBias - center.outputBias) • RealTrigPolynomial.oneL2 +
          (outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
            outerFeatureSynthesis fixed center center.outputAmplitude) := by
    rw [residualL2_eq_outputBias_smul_oneL2_add_synthesis_sub_evalL2,
      residualL2_eq_outputBias_smul_oneL2_add_synthesis_sub_evalL2, sub_smul]
    abel
  rw [hsplit]
  calc
    ‖(parameters.outputBias - center.outputBias) • RealTrigPolynomial.oneL2 +
        (outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
          outerFeatureSynthesis fixed center center.outputAmplitude)‖ ≤
        ‖(parameters.outputBias - center.outputBias) • RealTrigPolynomial.oneL2‖ +
          ‖outerFeatureSynthesis fixed parameters parameters.outputAmplitude -
            outerFeatureSynthesis fixed center center.outputAmplitude‖ := norm_add_le _ _
    _ ≤ radius + ((n : ℝ) * radius +
        (n : ℝ) * A * ((r : ℝ) * W * ((n : ℝ) + 1) * radius)) := by
      exact add_le_add hbias hsynthesis

end

end MMNNTrain
