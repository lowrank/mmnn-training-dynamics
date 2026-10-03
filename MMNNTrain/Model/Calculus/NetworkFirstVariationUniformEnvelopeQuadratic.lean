import MMNNTrain.Model.Calculus.SecondVariationUniformEnvelope
import Mathlib.Algebra.Order.Chebyshev

/-!
Quadratic control of the uniform first-variation envelope.

The outer-phase input is stated as a homogeneous directional estimate, so
the conclusion is genuinely quadratic in the full trainable direction.
-/

namespace MMNNTrain

noncomputable section

/-- A homogeneous uniform outer-phase bound gives an explicit quadratic bound
for the scalar-cap first-variation envelope. -/
theorem networkFirstVariationUniformEnvelope_sq_le_of_outerPhaseDirectionalEnvelope_le
    {n r : ℕ} (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (U P : ℝ) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hphase : ∀ k, outerPhaseDirectionalEnvelope fixed direction k ≤
      P * Real.sqrt (trainableNormSq direction)) :
    networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ^ 2 ≤
      (4 * ((n : ℝ) + 1) + 2 * ((n : ℝ) * U * P) ^ 2) * trainableNormSq direction := by
  have hnorm : 0 ≤ trainableNormSq direction := trainableNormSq_nonneg direction
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hAmplitudeSq : 0 ≤ ∑ k, direction.outputAmplitude k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hHiddenBiasSq : 0 ≤ ∑ i, direction.hiddenBias i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hHiddenWeightSq : 0 ≤ ∑ i, ∑ j, direction.hiddenWeight i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have houtputSq : direction.outputBias ^ 2 + ∑ k, direction.outputAmplitude k ^ 2 ≤
      trainableNormSq direction := by
    rw [trainableNormSq_eq_sum_squares]
    linarith
  have hAmplitudeL1Sq : (∑ k, |direction.outputAmplitude k|) ^ 2 ≤
      (n : ℝ) * ∑ k, direction.outputAmplitude k ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun k ↦ |direction.outputAmplitude k|))
  have hblockTerm : 2 * direction.outputBias ^ 2 +
      2 * ((n : ℝ) * ∑ k, direction.outputAmplitude k ^ 2) ≤
      2 * (((n : ℝ) + 1) *
        (direction.outputBias ^ 2 + ∑ k, direction.outputAmplitude k ^ 2)) := by
    have hnb : 0 ≤ (n : ℝ) * direction.outputBias ^ 2 :=
      mul_nonneg hn (sq_nonneg _)
    have hna : 0 ≤ (n : ℝ) * ∑ k, direction.outputAmplitude k ^ 2 :=
      mul_nonneg hn hAmplitudeSq
    nlinarith
  have hfirstBlockSq : (|direction.outputBias| +
      ∑ k, |direction.outputAmplitude k|) ^ 2 ≤
      2 * (((n : ℝ) + 1) * trainableNormSq direction) := by
    calc
      (|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) ^ 2 ≤
          2 * |direction.outputBias| ^ 2 +
            2 * (∑ k, |direction.outputAmplitude k|) ^ 2 := by
        nlinarith [sq_nonneg (|direction.outputBias| -
          ∑ k, |direction.outputAmplitude k|)]
      _ = 2 * direction.outputBias ^ 2 +
            2 * (∑ k, |direction.outputAmplitude k|) ^ 2 := by rw [sq_abs]
      _ ≤ 2 * direction.outputBias ^ 2 +
            2 * ((n : ℝ) * ∑ k, direction.outputAmplitude k ^ 2) := by
        apply add_le_add (le_refl _)
        exact mul_le_mul_of_nonneg_left hAmplitudeL1Sq (by norm_num)
      _ ≤ 2 * (((n : ℝ) + 1) *
            (direction.outputBias ^ 2 + ∑ k, direction.outputAmplitude k ^ 2)) := hblockTerm
      _ ≤ 2 * (((n : ℝ) + 1) * trainableNormSq direction) := by
        have hsucc : 0 ≤ (n : ℝ) + 1 := by linarith
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left houtputSq hsucc
        · norm_num
  have hphaseSum : (∑ k, U * outerPhaseDirectionalEnvelope fixed direction k) ≤
      (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction) := by
    calc
      (∑ k, U * outerPhaseDirectionalEnvelope fixed direction k) ≤
          ∑ _k : Fin n, U * (P * Real.sqrt (trainableNormSq direction)) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (hphase k) hU
      _ = (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction) := by
        simp [mul_assoc]
  have hphaseNonneg : 0 ≤ (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hn hU) hP) (Real.sqrt_nonneg _)
  have hfirst : networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ≤
      (|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) +
        (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction) := by
    unfold networkFirstVariationUniformEnvelope
    calc
      |direction.outputBias| + ∑ k, (|direction.outputAmplitude k| +
          U * outerPhaseDirectionalEnvelope fixed direction k) =
          (|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) +
            ∑ k, U * outerPhaseDirectionalEnvelope fixed direction k := by
        rw [Finset.sum_add_distrib]
        ring
      _ ≤ (|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) +
            (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction) :=
        by linarith
  have hfirstNonneg : 0 ≤ networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) :=
    networkFirstVariationUniformEnvelope_nonneg fixed direction (fun _ ↦ U) (fun _ ↦ hU)
  have hsumNonneg : 0 ≤ |direction.outputBias| + ∑ k, |direction.outputAmplitude k| := by
    positivity
  have hrightNonneg : 0 ≤ (|direction.outputBias| +
      ∑ k, |direction.outputAmplitude k|) +
      (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction) :=
    add_nonneg hsumNonneg hphaseNonneg
  have hfirstSq : networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ^ 2 ≤
      ((|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) +
        (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction)) ^ 2 := by
    apply (sq_le_sq (a := networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U))
      (b := (|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) +
        (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction))).mpr
    rw [abs_of_nonneg hfirstNonneg, abs_of_nonneg hrightNonneg]
    exact hfirst
  have hphaseSq : ((n : ℝ) * U * P * Real.sqrt (trainableNormSq direction)) ^ 2 =
      ((n : ℝ) * U * P) ^ 2 * trainableNormSq direction := by
    rw [mul_pow, Real.sq_sqrt hnorm]
  calc
    networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ^ 2 ≤
        ((|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) +
          (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction)) ^ 2 := hfirstSq
    _ ≤ 2 * (|direction.outputBias| + ∑ k, |direction.outputAmplitude k|) ^ 2 +
          2 * ((n : ℝ) * U * P * Real.sqrt (trainableNormSq direction)) ^ 2 := by
      nlinarith [sq_nonneg ((|direction.outputBias| +
        ∑ k, |direction.outputAmplitude k|) -
          (n : ℝ) * U * P * Real.sqrt (trainableNormSq direction))]
    _ ≤ 2 * (2 * (((n : ℝ) + 1) * trainableNormSq direction)) +
          2 * (((n : ℝ) * U * P) ^ 2 * trainableNormSq direction) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hfirstBlockSq (by norm_num)
      · rw [hphaseSq]
    _ = (4 * ((n : ℝ) + 1) + 2 * ((n : ℝ) * U * P) ^ 2) *
          trainableNormSq direction := by ring

end

end MMNNTrain
