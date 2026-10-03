import MMNNTrain.Model.Calculus.SecondVariationUniformEnvelope

/-!
Quadratic control of the uniform second-variation envelope.

The phase hypothesis is deliberately scaled by the Euclidean norm of the
direction.  Consequently the resulting curvature coefficient is quadratic
in that direction, as required for a gradient-descent Taylor remainder.
-/

namespace MMNNTrain

noncomputable section

/-- A scalar output-amplitude cap and a norm-scaled uniform phase envelope make the
uniform second-variation envelope quadratic in the trainable direction. -/
theorem networkSecondVariationUniformEnvelope_le_quadratic_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (outputAmplitudeCap : Fin n → ℝ) (U P : ℝ) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (houtputAmplitudeCap : ∀ k, outputAmplitudeCap k ≤ U)
    (hphase : ∀ k, outerPhaseDirectionalEnvelope fixed direction k ≤
      P * Real.sqrt (trainableNormSq direction)) :
    networkSecondVariationUniformEnvelope fixed direction outputAmplitudeCap ≤
      (n : ℝ) * (2 * P + U * P ^ 2) * trainableNormSq direction := by
  let directionNorm := Real.sqrt (trainableNormSq direction)
  have hdirectionNorm : 0 ≤ directionNorm := Real.sqrt_nonneg _
  have hdirectionNormSq : directionNorm ^ 2 = trainableNormSq direction := by
    dsimp only [directionNorm]
    rw [Real.sq_sqrt (trainableNormSq_nonneg direction)]
  have hphaseNonneg (k : Fin n) :
      0 ≤ outerPhaseDirectionalEnvelope fixed direction k :=
    outerPhaseDirectionalEnvelope_nonneg fixed direction k
  have hscaledPhaseNonneg : 0 ≤ P * directionNorm :=
    mul_nonneg hP hdirectionNorm
  have hterm (k : Fin n) :
      2 * |direction.outputAmplitude k| * outerPhaseDirectionalEnvelope fixed direction k +
        outputAmplitudeCap k * outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
          (2 * P + U * P ^ 2) * trainableNormSq direction := by
    have hfirst : 2 * |direction.outputAmplitude k| *
        outerPhaseDirectionalEnvelope fixed direction k ≤
        2 * P * trainableNormSq direction := by
      have hcoordinateSq : direction.outputAmplitude k ^ 2 ≤ trainableNormSq direction := by
        rw [trainableNormSq_eq_sum_squares]
        have houtputAmplitude : direction.outputAmplitude k ^ 2 ≤
            ∑ l, direction.outputAmplitude l ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        have houtputBias : 0 ≤ direction.outputBias ^ 2 := sq_nonneg _
        have hhiddenBias : 0 ≤ ∑ i, direction.hiddenBias i ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hhiddenWeight : 0 ≤ ∑ i, ∑ j, direction.hiddenWeight i j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      have hcoordinate : |direction.outputAmplitude k| ≤ directionNorm := by
        apply (sq_le_sq₀ (abs_nonneg _) hdirectionNorm).mp
        rw [sq_abs, hdirectionNormSq]
        exact hcoordinateSq
      have hphase' : outerPhaseDirectionalEnvelope fixed direction k ≤ P * directionNorm := by
        simpa only [directionNorm] using hphase k
      have hproduct : |direction.outputAmplitude k| *
          outerPhaseDirectionalEnvelope fixed direction k ≤
          directionNorm * (P * directionNorm) :=
        mul_le_mul hcoordinate hphase' (hphaseNonneg k) hdirectionNorm
      calc
        2 * |direction.outputAmplitude k| * outerPhaseDirectionalEnvelope fixed direction k ≤
            2 * (directionNorm * (P * directionNorm)) := by
          rw [show 2 * |direction.outputAmplitude k| *
              outerPhaseDirectionalEnvelope fixed direction k =
              2 * (|direction.outputAmplitude k| *
                outerPhaseDirectionalEnvelope fixed direction k) by ring]
          exact mul_le_mul_of_nonneg_left hproduct (by norm_num)
        _ = 2 * P * trainableNormSq direction := by
          rw [← hdirectionNormSq]
          ring
    have hphase' : outerPhaseDirectionalEnvelope fixed direction k ≤ P * directionNorm := by
      simpa only [directionNorm] using hphase k
    have hphaseSq : outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
        (P * directionNorm) ^ 2 := by
      apply (sq_le_sq (a := outerPhaseDirectionalEnvelope fixed direction k)
        (b := P * directionNorm)).mpr
      rw [abs_of_nonneg (hphaseNonneg k), abs_of_nonneg hscaledPhaseNonneg]
      exact hphase'
    have hsecond : outputAmplitudeCap k * outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
        U * P ^ 2 * trainableNormSq direction := by
      calc
        outputAmplitudeCap k * outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
            U * outerPhaseDirectionalEnvelope fixed direction k ^ 2 :=
          mul_le_mul_of_nonneg_right (houtputAmplitudeCap k) (sq_nonneg _)
        _ ≤ U * (P * directionNorm) ^ 2 :=
          mul_le_mul_of_nonneg_left hphaseSq hU
        _ = U * P ^ 2 * trainableNormSq direction := by
          rw [← hdirectionNormSq]
          ring
    calc
      2 * |direction.outputAmplitude k| * outerPhaseDirectionalEnvelope fixed direction k +
          outputAmplitudeCap k * outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
          2 * P * trainableNormSq direction + U * P ^ 2 * trainableNormSq direction :=
        add_le_add hfirst hsecond
      _ = (2 * P + U * P ^ 2) * trainableNormSq direction := by ring
  unfold networkSecondVariationUniformEnvelope
  calc
    ∑ k, (2 * |direction.outputAmplitude k| * outerPhaseDirectionalEnvelope fixed direction k +
        outputAmplitudeCap k * outerPhaseDirectionalEnvelope fixed direction k ^ 2) ≤
        ∑ _k : Fin n, (2 * P + U * P ^ 2) * trainableNormSq direction :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * (2 * P + U * P ^ 2) * trainableNormSq direction := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
