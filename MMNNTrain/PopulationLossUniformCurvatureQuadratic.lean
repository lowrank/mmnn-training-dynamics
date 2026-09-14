import MMNNTrain.OuterPhaseDirectionalEnvelopeQuadratic
import MMNNTrain.NetworkFirstVariationUniformEnvelopeQuadratic
import MMNNTrain.NetworkSecondVariationUniformEnvelopeQuadratic

/-!
Quadratic domination of the explicit uniform population-loss curvature
envelope from a finite outer-row energy cap.
-/

namespace MMNNTrain

noncomputable section

/-- The explicit scalar multiplying the squared trainable direction in the
uniform curvature estimate from a row-energy cap. -/
def populationLossLineUniformCurvatureQuadraticConstant
    (n : ℕ) (residualCap outputAmplitudeCap rowEnergy : ℝ) : ℝ :=
  4 * ((n : ℝ) + 1) +
    2 * ((n : ℝ) * outputAmplitudeCap *
      Real.sqrt (((n : ℝ) + 1) * rowEnergy)) ^ 2 +
    residualCap * (n : ℝ) *
      (2 * Real.sqrt (((n : ℝ) + 1) * rowEnergy) +
        outputAmplitudeCap * (Real.sqrt (((n : ℝ) + 1) * rowEnergy) ^ 2))

/-- A uniform outer-row squared-energy cap makes the explicit scalar-cap
population-loss curvature envelope quadratic in its trainable direction. -/
theorem populationLossLineUniformCurvatureEnvelope_le_quadratic_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (residualCap outputAmplitudeCap rowEnergy : ℝ)
    (hresidualCap : 0 ≤ residualCap) (houtputAmplitudeCap : 0 ≤ outputAmplitudeCap)
    (hrowEnergy : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy) :
    populationLossLineUniformCurvatureEnvelope fixed direction residualCap
        (fun _ ↦ outputAmplitudeCap) ≤
      populationLossLineUniformCurvatureQuadraticConstant
          n residualCap outputAmplitudeCap rowEnergy *
        trainableNormSq direction := by
  let phaseCap : ℝ := Real.sqrt (((n : ℝ) + 1) * rowEnergy)
  have hphaseCap : 0 ≤ phaseCap := Real.sqrt_nonneg _
  have hphase : ∀ k, outerPhaseDirectionalEnvelope fixed direction k ≤
      phaseCap * Real.sqrt (trainableNormSq direction) := by
    intro k
    simpa only [phaseCap] using
      outerPhaseDirectionalEnvelope_le_sqrt_outerWeightRowEnergy_mul_sqrt_trainableNormSq
        fixed direction k rowEnergy (hrowEnergy k)
  have hfirst := networkFirstVariationUniformEnvelope_sq_le_of_outerPhaseDirectionalEnvelope_le
    fixed direction outputAmplitudeCap phaseCap houtputAmplitudeCap hphaseCap hphase
  have hsecond := networkSecondVariationUniformEnvelope_le_quadratic_trainableNormSq
    fixed direction (fun _ ↦ outputAmplitudeCap) outputAmplitudeCap phaseCap
    houtputAmplitudeCap hphaseCap (fun _ ↦ le_rfl) hphase
  unfold populationLossLineUniformCurvatureEnvelope
  calc
    networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ outputAmplitudeCap) ^ 2 +
        residualCap * networkSecondVariationUniformEnvelope fixed direction
          (fun _ ↦ outputAmplitudeCap) ≤
        (4 * ((n : ℝ) + 1) +
          2 * ((n : ℝ) * outputAmplitudeCap * phaseCap) ^ 2) *
            trainableNormSq direction +
          residualCap * ((n : ℝ) * (2 * phaseCap + outputAmplitudeCap * phaseCap ^ 2) *
            trainableNormSq direction) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hresidualCap)
    _ = populationLossLineUniformCurvatureQuadraticConstant
          n residualCap outputAmplitudeCap rowEnergy * trainableNormSq direction := by
      dsimp only [populationLossLineUniformCurvatureQuadraticConstant, phaseCap]
      ring

end

end MMNNTrain
