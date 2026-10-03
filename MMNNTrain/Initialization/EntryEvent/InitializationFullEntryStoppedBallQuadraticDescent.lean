import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryQuadraticCurvature
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryStoppedBallCaps
import MMNNTrain.Model.Calculus.PopulationLossQuadraticCurvatureDescent

/-!
Exact one-step descent from a full-entry stopped-ball candidate certificate.
The certificate retains the complete negative-time segment explicitly.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- If the full negative candidate segment stays in a ball about full entry,
the quadratic curvature envelope gives its exact Taylor-descent coefficient. -/
theorem fullEntryEvent_populationGradientStep_le_of_stoppedBallQuadraticEnvelope
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta radius : ℝ) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hradius : 0 ≤ radius)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r) (heta : 0 ≤ eta)
    (hsegment : ∀ t ∈ Icc (-eta) 0,
      trainableEuclideanDistance (decodeInitialization z).2
        (parameterPerturb parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) t) ≤ radius) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta)
        target.eval ≤
      populationLoss (decodeInitialization z).1 parameters target.eval -
        eta *
          (1 - populationLossLineUniformCurvatureQuadraticConstant n
            (B + radius + (n : ℝ) * (A + radius) + target.coefficientSum)
            (A + radius) ((r : ℝ) * W ^ 2) * eta / 2) *
          trainableNormSq
            (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  let fixed := (decodeInitialization z).1
  let direction := populationGradient fixed parameters target.eval
  let residualCap : ℝ := B + radius + (n : ℝ) * (A + radius) + target.coefficientSum
  let outputAmplitudeCap : ℝ := A + radius
  let rowEnergy : ℝ := (r : ℝ) * W ^ 2
  let curvature : ℝ := populationLossLineUniformCurvatureQuadraticConstant n residualCap
    outputAmplitudeCap rowEnergy
  have hresidualCap : 0 ≤ residualCap := by
    dsimp only [residualCap]
    exact add_nonneg
      (add_nonneg (add_nonneg hB hradius)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hA hradius)))
      target.coefficientSum_nonneg
  have houtputAmplitudeCap : 0 ≤ outputAmplitudeCap := by
    dsimp only [outputAmplitudeCap]
    exact add_nonneg hA hradius
  have hquadratic : populationLossLineUniformCurvatureEnvelope fixed direction residualCap
      (fun _ ↦ outputAmplitudeCap) ≤ curvature * trainableNormSq direction := by
    apply populationLossLineUniformCurvatureEnvelope_le_quadratic_trainableNormSq
    · exact hresidualCap
    · exact houtputAmplitudeCap
    · intro k
      exact fullEntryEvent_decoded_outerWeight_rowEnergy_le B A W H hW z hz k
  have hstep := populationLoss_populationGradientStep_le_of_uniformCurvatureEnvelope_on
    fixed parameters target.continuous_eval eta residualCap (fun _ ↦ outputAmplitudeCap) heta
    hresidualCap
    (by
      intro t ht x
      exact fullEntryEvent_abs_residual_le_of_trainableEuclideanDistance_le
        B A W H radius z hz
        (parameterPerturb parameters direction t) (hsegment t ht) target x)
    (by
      intro t ht k
      exact fullEntryEvent_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
        B A W H radius z hz
        (parameterPerturb parameters direction t) (hsegment t ht) k)
  have hcurvature_term : eta ^ 2 *
      populationLossLineUniformCurvatureEnvelope fixed direction residualCap
        (fun _ ↦ outputAmplitudeCap) / 2 ≤
      eta ^ 2 * (curvature * trainableNormSq direction) / 2 := by
    calc
      eta ^ 2 * populationLossLineUniformCurvatureEnvelope fixed direction residualCap
          (fun _ ↦ outputAmplitudeCap) / 2 =
          (eta ^ 2 / 2) * populationLossLineUniformCurvatureEnvelope fixed direction residualCap
            (fun _ ↦ outputAmplitudeCap) := by ring
      _ ≤ (eta ^ 2 / 2) * (curvature * trainableNormSq direction) :=
        mul_le_mul_of_nonneg_left hquadratic (by positivity)
      _ = eta ^ 2 * (curvature * trainableNormSq direction) / 2 := by ring
  calc
    populationLoss fixed (simultaneousStep parameters direction eta) target.eval ≤
        populationLoss fixed parameters target.eval - eta * trainableNormSq direction +
          eta ^ 2 * populationLossLineUniformCurvatureEnvelope fixed direction residualCap
            (fun _ ↦ outputAmplitudeCap) / 2 := hstep
    _ ≤ populationLoss fixed parameters target.eval - eta * trainableNormSq direction +
          eta ^ 2 * (curvature * trainableNormSq direction) / 2 :=
      add_le_add_right hcurvature_term _
    _ = populationLoss fixed parameters target.eval - eta *
          (1 - curvature * eta / 2) * trainableNormSq direction := by ring
    _ = populationLoss (decodeInitialization z).1 parameters target.eval - eta *
          (1 - populationLossLineUniformCurvatureQuadraticConstant n
            (B + radius + (n : ℝ) * (A + radius) + target.coefficientSum)
            (A + radius) ((r : ℝ) * W ^ 2) * eta / 2) *
          trainableNormSq
            (populationGradient (decodeInitialization z).1 parameters target.eval) := by
      rfl

/-- If the full negative candidate segment stays in a ball about full entry,
the literal stopped-ball scalar schedule gives one-half population descent. -/
theorem fullEntryEvent_populationGradientStep_le_half_of_stoppedBallQuadraticSchedule
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta radius : ℝ) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hradius : 0 ≤ radius)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r) (heta : 0 ≤ eta)
    (hsegment : ∀ t ∈ Icc (-eta) 0,
      trainableEuclideanDistance (decodeInitialization z).2
        (parameterPerturb parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) t) ≤ radius)
    (hstable : eta * populationLossLineUniformCurvatureQuadraticConstant n
      (B + radius + (n : ℝ) * (A + radius) + target.coefficientSum) (A + radius)
      ((r : ℝ) * W ^ 2) ≤ 1) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta)
        target.eval ≤
      populationLoss (decodeInitialization z).1 parameters target.eval - eta / 2 *
        trainableNormSq (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  let fixed := (decodeInitialization z).1
  let direction := populationGradient fixed parameters target.eval
  let residualCap : ℝ := B + radius + (n : ℝ) * (A + radius) + target.coefficientSum
  let outputAmplitudeCap : ℝ := A + radius
  let rowEnergy : ℝ := (r : ℝ) * W ^ 2
  have hresidualCap : 0 ≤ residualCap := by
    dsimp only [residualCap]
    exact add_nonneg
      (add_nonneg (add_nonneg hB hradius)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hA hradius)))
      target.coefficientSum_nonneg
  have houtputAmplitudeCap : 0 ≤ outputAmplitudeCap := by
    dsimp only [outputAmplitudeCap]
    exact add_nonneg hA hradius
  apply populationLoss_populationGradientStep_le_half_of_uniformQuadraticCurvatureEnvelope_on
    fixed parameters target.continuous_eval eta residualCap outputAmplitudeCap rowEnergy heta
    hresidualCap houtputAmplitudeCap
  · intro k
    exact fullEntryEvent_decoded_outerWeight_rowEnergy_le B A W H hW z hz k
  · intro t ht x
    exact fullEntryEvent_abs_residual_le_of_trainableEuclideanDistance_le
      B A W H radius z hz
      (parameterPerturb parameters direction t) (hsegment t ht) target x
  · intro t ht k
    exact fullEntryEvent_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
      B A W H radius z hz
      (parameterPerturb parameters direction t) (hsegment t ht) k
  · simpa only [fixed, direction, residualCap, outputAmplitudeCap, rowEnergy] using hstable

end

end MMNNTrain
