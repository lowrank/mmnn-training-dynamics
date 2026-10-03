import MMNNTrain.Model.Calculus.PopulationLossCandidateSegmentCurvature

/-!
The scalar bridge from a quadratic population-loss curvature envelope to the
candidate-step margin needed by the concrete Taylor descent theorem.
-/

namespace MMNNTrain

noncomputable section

/-- A uniform quadratic bound for the literal candidate curvature envelope,
together with the corresponding step-size stability, gives the exact scalar
margin required for one-half descent. -/
theorem eta_mul_uniformCurvatureEnvelope_le_trainableNormSq_of_quadratic_bound
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (eta residualCap H : ℝ) (outputAmplitudeCap : Fin n → ℝ)
    (heta : 0 ≤ eta)
    (hquadratic : populationLossLineUniformCurvatureEnvelope fixed
      (populationGradient fixed parameters target) residualCap outputAmplitudeCap ≤
        H * trainableNormSq (populationGradient fixed parameters target))
    (hstable : eta * H ≤ 1) :
    eta * populationLossLineUniformCurvatureEnvelope fixed
        (populationGradient fixed parameters target) residualCap outputAmplitudeCap ≤
      trainableNormSq (populationGradient fixed parameters target) := by
  have hnorm : 0 ≤ trainableNormSq (populationGradient fixed parameters target) :=
    trainableNormSq_nonneg _
  calc
    eta * populationLossLineUniformCurvatureEnvelope fixed
        (populationGradient fixed parameters target) residualCap outputAmplitudeCap ≤
        eta * (H * trainableNormSq (populationGradient fixed parameters target)) :=
      mul_le_mul_of_nonneg_left hquadratic heta
    _ = (eta * H) * trainableNormSq (populationGradient fixed parameters target) := by
      ring
    _ ≤ 1 * trainableNormSq (populationGradient fixed parameters target) :=
      mul_le_mul_of_nonneg_right hstable hnorm
    _ = trainableNormSq (populationGradient fixed parameters target) := by ring

end

end MMNNTrain
