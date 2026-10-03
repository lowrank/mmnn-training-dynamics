import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCandidateCurvature
import MMNNTrain.Model.Calculus.PopulationLossCurvatureMargin
import MMNNTrain.Model.Calculus.PopulationLossUniformCurvatureQuadratic

/-!
The full entry event supplies the finite outer-row energy needed by the
quadratic curvature envelope.  This makes the remaining first-step condition
an explicit scalar schedule inequality rather than a curvature hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- A coordinatewise full-entry outer-weight cap gives an exact squared row-energy cap. -/
theorem fullEntryEvent_decoded_outerWeight_rowEnergy_le
    {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n) :
    ∑ i, (decodeInitialization z).1.outerWeight k i ^ 2 ≤ (r : ℝ) * W ^ 2 := by
  calc
    ∑ i, (decodeInitialization z).1.outerWeight k i ^ 2 =
        ∑ i, |(decodeInitialization z).1.outerWeight k i| ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [sq_abs]
    _ ≤ ∑ _i : Fin r, W ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (abs_nonneg _) hW).mpr
        (fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i)
    _ = (r : ℝ) * W ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Full entry specializes the quadratic curvature envelope using its literal row-energy cap. -/
theorem fullEntryEvent_populationLossLineUniformCurvatureEnvelope_le_quadratic_trainableNormSq
    {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (direction : TrainableParameters n r)
    (residualCap outputAmplitudeCap : ℝ) (hresidualCap : 0 ≤ residualCap)
    (houtputAmplitudeCap : 0 ≤ outputAmplitudeCap) :
    populationLossLineUniformCurvatureEnvelope (decodeInitialization z).1 direction residualCap
        (fun _ ↦ outputAmplitudeCap) ≤
      populationLossLineUniformCurvatureQuadraticConstant n residualCap outputAmplitudeCap
          ((r : ℝ) * W ^ 2) * trainableNormSq direction := by
  apply populationLossLineUniformCurvatureEnvelope_le_quadratic_trainableNormSq
    (decodeInitialization z).1 direction residualCap outputAmplitudeCap ((r : ℝ) * W ^ 2)
    hresidualCap houtputAmplitudeCap
  intro k
  exact fullEntryEvent_decoded_outerWeight_rowEnergy_le B A W H hW z hz k

/-- On full entry, the row-energy calculation turns the candidate-step curvature premise into
the displayed scalar schedule condition. -/
theorem fullEntryEvent_populationGradientStep_le_half_of_quadratic_candidateCurvature
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (heta : 0 ≤ eta)
    (hstable : eta * populationLossLineUniformCurvatureQuadraticConstant n
      (B + (n : ℝ) * A + target.coefficientSum + eta *
        networkFirstVariationUniformEnvelope (decodeInitialization z).1
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (fun _ ↦ A + eta * (B + (n : ℝ) * A + target.coefficientSum)))
      (A + eta * (B + (n : ℝ) * A + target.coefficientSum)) ((r : ℝ) * W ^ 2) ≤ 1) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.eval ≤
      populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval - eta / 2 *
        trainableNormSq
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
            target.eval) := by
  let fixed := (decodeInitialization z).1
  let parameters := (decodeInitialization z).2
  let direction := populationGradient fixed parameters target.eval
  let R : ℝ := B + (n : ℝ) * A + target.coefficientSum
  let U : ℝ := A + eta * R
  let residualCap : ℝ := R + eta * networkFirstVariationUniformEnvelope fixed direction
    (fun _ ↦ U)
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have hU : 0 ≤ U := by
    dsimp only [U]
    exact add_nonneg hA (mul_nonneg heta hR)
  have hfirst : 0 ≤ networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) :=
    networkFirstVariationUniformEnvelope_nonneg fixed direction (fun _ ↦ U) (fun _ ↦ hU)
  have hresidualCap : 0 ≤ residualCap := by
    dsimp only [residualCap]
    exact add_nonneg hR (mul_nonneg heta hfirst)
  have hquadratic : populationLossLineUniformCurvatureEnvelope fixed direction residualCap
      (fun _ ↦ U) ≤ populationLossLineUniformCurvatureQuadraticConstant n residualCap U
        ((r : ℝ) * W ^ 2) * trainableNormSq direction :=
    fullEntryEvent_populationLossLineUniformCurvatureEnvelope_le_quadratic_trainableNormSq
      B A W H hW z hz direction residualCap U hresidualCap hU
  have hmargin : eta * populationLossLineUniformCurvatureEnvelope fixed direction residualCap
      (fun _ ↦ U) ≤ trainableNormSq direction := by
    apply eta_mul_uniformCurvatureEnvelope_le_trainableNormSq_of_quadratic_bound
      fixed parameters eta residualCap
      (populationLossLineUniformCurvatureQuadraticConstant n residualCap U ((r : ℝ) * W ^ 2))
      (fun _ ↦ U) heta hquadratic
    simpa only [fixed, parameters, direction, R, U, residualCap] using hstable
  simpa only [fixed, parameters, direction, R, U, residualCap] using
    fullEntryEvent_populationGradientStep_le_half_of_candidateSegment_caps
      target B A W H eta hB hA z hz heta hmargin

end

end MMNNTrain
