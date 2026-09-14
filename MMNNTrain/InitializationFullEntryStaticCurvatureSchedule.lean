import MMNNTrain.InitializationFullEntryGradientNormBound
import MMNNTrain.InitializationFullEntryQuadraticCurvature

/-!
An entirely scalar first-step curvature schedule on the full entry event.
The schedule is deliberately explicit, so its later rate calibration cannot
be confused with the finite-dimensional curvature algebra proved here.
-/

namespace MMNNTrain

noncomputable section

/-- The full-entry residual envelope used by the gradient and curvature bounds. -/
def fullEntryBaseResidualCap (target : RealTrigPolynomial) (n : ℕ) (B A : ℝ) : ℝ :=
  B + (n : ℝ) * A + target.coefficientSum

/-- The four-block squared population-gradient envelope on the full entry event. -/
def fullEntryGradientNormSqCap (target : RealTrigPolynomial) (n r : ℕ) (B A W : ℝ) : ℝ :=
  let R := fullEntryBaseResidualCap target n B A
  R ^ 2 + (n : ℝ) * R ^ 2 + (r : ℝ) * (((n : ℝ) * A * W) * R) ^ 2 +
    (r : ℝ) * (n : ℝ) * (((n : ℝ) * A * W) * R) ^ 2

/-- The output-amplitude cap on the negative candidate segment from full entry. -/
def fullEntryCandidateOutputAmplitudeCap
    (target : RealTrigPolynomial) (n : ℕ) (B A eta : ℝ) : ℝ :=
  A + eta * fullEntryBaseResidualCap target n B A

/-- A scalar cap for the uniform first variation of the full-entry gradient. -/
def fullEntryFirstVariationEnvelopeCap
    (target : RealTrigPolynomial) (n r : ℕ) (B A W eta : ℝ) : ℝ :=
  let U := fullEntryCandidateOutputAmplitudeCap target n B A eta
  let E : ℝ := (r : ℝ) * W ^ 2
  Real.sqrt
    ((4 * ((n : ℝ) + 1) +
      2 * ((n : ℝ) * U * Real.sqrt (((n : ℝ) + 1) * E)) ^ 2) *
      fullEntryGradientNormSqCap target n r B A W)

/-- A scalar residual cap on the full-entry negative candidate segment. -/
def fullEntryCandidateResidualCap
    (target : RealTrigPolynomial) (n r : ℕ) (B A W eta : ℝ) : ℝ :=
  fullEntryBaseResidualCap target n B A + eta *
    fullEntryFirstVariationEnvelopeCap target n r B A W eta

/-- The explicit curvature coefficient whose scalar stability gives first-step half descent. -/
def fullEntryCandidateCurvatureCap
    (target : RealTrigPolynomial) (n r : ℕ) (B A W eta : ℝ) : ℝ :=
  populationLossLineUniformCurvatureQuadraticConstant n
    (fullEntryCandidateResidualCap target n r B A W eta)
    (fullEntryCandidateOutputAmplitudeCap target n B A eta) ((r : ℝ) * W ^ 2)

/-- The full-entry gradient has the stated scalar uniform first-variation cap. -/
theorem fullEntryEvent_networkFirstVariationUniformEnvelope_le_staticCap
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (heta : 0 ≤ eta) :
    networkFirstVariationUniformEnvelope (decodeInitialization z).1
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        (fun _ ↦ fullEntryCandidateOutputAmplitudeCap target n B A eta) ≤
      fullEntryFirstVariationEnvelopeCap target n r B A W eta := by
  let fixed := (decodeInitialization z).1
  let parameters := (decodeInitialization z).2
  let direction := populationGradient fixed parameters target.eval
  let R := fullEntryBaseResidualCap target n B A
  let U := fullEntryCandidateOutputAmplitudeCap target n B A eta
  let E : ℝ := (r : ℝ) * W ^ 2
  let G := fullEntryGradientNormSqCap target n r B A W
  let P := Real.sqrt (((n : ℝ) + 1) * E)
  let C := 4 * ((n : ℝ) + 1) + 2 * ((n : ℝ) * U * P) ^ 2
  have hR : 0 ≤ R := by
    dsimp only [R, fullEntryBaseResidualCap]
    exact add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have hU : 0 ≤ U := by
    dsimp only [U, fullEntryCandidateOutputAmplitudeCap]
    exact add_nonneg hA (mul_nonneg heta hR)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hG : 0 ≤ G := by
    dsimp only [G, fullEntryGradientNormSqCap]
    positivity
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hphase (k : Fin n) : outerPhaseDirectionalEnvelope fixed direction k ≤
      P * Real.sqrt (trainableNormSq direction) := by
    dsimp only [P, E]
    exact outerPhaseDirectionalEnvelope_le_sqrt_outerWeightRowEnergy_mul_sqrt_trainableNormSq
      fixed direction k ((r : ℝ) * W ^ 2)
      (fullEntryEvent_decoded_outerWeight_rowEnergy_le B A W H hW z hz k)
  have hfirstSq : networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ^ 2 ≤
      C * trainableNormSq direction := by
    simpa only [C] using
      (networkFirstVariationUniformEnvelope_sq_le_of_outerPhaseDirectionalEnvelope_le
        fixed direction U P hU hP hphase)
  have hgradient : trainableNormSq direction ≤ G := by
    dsimp only [fixed, parameters, direction, G, fullEntryGradientNormSqCap,
      fullEntryBaseResidualCap]
    exact fullEntryEvent_trainableNormSq_decodedPopulationGradient_le
      B A W H hB hA hW z hz target
  have hfirstSqCap : networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ^ 2 ≤
      C * G := hfirstSq.trans (mul_le_mul_of_nonneg_left hgradient hC)
  have hCG : 0 ≤ C * G := mul_nonneg hC hG
  have hfirst : 0 ≤ networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) :=
    networkFirstVariationUniformEnvelope_nonneg fixed direction (fun _ ↦ U) (fun _ ↦ hU)
  change networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ≤ Real.sqrt (C * G)
  apply (sq_le_sq₀ hfirst (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hCG]
  exact hfirstSqCap

/-- A scalar full-entry schedule now suffices for exact first-step half descent. -/
theorem fullEntryEvent_populationGradientStep_le_half_of_staticQuadraticSchedule
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (heta : 0 ≤ eta)
    (hstable : eta * fullEntryCandidateCurvatureCap target n r B A W eta ≤ 1) :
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
  let R := fullEntryBaseResidualCap target n B A
  let U := fullEntryCandidateOutputAmplitudeCap target n B A eta
  let F := fullEntryFirstVariationEnvelopeCap target n r B A W eta
  let staticResidualCap := fullEntryCandidateResidualCap target n r B A W eta
  let E : ℝ := (r : ℝ) * W ^ 2
  have hR : 0 ≤ R := by
    dsimp only [R, fullEntryBaseResidualCap]
    exact add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have hU : 0 ≤ U := by
    dsimp only [U, fullEntryCandidateOutputAmplitudeCap]
    exact add_nonneg hA (mul_nonneg heta hR)
  have hfirst : networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ≤ F := by
    dsimp only [fixed, parameters, direction, U, F]
    exact fullEntryEvent_networkFirstVariationUniformEnvelope_le_staticCap
      target B A W H eta hB hA hW z hz heta
  have hresidualCap : R + eta * networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ≤
      staticResidualCap := by
    change R + eta * networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ≤
      R + eta * F
    exact add_le_add_right (mul_le_mul_of_nonneg_left hfirst heta) R
  have hconstant : populationLossLineUniformCurvatureQuadraticConstant n
      (R + eta * networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U)) U E ≤
      populationLossLineUniformCurvatureQuadraticConstant n staticResidualCap U E :=
    populationLossLineUniformCurvatureQuadraticConstant_mono_residualCap n
      (R + eta * networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U))
      staticResidualCap U E hU hresidualCap
  have hstable' : eta * populationLossLineUniformCurvatureQuadraticConstant n
      (R + eta * networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U)) U E ≤ 1 := by
    calc
      eta * populationLossLineUniformCurvatureQuadraticConstant n
          (R + eta * networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U)) U E ≤
          eta * populationLossLineUniformCurvatureQuadraticConstant n staticResidualCap U E :=
        mul_le_mul_of_nonneg_left hconstant heta
      _ ≤ 1 := by
        simpa only [staticResidualCap, E, fullEntryCandidateCurvatureCap] using hstable
  simpa only [fixed, parameters, direction, R, U, E] using
    fullEntryEvent_populationGradientStep_le_half_of_quadratic_candidateCurvature
      target B A W H eta hB hA hW z hz heta hstable'

end

end MMNNTrain
