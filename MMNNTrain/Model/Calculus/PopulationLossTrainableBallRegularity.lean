import MMNNTrain.Model.Calculus.PopulationLossDirectionalRegularity
import MMNNTrain.Model.Calculus.NetworkFirstVariationUniformEnvelopeQuadratic
import MMNNTrain.Model.Calculus.NetworkSecondVariationUniformEnvelopeQuadratic
import MMNNTrain.Model.Calculus.OuterPhaseDirectionalEnvelopeQuadratic
import MMNNTrain.Dynamics.StoppedPath.StoppedBallTangentCertificate

/-!
# Explicit trainable-ball regularity for the population loss

A fixed outer-row energy bound and a center output-amplitude bound imply the
Jacobian and network-Hessian estimates throughout a trainable ball.  The
population-loss second variation then uses the loss bound at the candidate
point, rather than a pointwise residual envelope.
-/

namespace MMNNTrain

open MeasureTheory Filter Topology

noncomputable section

/-- The row-energy phase coefficient used in the manuscript's directional estimates. -/
def trainableBallPhaseCap (n : ℕ) (rowEnergy : ℝ) : ℝ :=
  Real.sqrt (((n : ℝ) + 1) * rowEnergy)

/-- The Jacobian-energy coefficient supplied by an output-amplitude cap. -/
def trainableBallJacobianCap (n : ℕ) (outputCap rowEnergy : ℝ) : ℝ :=
  Real.sqrt (4 * ((n : ℝ) + 1) +
    2 * ((n : ℝ) * outputCap * trainableBallPhaseCap n rowEnergy) ^ 2)

/-- The pointwise network-Hessian coefficient supplied by the same caps. -/
def trainableBallHessianCap (n : ℕ) (outputCap rowEnergy : ℝ) : ℝ :=
  (n : ℝ) * (2 * trainableBallPhaseCap n rowEnergy +
    outputCap * trainableBallPhaseCap n rowEnergy ^ 2)

/-- Explicit center-amplitude and fixed-row-energy bounds establish network
regularity on the entire trainable ball. -/
theorem networkRegularityOnTrainableBall_of_outputCap_rowEnergy
    {n r : ℕ} (fixed : FixedParameters n r) (center : TrainableParameters n r)
    (radius centerOutputCap rowEnergy : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy) :
    NetworkRegularityOnTrainableBall fixed center radius
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) := by
  intro parameters hball
  let U := centerOutputCap + radius
  let P := trainableBallPhaseCap n rowEnergy
  let J := trainableBallJacobianCap n U rowEnergy
  let Hf := trainableBallHessianCap n U rowEnergy
  have hU : 0 ≤ U := add_nonneg hcenterCap hradius
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hcap (k : Fin n) : |parameters.outputAmplitude k| ≤ U := by
    calc
      |parameters.outputAmplitude k| ≤ |center.outputAmplitude k| + radius :=
        abs_outputAmplitude_le_of_trainableEuclideanDistance_le
          center parameters radius hball k
      _ ≤ U := by dsimp only [U]; linarith [houtput k]
  have hphase (direction : TrainableParameters n r) (k : Fin n) :
      outerPhaseDirectionalEnvelope fixed direction k ≤
        P * Real.sqrt (trainableNormSq direction) := by
    simpa only [P, trainableBallPhaseCap] using
      outerPhaseDirectionalEnvelope_le_sqrt_outerWeightRowEnergy_mul_sqrt_trainableNormSq
        fixed direction k rowEnergy (hrow k)
  have hJsq : J ^ 2 = 4 * ((n : ℝ) + 1) + 2 * ((n : ℝ) * U * P) ^ 2 := by
    dsimp only [J, trainableBallJacobianCap, P, trainableBallPhaseCap]
    exact Real.sq_sqrt (by positivity)
  have hJ : NetworkJacobianEnergyBound fixed parameters J := by
    intro direction
    have hfirstEnvelope :=
      networkFirstVariationUniformEnvelope_sq_le_of_outerPhaseDirectionalEnvelope_le
        fixed direction U P hU hP (hphase direction)
    have hfirstNonneg :=
      networkFirstVariationUniformEnvelope_nonneg fixed direction (fun _ ↦ U)
        (fun _ ↦ hU)
    have hpoint (x : ℝ) :
        networkFirstVariation fixed parameters direction x ^ 2 ≤
          J ^ 2 * trainableNormSq direction := by
      have hbound : |networkFirstVariation fixed parameters direction x| ≤
          networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) := by
        calc
          |networkFirstVariation fixed parameters direction x| =
              |networkFirstVariationAlong fixed parameters direction 0 x| := by
                rw [networkFirstVariationAlong_zero]
          _ ≤ networkFirstVariationAlongEnvelope fixed parameters direction 0 :=
            abs_networkFirstVariationAlong_le_networkFirstVariationAlongEnvelope
              fixed parameters direction 0 x
          _ ≤ networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) :=
            networkFirstVariationAlongEnvelope_le_uniformEnvelope
              fixed parameters direction 0 (fun _ ↦ U) (by
                intro k
                simpa only [parameterPerturb_zero] using hcap k)
      have hsq : networkFirstVariation fixed parameters direction x ^ 2 ≤
          networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U) ^ 2 := by
        apply (sq_le_sq (a := networkFirstVariation fixed parameters direction x)
          (b := networkFirstVariationUniformEnvelope fixed direction (fun _ ↦ U))).mpr
        rw [abs_of_nonneg hfirstNonneg]
        exact hbound
      exact hsq.trans (by rw [hJsq]; exact hfirstEnvelope)
    have hintegrable : Integrable (fun x ↦
        networkFirstVariation fixed parameters direction x ^ 2)
        normalizedIntervalMeasure := by
      rw [normalizedIntervalMeasure]
      exact ((continuous_networkFirstVariation fixed parameters direction).pow 2)
        |>.integrableOn_Icc |>.smul_measure (by norm_num)
    unfold populationNormSq
    letI : IsFiniteMeasure normalizedIntervalMeasure :=
      ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
    have hconstant : Integrable (fun _ : ℝ ↦ J ^ 2 * trainableNormSq direction)
        normalizedIntervalMeasure := integrable_const _
    have hresult := integral_mono hintegrable hconstant hpoint
    simpa only [integral_const, normalizedIntervalMeasure_univ, Measure.real,
      ENNReal.toReal_one, one_smul] using hresult
  have hHf : PointwiseNetworkHessianBound fixed parameters Hf := by
    intro direction x
    have hpoint := abs_networkSecondVariationAlong_le_networkSecondVariationAlongEnvelope
      fixed parameters direction 0 x
    have huniform := networkSecondVariationAlongEnvelope_le_uniformEnvelope
      fixed parameters direction 0 (fun _ ↦ U) (by
        intro k
        simpa only [parameterPerturb_zero] using hcap k)
    have hquadratic := networkSecondVariationUniformEnvelope_le_quadratic_trainableNormSq
      fixed direction (fun _ ↦ U) U P hU hP (fun _ ↦ le_rfl) (hphase direction)
    simpa only [Hf, trainableBallHessianCap, P, trainableBallPhaseCap] using
      hpoint.trans (huniform.trans hquadratic)
  exact ⟨hJ, hHf⟩

/-- The candidate-line loss Hessian bound from explicit geometric regularity
data and the actual loss bound at that candidate point. -/
theorem populationLossLineSecondVariationAlong_le_of_trainableBallCaps
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (radius centerOutputCap rowEnergy E t : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hE : 0 ≤ E)
    (hball : trainableEuclideanDistance center
      (parameterPerturb parameters direction t) ≤ radius)
    (hloss : populationLoss fixed (parameterPerturb parameters direction t) target ≤ 2 * E) :
    populationLossLineSecondVariationAlong fixed parameters direction target t ≤
      populationLossDirectionalRegularityBound E
          (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
          (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) *
        trainableNormSq direction := by
  have hregularity := networkRegularityOnTrainableBall_of_outputCap_rowEnergy
    fixed center radius centerOutputCap rowEnergy hradius hcenterCap houtput hrow
  have hJ : 0 ≤ trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy :=
    Real.sqrt_nonneg _
  have hHf : 0 ≤ trainableBallHessianCap n (centerOutputCap + radius) rowEnergy := by
    dsimp only [trainableBallHessianCap, trainableBallPhaseCap]
    positivity
  simpa only [populationLossDirectionalRegularityBound] using
    populationLossLineSecondVariationAlong_le_of_mem_regularityBall
      fixed center parameters direction htarget radius E
        (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
        (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) t
        hE hJ hHf hregularity hball hloss

/-- Uniform candidate-line regularity once every point of the stated time set
has both ball membership and the stopped loss bound. -/
theorem populationLossLineSecondVariationAlong_le_on_trainableBallCaps
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (timeSet : Set ℝ)
    (radius centerOutputCap rowEnergy E : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hE : 0 ≤ E)
    (hball : ∀ t ∈ timeSet,
      trainableEuclideanDistance center (parameterPerturb parameters direction t) ≤ radius)
    (hloss : ∀ t ∈ timeSet,
      populationLoss fixed (parameterPerturb parameters direction t) target ≤ 2 * E) :
    ∀ t ∈ timeSet,
      populationLossLineSecondVariationAlong fixed parameters direction target t ≤
        populationLossDirectionalRegularityBound E
            (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
            (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) *
          trainableNormSq direction := by
  intro t ht
  exact populationLossLineSecondVariationAlong_le_of_trainableBallCaps
    fixed center parameters direction htarget radius centerOutputCap rowEnergy E t
      hradius hcenterCap houtput hrow hE (hball t ht) (hloss t ht)

end

end MMNNTrain
