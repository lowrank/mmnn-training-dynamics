import MMNNTrain.Model.Calculus.SecondVariationEnvelope

/-!
Time-uniform curvature envelopes for an MMNN affine parameter line.

The hypotheses explicitly provide the residual and moving-output-amplitude
caps.  No estimate relating those caps to a gradient-descent update norm is
asserted here.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The first-variation envelope obtained by replacing each moving output
amplitude by a supplied coordinatewise cap. -/
def networkFirstVariationUniformEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (outputAmplitudeCap : Fin n → ℝ) : ℝ :=
  |direction.outputBias| + ∑ k, (|direction.outputAmplitude k| +
    outputAmplitudeCap k * outerPhaseDirectionalEnvelope fixed direction k)

/-- The second-variation envelope obtained by replacing each moving output
amplitude by a supplied coordinatewise cap. -/
def networkSecondVariationUniformEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (outputAmplitudeCap : Fin n → ℝ) : ℝ :=
  ∑ k, (2 * |direction.outputAmplitude k| * outerPhaseDirectionalEnvelope fixed direction k +
    outputAmplitudeCap k * outerPhaseDirectionalEnvelope fixed direction k ^ 2)

/-- The scalar curvature constant formed from the uniform first- and
second-variation envelopes and a residual cap. -/
def populationLossLineUniformCurvatureEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (residualCap : ℝ)
    (outputAmplitudeCap : Fin n → ℝ) : ℝ :=
  networkFirstVariationUniformEnvelope fixed direction outputAmplitudeCap ^ 2 +
    residualCap * networkSecondVariationUniformEnvelope fixed direction outputAmplitudeCap

/-- Nonnegative output-amplitude caps make the uniform first-variation envelope nonnegative. -/
theorem networkFirstVariationUniformEnvelope_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (outputAmplitudeCap : Fin n → ℝ)
    (hcap : ∀ k, 0 ≤ outputAmplitudeCap k) :
    0 ≤ networkFirstVariationUniformEnvelope fixed direction outputAmplitudeCap := by
  unfold networkFirstVariationUniformEnvelope
  exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg (hcap k)
      (outerPhaseDirectionalEnvelope_nonneg fixed direction k)))

/-- A coordinatewise moving-output-amplitude cap controls the time-dependent
first-variation envelope. -/
theorem networkFirstVariationAlongEnvelope_le_uniformEnvelope {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t : ℝ) (outputAmplitudeCap : Fin n → ℝ)
    (hcap : ∀ k, |(parameterPerturb parameters direction t).outputAmplitude k| ≤
      outputAmplitudeCap k) :
    networkFirstVariationAlongEnvelope fixed parameters direction t ≤
      networkFirstVariationUniformEnvelope fixed direction outputAmplitudeCap := by
  unfold networkFirstVariationAlongEnvelope networkFirstVariationUniformEnvelope
  apply add_le_add (le_refl _)
  apply Finset.sum_le_sum
  intro k _
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonneg_right (hcap k)
    (outerPhaseDirectionalEnvelope_nonneg fixed direction k)

/-- A coordinatewise moving-output-amplitude cap controls the time-dependent
second-variation envelope. -/
theorem networkSecondVariationAlongEnvelope_le_uniformEnvelope {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t : ℝ) (outputAmplitudeCap : Fin n → ℝ)
    (hcap : ∀ k, |(parameterPerturb parameters direction t).outputAmplitude k| ≤
      outputAmplitudeCap k) :
    networkSecondVariationAlongEnvelope fixed parameters direction t ≤
      networkSecondVariationUniformEnvelope fixed direction outputAmplitudeCap := by
  unfold networkSecondVariationAlongEnvelope networkSecondVariationUniformEnvelope
  apply Finset.sum_le_sum
  intro k _
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonneg_right (hcap k) (sq_nonneg _)

/-- Explicit residual and coordinatewise moving-output-amplitude caps on a
time set bound the literal population-loss line curvature by one scalar. -/
theorem populationLossLineSecondVariationAlong_le_uniformCurvatureEnvelope_on
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (timeSet : Set ℝ)
    (residualCap : ℝ) (outputAmplitudeCap : Fin n → ℝ) (hresidualCap : 0 ≤ residualCap)
    (hresidual : ∀ t ∈ timeSet, ∀ x,
      |residual fixed (parameterPerturb parameters direction t) target x| ≤ residualCap)
    (houtputAmplitude : ∀ t ∈ timeSet, ∀ k,
      |(parameterPerturb parameters direction t).outputAmplitude k| ≤ outputAmplitudeCap k) :
    ∀ t ∈ timeSet, populationLossLineSecondVariationAlong fixed parameters direction target t ≤
      populationLossLineUniformCurvatureEnvelope fixed direction residualCap
        outputAmplitudeCap := by
  intro t ht
  have hcap : ∀ k, |(parameterPerturb parameters direction t).outputAmplitude k| ≤
      outputAmplitudeCap k := houtputAmplitude t ht
  have hcapNonneg (k : Fin n) : 0 ≤ outputAmplitudeCap k :=
    (abs_nonneg _).trans (hcap k)
  have hfirstTime : networkFirstVariationAlongEnvelope fixed parameters direction t ≤
      networkFirstVariationUniformEnvelope fixed direction outputAmplitudeCap :=
    networkFirstVariationAlongEnvelope_le_uniformEnvelope fixed parameters direction t
      outputAmplitudeCap hcap
  have hsecondTime : networkSecondVariationAlongEnvelope fixed parameters direction t ≤
      networkSecondVariationUniformEnvelope fixed direction outputAmplitudeCap :=
    networkSecondVariationAlongEnvelope_le_uniformEnvelope fixed parameters direction t
      outputAmplitudeCap hcap
  have hfirstUniformNonneg : 0 ≤
      networkFirstVariationUniformEnvelope fixed direction outputAmplitudeCap :=
    networkFirstVariationUniformEnvelope_nonneg fixed direction outputAmplitudeCap hcapNonneg
  have hfirstSq : networkFirstVariationAlongEnvelope fixed parameters direction t ^ 2 ≤
      networkFirstVariationUniformEnvelope fixed direction outputAmplitudeCap ^ 2 := by
    apply (sq_le_sq (a := networkFirstVariationAlongEnvelope fixed parameters direction t)
      (b := networkFirstVariationUniformEnvelope fixed direction outputAmplitudeCap)).mpr
    rw [abs_of_nonneg (networkFirstVariationAlongEnvelope_nonneg fixed parameters direction t),
      abs_of_nonneg hfirstUniformNonneg]
    exact hfirstTime
  have hbase := populationLossLineSecondVariationAlong_le_firstSq_add_residual_mul_secondEnvelope
    fixed parameters direction htarget t residualCap hresidualCap (hresidual t ht)
  unfold populationLossLineUniformCurvatureEnvelope
  exact hbase.trans (add_le_add hfirstSq
    (mul_le_mul_of_nonneg_left hsecondTime hresidualCap))

/-- A scalar moving-output-amplitude cap is the constant-vector specialization of the uniform
curvature envelope. -/
theorem populationLossLineSecondVariationAlong_le_uniformCurvatureEnvelope_on_of_scalar_cap
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (timeSet : Set ℝ)
    (residualCap outputAmplitudeCap : ℝ) (hresidualCap : 0 ≤ residualCap)
    (hresidual : ∀ t ∈ timeSet, ∀ x,
      |residual fixed (parameterPerturb parameters direction t) target x| ≤ residualCap)
    (houtputAmplitude : ∀ t ∈ timeSet, ∀ k,
      |(parameterPerturb parameters direction t).outputAmplitude k| ≤ outputAmplitudeCap) :
    ∀ t ∈ timeSet, populationLossLineSecondVariationAlong fixed parameters direction target t ≤
      populationLossLineUniformCurvatureEnvelope fixed direction residualCap
        (fun _ ↦ outputAmplitudeCap) := by
  exact populationLossLineSecondVariationAlong_le_uniformCurvatureEnvelope_on
    fixed parameters direction htarget timeSet residualCap (fun _ ↦ outputAmplitudeCap)
    hresidualCap hresidual houtputAmplitude

end

end MMNNTrain
