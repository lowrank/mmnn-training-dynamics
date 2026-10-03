import MMNNTrain.Model.Operators.TangentAlgebra
import MMNNTrain.Model.Calculus.ResidualRegularity

/-!
Coordinatewise regularity of the MMNN tangent feature on the normalized
source interval.  These lemmas provide the integrability inputs for the
population-gradient formula without introducing any Bochner-valued tangent
space machinery.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The back-propagated coefficient of each hidden coordinate is continuous
in the source variable. -/
theorem continuous_hiddenTangentCoefficient {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (i : Fin r) :
    Continuous (hiddenTangentCoefficient fixed parameters i) := by
  unfold hiddenTangentCoefficient
  apply continuous_finsetSum Finset.univ
  intro k _
  exact (continuous_const.mul
    (Real.continuous_cos.comp (continuous_outerPhase fixed parameters k))).mul
      continuous_const

/-- The output-bias coordinate of the tangent feature is continuous. -/
theorem continuous_networkTangentFeature_outputBias {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    Continuous (fun x => (networkTangentFeature fixed parameters x).outputBias) := by
  simp only [networkTangentFeature]
  fun_prop

/-- Each output-amplitude coordinate of the tangent feature is continuous. -/
theorem continuous_networkTangentFeature_outputAmplitude {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (k : Fin n) :
    Continuous (fun x => (networkTangentFeature fixed parameters x).outputAmplitude k) := by
  simpa only [networkTangentFeature] using continuous_outerFeature fixed parameters k

/-- Each hidden-bias coordinate of the tangent feature is continuous. -/
theorem continuous_networkTangentFeature_hiddenBias {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (i : Fin r) :
    Continuous (fun x => (networkTangentFeature fixed parameters x).hiddenBias i) := by
  simpa only [networkTangentFeature] using
    continuous_hiddenTangentCoefficient fixed parameters i

/-- Each hidden-weight coordinate of the tangent feature is continuous. -/
theorem continuous_networkTangentFeature_hiddenWeight {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (i : Fin r) (j : Fin n) :
    Continuous (fun x => (networkTangentFeature fixed parameters x).hiddenWeight i j) := by
  change Continuous (hiddenTangentCoefficient fixed parameters i * innerFeature fixed j)
  exact (continuous_hiddenTangentCoefficient fixed parameters i).mul
    (continuous_innerFeature fixed j)

/-- A residual times any continuous scalar feature is integrable for the
normalized source measure. -/
theorem integrable_residual_mul_of_continuous {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target feature : ℝ → ℝ} (htarget : Continuous target)
    (hfeature : Continuous feature) :
    Integrable (fun x => residual fixed parameters target x * feature x)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact ((continuous_residual fixed parameters htarget).mul hfeature).integrableOn_Icc.smul_measure
    (by norm_num)

/-- The output-bias tangent coordinate has an integrable residual pairing. -/
theorem integrable_residual_mul_networkTangentFeature_outputBias {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Integrable (fun x => residual fixed parameters target x *
      (networkTangentFeature fixed parameters x).outputBias)
      normalizedIntervalMeasure :=
  integrable_residual_mul_of_continuous fixed parameters htarget
    (continuous_networkTangentFeature_outputBias fixed parameters)

/-- Every output-amplitude tangent coordinate has an integrable residual
pairing. -/
theorem integrable_residual_mul_networkTangentFeature_outputAmplitude
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (k : Fin n) :
    Integrable (fun x => residual fixed parameters target x *
      (networkTangentFeature fixed parameters x).outputAmplitude k)
      normalizedIntervalMeasure :=
  integrable_residual_mul_of_continuous fixed parameters htarget
    (continuous_networkTangentFeature_outputAmplitude fixed parameters k)

/-- Every hidden-bias tangent coordinate has an integrable residual pairing. -/
theorem integrable_residual_mul_networkTangentFeature_hiddenBias
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (i : Fin r) :
    Integrable (fun x => residual fixed parameters target x *
      (networkTangentFeature fixed parameters x).hiddenBias i)
      normalizedIntervalMeasure :=
  integrable_residual_mul_of_continuous fixed parameters htarget
    (continuous_networkTangentFeature_hiddenBias fixed parameters i)

/-- Every hidden-weight tangent coordinate has an integrable residual
pairing. -/
theorem integrable_residual_mul_networkTangentFeature_hiddenWeight
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (i : Fin r) (j : Fin n) :
    Integrable (fun x => residual fixed parameters target x *
      (networkTangentFeature fixed parameters x).hiddenWeight i j)
      normalizedIntervalMeasure :=
  integrable_residual_mul_of_continuous fixed parameters htarget
    (continuous_networkTangentFeature_hiddenWeight fixed parameters i j)

end

end MMNNTrain
