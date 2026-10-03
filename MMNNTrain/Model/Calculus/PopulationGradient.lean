import MMNNTrain.Model.Operators.TangentIntegrability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
The concrete coordinatewise population gradient associated with the MMNN
tangent feature.  The finite-dimensional pairing identity is separated from
the remaining dominated-differentiation step which identifies this object as
the derivative of `populationLoss`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Integrating the residual against every coordinate of the pointwise
tangent feature gives the concrete population-gradient candidate. -/
def populationGradient {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) :
    TrainableParameters n r where
  outputBias := ∫ x, residual fixed parameters target x *
    (networkTangentFeature fixed parameters x).outputBias ∂normalizedIntervalMeasure
  outputAmplitude := fun k => ∫ x, residual fixed parameters target x *
    (networkTangentFeature fixed parameters x).outputAmplitude k ∂normalizedIntervalMeasure
  hiddenBias := fun i => ∫ x, residual fixed parameters target x *
    (networkTangentFeature fixed parameters x).hiddenBias i ∂normalizedIntervalMeasure
  hiddenWeight := fun i j => ∫ x, residual fixed parameters target x *
    (networkTangentFeature fixed parameters x).hiddenWeight i j ∂normalizedIntervalMeasure

/-- Coordinate formula for the output-bias population gradient. -/
theorem populationGradient_outputBias {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) :
    (populationGradient fixed parameters target).outputBias =
      ∫ x, residual fixed parameters target x *
        (networkTangentFeature fixed parameters x).outputBias ∂normalizedIntervalMeasure := rfl

/-- Coordinate formula for an output-amplitude population gradient. -/
theorem populationGradient_outputAmplitude {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) (k : Fin n) :
    (populationGradient fixed parameters target).outputAmplitude k =
      ∫ x, residual fixed parameters target x *
        (networkTangentFeature fixed parameters x).outputAmplitude k
          ∂normalizedIntervalMeasure := rfl

/-- Coordinate formula for a hidden-bias population gradient. -/
theorem populationGradient_hiddenBias {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) (i : Fin r) :
    (populationGradient fixed parameters target).hiddenBias i =
      ∫ x, residual fixed parameters target x *
        (networkTangentFeature fixed parameters x).hiddenBias i
          ∂normalizedIntervalMeasure := rfl

/-- Coordinate formula for a hidden-weight population gradient. -/
theorem populationGradient_hiddenWeight {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ)
    (i : Fin r) (j : Fin n) :
    (populationGradient fixed parameters target).hiddenWeight i j =
      ∫ x, residual fixed parameters target x *
        (networkTangentFeature fixed parameters x).hiddenWeight i j
          ∂normalizedIntervalMeasure := rfl

/-- The coordinatewise population-gradient candidate pairs with a direction
as the integral of residual times the exact pointwise first variation. -/
theorem trainableInner_populationGradient
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    trainableInner (populationGradient fixed parameters target) direction =
      ∫ x, residual fixed parameters target x *
        networkFirstVariation fixed parameters direction x ∂normalizedIntervalMeasure := by
  have hBias := integrable_residual_mul_networkTangentFeature_outputBias
    fixed parameters htarget
  have hAmplitude (k : Fin n) :=
    integrable_residual_mul_networkTangentFeature_outputAmplitude
      fixed parameters htarget k
  have hHiddenBias (i : Fin r) :=
    integrable_residual_mul_networkTangentFeature_hiddenBias
      fixed parameters htarget i
  have hHiddenWeight (i : Fin r) (j : Fin n) :=
    integrable_residual_mul_networkTangentFeature_hiddenWeight
      fixed parameters htarget i j
  have hBiasTerm : Integrable (fun x => residual fixed parameters target x *
      ((networkTangentFeature fixed parameters x).outputBias * direction.outputBias))
      normalizedIntervalMeasure := by
    simpa only [mul_assoc] using hBias.mul_const direction.outputBias
  have hAmplitudeTerm (k : Fin n) : Integrable (fun x => residual fixed parameters target x *
      ((networkTangentFeature fixed parameters x).outputAmplitude k *
        direction.outputAmplitude k)) normalizedIntervalMeasure := by
    simpa only [mul_assoc] using (hAmplitude k).mul_const (direction.outputAmplitude k)
  have hHiddenBiasTerm (i : Fin r) : Integrable (fun x => residual fixed parameters target x *
      ((networkTangentFeature fixed parameters x).hiddenBias i * direction.hiddenBias i))
      normalizedIntervalMeasure := by
    simpa only [mul_assoc] using (hHiddenBias i).mul_const (direction.hiddenBias i)
  have hHiddenWeightTerm (i : Fin r) (j : Fin n) : Integrable (fun x =>
      residual fixed parameters target x *
        ((networkTangentFeature fixed parameters x).hiddenWeight i j *
          direction.hiddenWeight i j)) normalizedIntervalMeasure := by
    simpa only [mul_assoc] using (hHiddenWeight i j).mul_const
      (direction.hiddenWeight i j)
  have hAmplitudeSum : Integrable (fun x => ∑ k,
      residual fixed parameters target x *
        ((networkTangentFeature fixed parameters x).outputAmplitude k *
          direction.outputAmplitude k)) normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun k _ => hAmplitudeTerm k
  have hHiddenBiasSum : Integrable (fun x => ∑ i,
      residual fixed parameters target x *
        ((networkTangentFeature fixed parameters x).hiddenBias i * direction.hiddenBias i))
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun i _ => hHiddenBiasTerm i
  have hHiddenWeightSum : Integrable (fun x => ∑ i, ∑ j,
      residual fixed parameters target x *
        ((networkTangentFeature fixed parameters x).hiddenWeight i j *
          direction.hiddenWeight i j)) normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hHiddenWeightTerm i j
  have hPointwise :
      (fun x => residual fixed parameters target x *
        trainableInner (networkTangentFeature fixed parameters x) direction) =
      fun x => residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputBias * direction.outputBias) +
        (∑ k, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputAmplitude k *
            direction.outputAmplitude k)) +
        (∑ i, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenBias i * direction.hiddenBias i)) +
        ∑ i, ∑ j, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenWeight i j *
            direction.hiddenWeight i j) := by
    funext x
    simp only [trainableInner, mul_add, Finset.mul_sum]
  have hIntegralMulConst {feature : ℝ → ℝ} (c : ℝ) :
      (∫ x, residual fixed parameters target x * (feature x * c)
        ∂normalizedIntervalMeasure) =
        (∫ x, residual fixed parameters target x * feature x
          ∂normalizedIntervalMeasure) * c := by
    rw [show (fun x => residual fixed parameters target x * (feature x * c)) =
      fun x => (residual fixed parameters target x * feature x) * c by
        funext x
        ring]
    rw [integral_mul_const]
  simp_rw [networkFirstVariation_eq_trainableInner fixed parameters direction]
  rw [hPointwise]
  have hBiasAmplitudeSum : Integrable (fun x =>
      residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputBias * direction.outputBias) +
        ∑ k, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputAmplitude k *
            direction.outputAmplitude k)) normalizedIntervalMeasure :=
    hBiasTerm.add hAmplitudeSum
  have hBiasAmplitudeHiddenBiasSum : Integrable (fun x =>
      residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputBias * direction.outputBias) +
        (∑ k, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputAmplitude k *
            direction.outputAmplitude k)) +
        ∑ i, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenBias i * direction.hiddenBias i))
      normalizedIntervalMeasure :=
    hBiasAmplitudeSum.add hHiddenBiasSum
  have hIntegralExpansion :
      (∫ x, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputBias * direction.outputBias) +
        (∑ k, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputAmplitude k *
            direction.outputAmplitude k)) +
        (∑ i, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenBias i * direction.hiddenBias i)) +
        ∑ i, ∑ j, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenWeight i j *
            direction.hiddenWeight i j) ∂normalizedIntervalMeasure) =
        (∫ x, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputBias * direction.outputBias)
            ∂normalizedIntervalMeasure) +
        (∫ x, ∑ k, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).outputAmplitude k *
            direction.outputAmplitude k) ∂normalizedIntervalMeasure) +
        (∫ x, ∑ i, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenBias i * direction.hiddenBias i)
            ∂normalizedIntervalMeasure) +
        ∫ x, ∑ i, ∑ j, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenWeight i j *
            direction.hiddenWeight i j) ∂normalizedIntervalMeasure := by
    rw [integral_add hBiasAmplitudeHiddenBiasSum hHiddenWeightSum,
      integral_add hBiasAmplitudeSum hHiddenBiasSum,
      integral_add hBiasTerm hAmplitudeSum]
  rw [hIntegralExpansion]
  simp only [populationGradient, trainableInner]
  have hHiddenWeightIntegral :
      (∫ x, ∑ i, ∑ j, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenWeight i j *
            direction.hiddenWeight i j) ∂normalizedIntervalMeasure) =
        ∑ i, ∑ j, ∫ x, residual fixed parameters target x *
          ((networkTangentFeature fixed parameters x).hiddenWeight i j *
            direction.hiddenWeight i j) ∂normalizedIntervalMeasure := by
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hHiddenWeightTerm i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ fun j _ => hHiddenWeightTerm i j]
  rw [integral_finsetSum Finset.univ fun k _ => hAmplitudeTerm k,
    integral_finsetSum Finset.univ fun i _ => hHiddenBiasTerm i,
    hHiddenWeightIntegral]
  simp_rw [hIntegralMulConst]

end

end MMNNTrain
