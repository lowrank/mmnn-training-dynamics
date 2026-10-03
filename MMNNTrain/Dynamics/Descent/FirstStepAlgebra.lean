import MMNNTrain.Model.Calculus.PopulationGradient
import Mathlib.Tactic

/-!
Exact first-update algebra for the concrete population-gradient field.
These identities are quantitative-free inputs for the later first-kick shell
geometry: every displayed movement is an equality, not a stability estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output bias after one population-gradient update. -/
theorem populationGradientStep_outputBias {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta : ℝ) :
    (simultaneousStep parameters (populationGradient fixed parameters target) eta).outputBias =
      parameters.outputBias - eta *
        ∫ x, residual fixed parameters target x *
          (networkTangentFeature fixed parameters x).outputBias
            ∂normalizedIntervalMeasure := by
  rw [simultaneousStep_outputBias, populationGradient_outputBias]

/-- Every output amplitude after one population-gradient update. -/
theorem populationGradientStep_outputAmplitude {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta : ℝ) (k : Fin n) :
    (simultaneousStep parameters (populationGradient fixed parameters target) eta).outputAmplitude k =
      parameters.outputAmplitude k - eta *
        ∫ x, residual fixed parameters target x *
          (networkTangentFeature fixed parameters x).outputAmplitude k
            ∂normalizedIntervalMeasure := by
  rw [simultaneousStep_outputAmplitude, populationGradient_outputAmplitude]

/-- Every hidden bias after one population-gradient update. -/
theorem populationGradientStep_hiddenBias {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta : ℝ) (i : Fin r) :
    (simultaneousStep parameters (populationGradient fixed parameters target) eta).hiddenBias i =
      parameters.hiddenBias i - eta *
        ∫ x, residual fixed parameters target x *
          (networkTangentFeature fixed parameters x).hiddenBias i
            ∂normalizedIntervalMeasure := by
  rw [simultaneousStep_hiddenBias, populationGradient_hiddenBias]

/-- Every hidden weight after one population-gradient update. -/
theorem populationGradientStep_hiddenWeight {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta : ℝ) (i : Fin r) (j : Fin n) :
    (simultaneousStep parameters (populationGradient fixed parameters target) eta).hiddenWeight i j =
      parameters.hiddenWeight i j - eta *
        ∫ x, residual fixed parameters target x *
          (networkTangentFeature fixed parameters x).hiddenWeight i j
            ∂normalizedIntervalMeasure := by
  rw [simultaneousStep_hiddenWeight, populationGradient_hiddenWeight]

/-- An exact hidden-coordinate expansion after the population-gradient kick. -/
theorem hiddenCoordinate_populationGradientStep {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta x : ℝ) (i : Fin r) :
    hiddenCoordinate fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) i x =
      hiddenCoordinate fixed parameters i x - eta *
        ((∫ y, residual fixed parameters target y *
          (networkTangentFeature fixed parameters y).hiddenBias i
            ∂normalizedIntervalMeasure) +
          ∑ j, (∫ y, residual fixed parameters target y *
            (networkTangentFeature fixed parameters y).hiddenWeight i j
              ∂normalizedIntervalMeasure) * innerFeature fixed j x) := by
  rw [← parameterPerturb_neg_eq_simultaneousStep]
  rw [hiddenCoordinate_parameterPerturb]
  simp only [hiddenDirectionalVariation, populationGradient_hiddenBias,
    populationGradient_hiddenWeight, neg_mul]
  ring

/-- An exact outer-phase expansion after the population-gradient kick. -/
theorem outerPhase_populationGradientStep {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (eta x : ℝ) (k : Fin n) :
    outerPhase fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) k x =
      outerPhase fixed parameters k x - eta *
        ∑ i, fixed.outerWeight k i *
          ((∫ y, residual fixed parameters target y *
            (networkTangentFeature fixed parameters y).hiddenBias i
              ∂normalizedIntervalMeasure) +
            ∑ j, (∫ y, residual fixed parameters target y *
              (networkTangentFeature fixed parameters y).hiddenWeight i j
                ∂normalizedIntervalMeasure) * innerFeature fixed j x) := by
  rw [← parameterPerturb_neg_eq_simultaneousStep]
  rw [outerPhase_parameterPerturb]
  simp only [outerPhaseDirectionalVariation, hiddenDirectionalVariation,
    populationGradient_hiddenBias, populationGradient_hiddenWeight, neg_mul]
  ring

end

end MMNNTrain
