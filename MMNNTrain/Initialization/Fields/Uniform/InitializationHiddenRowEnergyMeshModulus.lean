import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenRowFrequencyModulus
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowEnergyTail

/-!
The direct handoff from hidden-row energy to the source-mesh derivative
modulus on unit frequency support.  Its probability input is intentionally
left to the row-energy tail module.
-/

namespace MMNNTrain

noncomputable section

/-- A squared-energy cap and unit-frequency support give the precise
`ℓ²` mesh-modulus budget for one hidden row. -/
theorem hiddenDerivativeRowModulus_le_of_energy_le_frequencyUnit
    {n r : ℕ} (m : ℕ) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) {τ : ℝ}
    (henergy : ∑ j, |trainable.hiddenWeight i j| ^ 2 ≤ τ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    (∑ j, |trainable.hiddenWeight i j| *
      |2 * fixed.innerFrequency j| ^ (m + 1)) ≤
      √τ * √((n : ℝ) * 4 ^ (m + 1)) := by
  calc
    (∑ j, |trainable.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (m + 1)) ≤
        √(∑ j, |trainable.hiddenWeight i j| ^ 2) *
          √((n : ℝ) * 4 ^ (m + 1)) :=
      hiddenDerivativeRowModulus_le_l2_frequencyUnit m fixed trainable i hfrequency
    _ ≤ √τ * √((n : ℝ) * 4 ^ (m + 1)) := by
      gcongr

end

end MMNNTrain
