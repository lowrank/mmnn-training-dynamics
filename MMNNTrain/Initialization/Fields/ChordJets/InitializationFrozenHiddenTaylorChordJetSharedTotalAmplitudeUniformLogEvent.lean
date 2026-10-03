import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSharedTotalAmplitudeEnergyEvent
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUniformLogEnergyCap

/-!
# Logarithmic chord-jet control on the augmented shared event

The shared initialization event with physical output-amplitude energy below one
feeds the width-free conditional chart Gaussian estimate directly.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The augmented shared event gives an `exp (-r)` conditional chart exception
and a width-free `log n` vector bound when its residual cap meets the stated calibration. -/
theorem frozenChordJet_sharedTotalAmplitudeEnergy_uniformLogEvent
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L C : ℝ}
    (hR : 0 ≤ residualCap) (hC : 0 ≤ C)
    (hlog : 486 * (C + 1) ≤ Real.log (n : ℝ))
    (henergy : 10 * residualCap ^ 2 ≤
      3 * (C * Real.log (Real.log (n : ℝ)) + 1))
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    let fixed := fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z))
    let hf := (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn.ne' target z hz.1).1
    let G := frozenChordJetUniformC1GoodSourceEvent (M := M)
      fixed hn hf (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrix n r z)
      target.eval target.continuous_eval
      (C * Real.log (Real.log (n : ℝ)) + 1)
    (((Measure.pi (fun _ : Fin n × Fin r ↦
      gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).real Gᶜ ≤
      Real.exp (-(r : ℝ))) ∧
    (∀ x ∈ G, ∀ u v : ℝ, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      ∀ j : Fin 10, j = 0 ∨ j = 1 ∨ j = 2 →
      ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed
          (outerWeightMatrixEnvironmentTuple n r z)
          (initializationOuterWeightMatrix n r z) target.eval x i j (u, v)) :
        EuclideanSpace ℝ (Fin r))‖ ≤ Real.log (n : ℝ)) := by
  have hAmpEnergy :=
    initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent_amplitude_energy_le_one
      target z hz
  have henergy' : (1 : ℝ) * (10 * residualCap ^ 2) ≤
      3 * (C * Real.log (Real.log (n : ℝ)) + 1) := by
    simpa only [one_mul] using henergy
  simpa only [one_mul] using
    frozenChordJet_amplitudeEnergyCap_uniformLogEvent hn hr target hR hC
      (by norm_num : (0 : ℝ) ≤ 1) hlog henergy' z hz.1 hAmpEnergy

end

end MMNNTrain
