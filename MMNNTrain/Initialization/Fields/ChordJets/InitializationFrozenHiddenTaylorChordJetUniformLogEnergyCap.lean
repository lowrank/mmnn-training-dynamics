import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetEnergyCap
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUniformLogThreshold

/-!
# Logarithmic uniform chord-jet event from total amplitude energy

The chart coefficient budget is controlled by total physical output-amplitude
energy rather than a coordinatewise amplitude cap. This avoids the artificial
factor of output width in the logarithmic uniform-field estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- On the shared initialization band and a total-amplitude-energy cap, the
selected normal Gaussian chart field has an `exp (-r)` exceptional probability
and a width-free logarithmic uniform bound. -/
theorem frozenChordJet_amplitudeEnergyCap_uniformLogEvent
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L C E : ℝ}
    (hR : 0 ≤ residualCap) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hlog : 486 * (C + 1) ≤ Real.log (n : ℝ))
    (henergy : E * (10 * residualCap ^ 2) ≤
      3 * (C * Real.log (Real.log (n : ℝ)) + 1))
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (hAmpEnergy :
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k) ^ 2) ≤ E) :
    let fixed := fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z))
    let hf := (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn.ne' target z hz).1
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
  intro fixed hf G
  have hlogn : 1 ≤ Real.log (n : ℝ) := by nlinarith
  have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn
  have hK : 0 < C * Real.log (Real.log (n : ℝ)) + 1 := by positivity
  have hthreshold := frozenChordJet_uniformLogThreshold_of_log_large hC hlog
  constructor
  · exact frozenChordJetUniformC1GoodSourceEvent_compl_prob_le_of_amplitudeEnergyCap
      hn hr target hR hE hK henergy z hz hAmpEnergy
  · intro x hx u v hu hv j hj
    exact frozenChordJetUniformC1GoodSourceEvent_controls_vector
      fixed hn hf (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrix n r z) target.eval target.continuous_eval
      hK hthreshold x hx hu hv j hj

#print axioms frozenChordJet_amplitudeEnergyCap_uniformLogEvent

end

end MMNNTrain
