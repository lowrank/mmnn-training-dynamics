import MMNNTrain.InitializationFrozenHiddenTaylorChordJetSharedCapsUniformEvent
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetUniformLogThreshold

/-!
# Logarithmic uniform chord-jet event on the initialized shared band

The existing shared-energy caps produce the conditional Gaussian chart event.
For the manuscript's logarithmic width regime, its pathwise vector `C¹`
bound fits below `log n` without any factor depending on output width.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- A logarithmic-logarithmic chart energy cap gives an `exp(-r)` bad-event
charge and a pathwise `log n` vector bound for all first-order chart jets. -/
theorem frozenChordJet_sharedCaps_uniformLogEvent
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L C : ℝ}
    (hR : 0 ≤ residualCap) (hC : 0 ≤ C)
    (hlog : 486 * (C + 1) ≤ Real.log (n : ℝ))
    (henergy : (n : ℝ) * A ^ 2 * (10 * residualCap ^ 2) ≤
      3 * (C * Real.log (Real.log (n : ℝ)) + 1))
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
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
  · exact frozenChordJetUniformC1GoodSourceEvent_compl_prob_le_of_sharedCaps
      hn hr target hR hK henergy z hz
  · intro x hx u v hu hv j hj
    exact frozenChordJetUniformC1GoodSourceEvent_controls_vector
      fixed hn hf (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrix n r z) target.eval target.continuous_eval
      hK hthreshold x hx hu hv j hj

#print axioms frozenChordJet_sharedCaps_uniformLogEvent

end

end MMNNTrain
