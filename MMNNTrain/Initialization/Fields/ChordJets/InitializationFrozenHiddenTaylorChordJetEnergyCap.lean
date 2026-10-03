import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSharedCapsUniformEvent

/-!
# Chart energy from a quadratic output-amplitude cap

A cap on the total amplitude energy is sharper than summing coordinatewise
full-entry bounds. It is the deterministic input for a width-free chart
Gaussian budget at the manuscript's `log log n` scale.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The shared event's residual cap and a quadratic amplitude cap control
the concrete chart-jet coefficient budget without an `n * A²` loss. -/
theorem frozenChordJetChartCoefficientBudget_le_of_amplitudeEnergyCap
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L C : ℝ}
    (hR : 0 ≤ residualCap) (hC : 0 ≤ C)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (hAmpEnergy :
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k) ^ 2) ≤ C) :
    frozenChordJetChartCoefficientBudget (M := M)
      (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrix n r z) target.eval target.continuous_eval ≤
        C * (10 * residualCap ^ 2) := by
  have hRes := (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
    hn target z hz).2.2.1
  have hResSq :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
        n r M (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrix n r z) target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ ^ 2 ≤
        residualCap ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hR).mpr hRes
  unfold frozenChordJetChartCoefficientBudget
  calc
    (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r
      (outerWeightMatrixEnvironmentTuple n r z) k) ^ 2) *
        (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
          n r M (outerWeightMatrixEnvironmentTuple n r z)
          (initializationOuterWeightMatrix n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖ ^ 2) ≤
      C * (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
        n r M (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrix n r z) target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_right hAmpEnergy (by positivity)
    _ ≤ C * (10 * residualCap ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hResSq (by norm_num)) hC

/-- A total-amplitude cap converts the existing chart Gaussian tail into a
conditional `exp (-r)` good-event estimate at the sharper budget scale. -/
theorem frozenChordJetUniformC1GoodSourceEvent_compl_prob_le_of_amplitudeEnergyCap
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L C K : ℝ}
    (hR : 0 ≤ residualCap) (hC : 0 ≤ C) (hK : 0 < K)
    (hcalibration : C * (10 * residualCap ^ 2) ≤ 3 * K)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (hAmpEnergy :
      (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k) ^ 2) ≤ C) :
    ((Measure.pi (fun _ : Fin n × Fin r ↦
      gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).real
        (frozenChordJetUniformC1GoodSourceEvent (M := M)
          (fixedParametersOfUniformFixedBlock (r := r)
            (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
              (outerWeightMatrixEnvironmentTuple n r z))) hn
          (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
            hn.ne' target z hz).1
          (outerWeightMatrixEnvironmentTuple n r z)
          (initializationOuterWeightMatrix n r z)
          target.eval target.continuous_eval K)ᶜ ≤
      Real.exp (-(r : ℝ)) := by
  have hfrequency :=
    (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn.ne' target z hz).1
  have hbudget :=
    (frozenChordJetChartCoefficientBudget_le_of_amplitudeEnergyCap
      hn.ne' target hR hC z hz hAmpEnergy).trans hcalibration
  exact frozenChordJetUniformC1GoodSourceEvent_compl_prob_le
    _ hn hr hfrequency _ _ target.eval target.continuous_eval hK hbudget

#print axioms frozenChordJetChartCoefficientBudget_le_of_amplitudeEnergyCap
#print axioms frozenChordJetUniformC1GoodSourceEvent_compl_prob_le_of_amplitudeEnergyCap

end

end MMNNTrain
