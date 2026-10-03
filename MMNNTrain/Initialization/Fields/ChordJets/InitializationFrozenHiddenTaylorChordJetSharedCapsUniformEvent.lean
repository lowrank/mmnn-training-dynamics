import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUniformC1Event
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedFrozenAtlasSharedCaps

/-!
# Shared-energy caps imply the uniform normal chord-jet event

The existing initialized shared-energy event provides the frequency,
coordinate-amplitude, and frozen residual bounds required by the chart
Gaussian tail. The resulting conditional estimate uses the actual selected
normal projection, not a fresh independent projection.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The shared-energy event bounds the integrated ten-jet energy by its
explicit amplitude/residual cap. -/
theorem frozenChordJetChartCoefficientBudget_le_of_sharedCaps
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (hR : 0 ≤ residualCap)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    frozenChordJetChartCoefficientBudget (M := M)
      (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrix n r z) target.eval target.continuous_eval ≤
        (n : ℝ) * A ^ 2 * (10 * residualCap ^ 2) := by
  obtain ⟨_, hAmp, hRes, _⟩ :=
    initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn target z hz
  have hAmpEnergy : (∑ k : Fin n,
      (outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k) ^ 2) ≤
        (n : ℝ) * A ^ 2 := by
    calc
      _ ≤ ∑ _k : Fin n, A ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        simpa only [sq_abs] using
          (pow_le_pow_left₀ (abs_nonneg _ ) (hAmp k) 2)
      _ = (n : ℝ) * A ^ 2 := by simp
  have hResSq : ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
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
      (n : ℝ) * A ^ 2 *
        (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
          n r M (outerWeightMatrixEnvironmentTuple n r z)
          (initializationOuterWeightMatrix n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_right hAmpEnergy (by positivity)
    _ ≤ (n : ℝ) * A ^ 2 * (10 * residualCap ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hResSq (by norm_num)) (by positivity)

/-- Conditional on a realized shared-energy environment, the selected normal
source fails the uniform chord-chart event with probability at most `exp(-r)`. -/
theorem frozenChordJetUniformC1GoodSourceEvent_compl_prob_le_of_sharedCaps
    {n r M : ℕ} (hn : 0 < n) (hr : 0 < r) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K : ℝ}
    (hR : 0 ≤ residualCap) (hK : 0 < K)
    (hcalibration : (n : ℝ) * A ^ 2 * (10 * residualCap ^ 2) ≤ 3 * K)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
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
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
      (outerWeightMatrixEnvironmentTuple n r z))
  have hfreq :=
    (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn.ne' target z hz).1
  have hbudget :=
    (frozenChordJetChartCoefficientBudget_le_of_sharedCaps
      hn.ne' target hR z hz).trans hcalibration
  exact frozenChordJetUniformC1GoodSourceEvent_compl_prob_le
    fixed hn hr hfreq (outerWeightMatrixEnvironmentTuple n r z)
    (initializationOuterWeightMatrix n r z)
    target.eval target.continuous_eval hK hbudget

#print axioms frozenChordJetChartCoefficientBudget_le_of_sharedCaps
#print axioms frozenChordJetUniformC1GoodSourceEvent_compl_prob_le_of_sharedCaps

end

end MMNNTrain
