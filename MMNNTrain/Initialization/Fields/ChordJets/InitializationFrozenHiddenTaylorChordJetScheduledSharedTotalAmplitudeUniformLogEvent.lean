import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledEnergyCalibration
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSharedTotalAmplitudeUniformLogEvent

/-!
# Scheduled logarithmic chart control on the augmented shared event

At the logarithmic hidden rank, the physical unit-amplitude cap and the
scheduled residual radius give the manuscript's width-free chart-jet estimate.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Eventually, every sample in the augmented shared event has a conditional
`exp (-r)` chart exception and a pathwise `log n` vector bound on its good source event. -/
theorem eventually_frozenChordJet_scheduledSharedTotalAmplitude_uniformLogEvent
    {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let C := frozenChordJetScheduledEnergyConstant target D
      (0 < n ∧ 0 < r) ∧
      (9 * Real.sqrt (6 * (C * Real.log (Real.log (n : ℝ)) + 1)) ≤
          Real.log (n : ℝ)) ∧
      ∀ (hn : 0 < n) (_hr : 0 < r) (M : ℕ) (energyFloor amplitudeCap A W H L : ℝ)
        (z : InitializationCoordinate n r → ℝ)
        (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
          n r M target energyFloor amplitudeCap residualCap B A W H L),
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
  let C := frozenChordJetScheduledEnergyConstant target D
  have hC : 0 ≤ C := frozenChordJetScheduledEnergyConstant_nonneg target hD
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards
    [eventually_frozenChordJet_scheduledEnergyCalibration (R := R) hD target,
     eventually_frozenChordJet_uniformLogThreshold C hC,
     hlog.eventually (eventually_ge_atTop (486 * (C + 1))),
     (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1),
     eventually_gt_atTop (0 : ℕ)]
      with n henergy hthreshold hloglarge hrank hn
  dsimp only at henergy hthreshold ⊢
  have hr' : 0 < logarithmicHiddenRank R n := by omega
  refine ⟨⟨hn, hr'⟩, hthreshold, ?_⟩
  intro hn0 hr0 M energyFloor amplitudeCap A W H L z hz
  have hresidual : 0 ≤ fullEntryGaussianTrainableThreshold n
        (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
      target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3) := by
    have hB : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) :=
      Real.sqrt_nonneg _
    have hF : 0 ≤ frozenResidualNormLogarithmicRadius n (D + 3) :=
      frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
    exact add_nonneg (add_nonneg hB target.coefficientSum_nonneg) hF
  exact frozenChordJet_sharedTotalAmplitudeEnergy_uniformLogEvent
    hn0 hr0 target hresidual hC hloglarge henergy z hz

end

end MMNNTrain
