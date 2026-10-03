import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetEnergyCap
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationPhysicalOutputAmplitudeEnergyTail

/-!
# Shared score event with a total output-amplitude energy cap

The coordinatewise amplitude bounds in the original shared event incur a width
factor in the chart covariance estimate. Intersecting with the physical
quadratic-energy cap removes that loss for a single `exp (-n/4)` charge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The original shared event augmented by a strict unit cap on physical output-amplitude energy. -/
def initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
    (n r M : ℕ) (target : RealTrigPolynomial)
    (energyFloor amplitudeCap residualCap B A W H L : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
    energyFloor amplitudeCap residualCap B A W H L ∩
  {z | (∑ k, initializationOutputAmplitudeVector n r z k ^ 2) < (1 : ℝ)}

/-- The augmented event bounds the actual physical amplitude energy retained by the chart. -/
theorem initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent_amplitude_energy_le_one
    {n r M : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r
      (outerWeightMatrixEnvironmentTuple n r z) k) ^ 2) ≤ (1 : ℝ) := by
  have h : (∑ k, initializationOutputAmplitudeVector n r z k ^ 2) < (1 : ℝ) := hz.2
  simpa only [outerWeightMatrixEnvironmentOutputAmplitude,
    outerWeightMatrixEnvironmentTuple, initializationOutputAmplitudeVector] using h.le

/-- The augmented event supplies the width-free chart-jet coefficient budget. -/
theorem frozenChordJetChartCoefficientBudget_le_of_sharedTotalAmplitudeEnergyEvent
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (hR : 0 ≤ residualCap) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    frozenChordJetChartCoefficientBudget (M := M)
      (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrix n r z) target.eval target.continuous_eval ≤
        10 * residualCap ^ 2 := by
  have henergy :=
    initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent_amplitude_energy_le_one
      target z hz
  simpa only [one_mul] using
    frozenChordJetChartCoefficientBudget_le_of_amplitudeEnergyCap
      hn target hR (by norm_num : (0 : ℝ) ≤ 1) z hz.1 henergy

/-- The unit-amplitude augmentation costs one exponentially small global charge. -/
theorem measure_initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent_compl_le
    (n r M : ℕ) (hn : n ≠ 0) (target : RealTrigPolynomial)
    (energyFloor amplitudeCap residualCap B A W H L : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
        n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
          energyFloor amplitudeCap residualCap B A W H L)ᶜ +
        ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let shared := initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
    energyFloor amplitudeCap residualCap B A W H L
  let amp := {z : InitializationCoordinate n r → ℝ |
    (∑ k, initializationOutputAmplitudeVector n r z k ^ 2) < (1 : ℝ)}
  have htail : μ ampᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) := by
    have hset : ampᶜ =
        {z | (1 : ℝ) ≤ ∑ k, initializationOutputAmplitudeVector n r z k ^ 2} := by
      ext z
      simp only [amp, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [hset, ← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (initialization_outputAmplitude_sq_sum_one_le_exp_neg_width_div_four n r hn)
  change μ (shared ∩ amp)ᶜ ≤ μ sharedᶜ + ENNReal.ofReal _
  rw [Set.compl_inter]
  exact (measure_union_le _ _).trans (add_le_add le_rfl htail)

end

end MMNNTrain
