import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedFrozenAtlasFullScoreNode
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedActualScoreSharedEnergyBand

/-!
# Shared-energy grid bound for the full frozen compactified score

Each grid point uses its own measurable coefficient-energy band. The pathwise
shared event is charged once, rather than once for each grid point.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A single raw event contained in every grid node's measurable energy band
gives the fifth-power uniform frozen-score bound, with one complement charge. -/
theorem measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_node_bands
    {n r M : ℕ} (hn : 0 < n) (target : RealTrigPolynomial)
    (hrank : 2 * (M + 3) < r)
    (G : Set (InitializationCoordinate n r → ℝ))
    {energyFloor energyCeiling sigma : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hsigma : 0 < sigma)
    (hband : ∀ p : CompactifiedChordEndpoint, G ⊆
      (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)) ⁻¹'
        initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
            n r 5 p.1.1 p.1.2) energyFloor energyCeiling)
    {B R U : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hcaps : ∀ z ∈ G,
      (∀ j,
        |(fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1) ∧
      (∀ k : Fin n,
        |outerWeightMatrixEnvironmentOutputAmplitude n r
          (outerWeightMatrixEnvironmentTuple n r z) k| ≤ B) ∧
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R ∧
      (∀ j : Fin r,
        (∑ k, |∑ i, (Pi.single j (1 : ℝ) : Fin r → ℝ) i *
          initializationOuterWeightMatrix n r z k i|) ≤ U))
    {N : ℕ} (hN : 0 < N) {radius : ℝ} (hradius : 0 ≤ radius)
    (hmesh : (U * (B * R)) * (4 / (N : ℝ)) ≤ radius / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖initializationCompactifiedFrozenFullScore n r M target.eval p z‖ ≤ radius} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (3 * radius / 2)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Y := initializationCompactifiedFrozenFullScore n r M target.eval
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (3 * radius / 2)))) ^ 5
  have hLip : ∀ z ∈ G, ∀ p q : CompactifiedChordEndpoint,
      ‖Y p z - Y q z‖ ≤
        (U * (B * R)) * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by
    intro z hz p q
    rcases hcaps z hz with ⟨hfreq, hamp, hres, hrow⟩
    exact initializationCompactifiedFrozenFullScore_lipschitz_of_caps hn z target
      hfreq hB hU hamp hres hrow p q
  have hnode (i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N}) :
      μ (G ∩ {z | ‖Y (compactifiedChordEndpointGridPoint hN i) z‖ ≤
        3 * radius / 2}) ≤ c := by
    let p := compactifiedChordEndpointGridPoint hN i
    have hsubset : G ∩ {z | ‖Y p z‖ ≤ 3 * radius / 2} ⊆
        initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
            n r 5 p.1.1 p.1.2)
          (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2) energyFloor energyCeiling)
          (3 * radius / 2) := by
      intro z hz
      exact compactifiedFrozenFullScore_small_inter_event_subset_volumeAtlasBox
        n r M target.eval p _ _ ⟨hband p hz.1, hz.2⟩
    exact (measure_mono hsubset).trans
      (measure_envFrozenCandidate_compactifiedChordVolumeAtlasBox_le_of_energyBand
        n r M target p.1.1 p.1.2 hrank henergyFloor hT hsigmaSq
        (by positivity) hsigma)
  have hbound := measure_compactifiedChordEndpointSmallBall_le_of_inter_lipschitz_grid
    μ hN (fun z p ↦ Y p z) G (by positivity : 0 ≤ U * (B * R)) hmesh
      (by intro z hz p q; exact hLip z hz p q) c hnode
  simpa only [μ, Y, c] using hbound

#print axioms measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_node_bands

/-- The already constructed raw shared-energy event supplies all node bands;
only the independent chart-Lipschitz caps remain to be provided. -/
theorem measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_shared_energy_event
    {n r M : ℕ} (hn : 0 < n) (target : RealTrigPolynomial)
    (hrank : 2 * (M + 3) < r)
    {energyFloor amplitudeCap residualCap B₀ A W H L sigma : ℝ}
    (henergyFloor : 0 ≤ energyFloor) (hamplitudeCap : 0 ≤ amplitudeCap)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * residualCap ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (hsigma : 0 < sigma)
    {B R U : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hcaps : ∀ z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
        n r M target energyFloor amplitudeCap residualCap B₀ A W H L,
      (∀ j,
        |(fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1) ∧
      (∀ k : Fin n,
        |outerWeightMatrixEnvironmentOutputAmplitude n r
          (outerWeightMatrixEnvironmentTuple n r z) k| ≤ B) ∧
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R ∧
      (∀ j : Fin r,
        (∑ k, |∑ i, (Pi.single j (1 : ℝ) : Fin r → ℝ) i *
          initializationOuterWeightMatrix n r z k i|) ≤ U))
    {N : ℕ} (hN : 0 < N) {radius : ℝ} (hradius : 0 ≤ radius)
    (hmesh : (U * (B * R)) * (4 / (N : ℝ)) ≤ radius / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖initializationCompactifiedFrozenFullScore n r M target.eval p z‖ ≤ radius} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent
          n r M target energyFloor amplitudeCap residualCap B₀ A W H L)ᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (3 * radius / 2)))) ^ 5 := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  apply measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_node_bands
    hn target hrank
    (initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B₀ A W H L)
    henergyFloor hT hsigmaSq hsigma
  · intro p z hz
    exact (initializationCompactifiedActualScoreSharedEnergyBandEvent_subset_node_band
      hn0 target energyFloor amplitudeCap residualCap B₀ A W H
      L hamplitudeCap p hz).1
  · exact hB
  · exact hR
  · exact hU
  · exact hcaps
  · exact hN
  · exact hradius
  · exact hmesh

#print axioms measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_shared_energy_event

end

end MMNNTrain
