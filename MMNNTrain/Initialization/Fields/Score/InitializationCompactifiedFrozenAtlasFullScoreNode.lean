import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionVolumeAtlasSmallBall
import MMNNTrain.Initialization.Reference.InitializationFrozenCandidateFiveEventIntersectionSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedFrozenScoreFamilyLipschitz

/-!
# Full frozen score detected by the normal-coordinate volume atlas

The existing disjoint volume atlas avoids exact orthogonality of five fixed
output covectors. A small full frozen-score vector forces the selected
five-coordinate box on whichever atlas stratum contains the environment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The full frozen candidate score vector at a compactified endpoint. -/
def initializationCompactifiedFrozenFullScore (n r M : ℕ) (target : ℝ → ℝ)
    (p : CompactifiedChordEndpoint) (z : InitializationCoordinate n r → ℝ) : Fin r → ℝ :=
  initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
    n r M r target
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r r p.1.1 p.1.2)
      (fun j ↦ Pi.single j 1) z

/-- Selecting a coordinate of the full frozen score agrees with the atlas
candidate evaluated against the corresponding standard coordinate covector. -/
theorem initializationCompactifiedFrozenFullScore_selected_eq
    (n r M : ℕ) (target : ℝ → ℝ) (p : CompactifiedChordEndpoint)
    (z : InitializationCoordinate n r → ℝ) (a : Fin 5 → Fin r) (i : Fin 5) :
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
      n r M 5 target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
        (outerWeightNormalCoordinateTuple r a) z i =
      initializationCompactifiedFrozenFullScore n r M target p z (a i) := by
  rfl

/-- The full frozen score vector has the coefficient-field chart modulus
under unit-frequency, amplitude, residual, and row-sum caps. -/
theorem initializationCompactifiedFrozenFullScore_lipschitz_of_caps
    {n r M : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1)
    {B R U : ℝ} (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hamp : ∀ k : Fin n,
      |outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k| ≤ B)
    (hresidual : ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R)
    (hrow : ∀ j : Fin r,
      (∑ k, |∑ i, (Pi.single j (1 : ℝ) : Fin r → ℝ) i *
        initializationOuterWeightMatrix n r z k i|) ≤ U)
    (p q : CompactifiedChordEndpoint) :
    ‖initializationCompactifiedFrozenFullScore n r M target.eval p z -
      initializationCompactifiedFrozenFullScore n r M target.eval q z‖ ≤
      (U * (B * R)) * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by
  change ‖(fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (outerWeightMatrixEnvironmentTuple n r z)) ((Pi.single j (1 : ℝ)))) -
      (fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r q.1.1 q.1.2
          (outerWeightMatrixEnvironmentTuple n r z)) ((Pi.single j (1 : ℝ))))‖ ≤ _
  exact norm_sub_frozenHiddenTaylorScoreFamily_compactifiedChord_le hn
    (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
    target.continuous_eval (fun j ↦ Pi.single j (1 : ℝ)) hfrequency hB hU
    hamp hresidual hrow p q

/-- On an exposed event, a small full frozen score belongs to the adaptive
five-score box of the disjoint normal-volume atlas. -/
theorem compactifiedFrozenFullScore_small_inter_event_subset_volumeAtlasBox
    (n r M : ℕ) (target : ℝ → ℝ) (p : CompactifiedChordEndpoint)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) (t : ℝ) :
    {z | (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E ∧
      ‖initializationCompactifiedFrozenFullScore n r M target p z‖ ≤ t} ⊆
      initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
        n r M target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
          E t := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  intro k _hk i
  rw [initializationCompactifiedFrozenFullScore_selected_eq]
  exact (norm_le_pi_norm (initializationCompactifiedFrozenFullScore n r M target p z)
    ((outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) i)).trans hz.2

/-- The atlas's scalar-energy band gives an event-restricted fifth-power
bound for a small full frozen score at one compactified endpoint. -/
theorem measure_compactifiedFrozenFullScore_small_inter_event_le_of_energy_bounds
    (n r M : ℕ) (target : RealTrigPolynomial) (p : CompactifiedChordEndpoint)
    (hrank : 2 * (M + 3) < r)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E)
    {energyFloor energyCeiling sigma t : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (hlower : ∀ ep ∈ E,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2) ep)
    (hupper : ∀ ep ∈ E,
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2) ep ≤
        energyCeiling)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ∈ E ∧
        ‖initializationCompactifiedFrozenFullScore n r M target.eval p z‖ ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  exact (measure_mono (compactifiedFrozenFullScore_small_inter_event_subset_volumeAtlasBox
    n r M target.eval p E t)).trans
      (measure_envFrozenCandidate_compactifiedChordVolumeAtlasBox_le_of_energy_bounds
        n r M target p.1.1 p.1.2 hrank E hE henergyFloor hlower hupper hT hsigmaSq
        ht hsigma)

/-- The disjoint normal-volume atlas supplies the fifth-power node charge
for a uniform full frozen-score bound on one shared caps/energy event. -/
theorem measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_atlas_caps
    {n r M : ℕ} (hn : 0 < n) (target : RealTrigPolynomial)
    (hrank : 2 * (M + 3) < r)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) (G : Set (InitializationCoordinate n r → ℝ))
    (hG : G ⊆ {z | (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈ E})
    {energyFloor energyCeiling sigma : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (hlower : ∀ ep ∈ E, ∀ p : CompactifiedChordEndpoint,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2) ep)
    (hupper : ∀ ep ∈ E, ∀ p : CompactifiedChordEndpoint,
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2) ep ≤
        energyCeiling)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hsigma : 0 < sigma)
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
        {z | (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ∈ E ∧ ‖Y p z‖ ≤ 3 * radius / 2} := by
      intro z hz
      exact ⟨hG hz.1, hz.2⟩
    calc
      μ (G ∩ {z | ‖Y p z‖ ≤ 3 * radius / 2}) ≤
          μ {z | (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst) ∈ E ∧ ‖Y p z‖ ≤ 3 * radius / 2} :=
        measure_mono hsubset
      _ ≤ c := by
        exact measure_compactifiedFrozenFullScore_small_inter_event_le_of_energy_bounds
          n r M target p hrank E hE henergyFloor
          (fun ep hep ↦ hlower ep hep p) (fun ep hep ↦ hupper ep hep p)
          hT hsigmaSq (by positivity) hsigma
  have hbound := measure_compactifiedChordEndpointSmallBall_le_of_inter_lipschitz_grid
    μ hN (fun z p ↦ Y p z) G (by positivity : 0 ≤ U * (B * R)) hmesh
      (by intro z hz p q; exact hLip z hz p q) c hnode
  simpa only [μ, Y, c] using hbound

#print axioms measure_compactifiedFrozenFullScore_small_inter_event_le_of_energy_bounds
#print axioms initializationCompactifiedFrozenFullScore_lipschitz_of_caps
#print axioms measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_atlas_caps

end

end MMNNTrain
