import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionCertificate
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionEnergyEvent
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorWeightedSmallBall
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateVolumePartition

/-!
The disjoint normal-volume atlas for a replicated source section.

For literal compactified chords the five source sections agree, so their
coefficient Gram is rank one.  The correct covariance input is instead one
scalar coefficient-energy floor times a normal-coordinate volume floor.  This
file combines the explicit `1 / 32` normal-volume atlas with the existing
chart-mass-weighted conditional Gaussian transport.  Thus the finite choice of
normal coordinates costs no `r^5` union factor.

The remaining analytic input is deliberately isolated as a measurable
conditioning event on which the scalar energy is bounded below and the five
selected covariance traces are bounded above.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The adaptive five-score box associated with the disjoint `1 / 32`
normal-volume stratum of an exposed environment, restricted to a supplied
coefficient-energy good event. -/
def initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (t : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z |
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈ G ∧
    ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
          ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
            n r M (1 / 32) k →
      ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ t}

/-- A common scalar-energy floor and trace ceiling on a measurable event give
one adaptive frozen five-score small-ball charge.  The normal-volume partition
is weighted by its chart masses, so the finite coordinate atlas introduces no
factor depending on its cardinality. -/
theorem measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_trace
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hsections : ∀ e i j, v e i = v e j)
    (hrank : 2 * (M + 3) < r)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G)
    {energyFloor T sigma t : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (henergy : ∀ ep ∈ G,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep)
    (htrace : ∀ (a : Fin 5 → Fin r) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)),
      ep ∈ G →
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
        (outerWeightNormalCoordinateTuple r a) ep).trace ≤ T)
    (hT : 0 < T)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) / T ^ 4)
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
        n r M target v G t) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let I := Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
  let V : I → Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) := fun k ↦
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
      n r M (1 / 32) k
  let E : I → Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) := fun k ↦
    V k ∩ G
  let u : I → Fin 5 → Fin r → ℝ := fun k ↦
    outerWeightNormalCoordinateTuple r
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
  let S : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦ X ⁻¹' E k
  let L : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦
    {z | ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (u k) z i| ≤ t} ∩ S k
  let A := initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
    n r M target v G t
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hV : ∀ k : I, MeasurableSet (V k) := by
    intro k
    exact
      measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
      n r M (1 / 32) k
  have hE : ∀ k : I, MeasurableSet (E k) := by
    intro k
    exact (hV k).inter hG
  have hS : ∀ k : I, MeasurableSet (S k) := by
    intro k
    exact (hE k).preimage hX
  have hVdisjoint : Pairwise (fun k l ↦ Disjoint (V k) (V l)) := by
    intro k l hkl
    exact pairwiseDisjoint_normalVolumeFiniteStratumLift n r M (1 / 32) hkl
  have hEdisjoint : Pairwise (fun k l ↦ Disjoint (E k) (E l)) := by
    intro k l hkl
    apply Disjoint.mono
    · exact Set.inter_subset_left
    · exact Set.inter_subset_left
    · exact hVdisjoint hkl
  have hSdisjoint : Pairwise (fun k l ↦ Disjoint (S k) (S l)) := by
    intro k l hkl
    exact Disjoint.preimage X (hEdisjoint hkl)
  have hcertificate : ∀ k : I,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target v htarget hvmeas (u k) sigma (E k) := by
    intro k
    refine hasEnvFrozenCandidateCert_commonSection_coordinateVolume
      n r M v htarget hvmeas
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) (E k)
      hsections henergyFloor (by norm_num) ?_ ?_ ?_ hT hsigmaSq
    · intro ep hep
      have hvolume : ep ∈ V k := hep.1
      exact normalVolumeFiniteStratumLift_subset_volumeChart
        n r M (1 / 32) k hvolume
    · intro ep hep
      exact henergy ep hep.2
    · intro ep hep
      exact htrace
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) ep hep.2
  have hlocal : ∀ k : I, μ (L k) ≤ c * μ (S k) := by
    intro k
    have hmap : μ (S k) = μ.map X (E k) := by
      dsimp only [S]
      symm
      exact Measure.map_apply_of_aemeasurable hX.aemeasurable (hE k)
    rw [hmap]
    dsimp only [L]
    simpa only [μ, X, E, u, c] using
      (measure_environmentDependentFrozenCandidate_finFive_abs_inter_chart_le_mul_of_covariance
        n r M v htarget hvcont hvmeas (u k) (E k) (hE k) ht hsigma (hcertificate k))
  have hcover : A ⊆ (∅ : Set (InitializationCoordinate n r → ℝ)) ∪ ⋃ k : I, L k := by
    intro z hz
    rcases hz with ⟨hgood, hbox⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1
      (univ_subset_iUnion_normalVolumeFiniteStratumLift_one_div_32 n r M hrank
        (Set.mem_univ (X z)))
    apply Or.inr
    apply Set.mem_iUnion.2
    refine ⟨k, ?_⟩
    have hchart : X z ∈ V k := hk
    refine ⟨?_, ⟨hchart, hgood⟩⟩
    change ∀ k : I, X z ∈ V k → ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (u k) z i| ≤ t at hbox
    exact hbox k hchart
  have htail := measure_le_measure_bad_add_uniform_weighted_disjoint_cover
    A (∅ : Set (InitializationCoordinate n r → ℝ)) S L hS hSdisjoint hlocal hcover
  change μ A ≤ c
  simpa only [measure_empty, zero_add] using htail

/-- On a replicated family, an upper common-energy bound supplies the trace
ceiling automatically, so the atlas needs only scalar energy bounds. -/
theorem measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_bounds
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hsections : ∀ e i j, v e i = v e j)
    (hrank : 2 * (M + 3) < r)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G)
    {energyFloor energyCeiling sigma t : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (hlower : ∀ ep ∈ G,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep)
    (hupper : ∀ ep ∈ G,
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep ≤ energyCeiling)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
        n r M target v G t) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  apply measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_trace
    n r M v htarget hvcont hvmeas hsections hrank G hG henergyFloor hlower
  · intro a ep hep
    calc
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
          (outerWeightNormalCoordinateTuple r a) ep).trace ≤
          5 * (outerWeightVariance r : ℝ) *
            initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
              n r M target v ep :=
        envFrozenCandidateCovariance_trace_le_five_mul_commonEnergy_of_unit_covectors
          n r M target v (outerWeightNormalCoordinateTuple r a) hsections ep (by
            intro i
            rw [EuclideanSpace.real_norm_sq_eq]
            simp only [Equiv.apply_symm_apply, outerWeightNormalCoordinateTuple]
            simp)
      _ ≤ 5 * (outerWeightVariance r : ℝ) * energyCeiling :=
        mul_le_mul_of_nonneg_left (hupper ep hep) (by positivity)
  · exact hT
  · exact hsigmaSq
  · exact ht
  · exact hsigma

/-- The preceding adaptive atlas specializes to the literal replicated
compactified-chord family.  Its only remaining analytic premise is the
common-section energy/trace event; normal-volume coverage is deterministic. -/
theorem measure_envFrozenCandidate_compactifiedChordVolumeAtlasBox_le_of_energy_trace
    (n r M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (hrank : 2 * (M + 3) < r)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G)
    {energyFloor T sigma t : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (henergy : ∀ ep ∈ G,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) ep)
    (htrace : ∀ (a : Fin 5 → Fin r) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)),
      ep ∈ G →
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightNormalCoordinateTuple r a) ep).trace ≤ T)
    (hT : 0 < T)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) / T ^ 4)
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) G t) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  exact measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_trace
    n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    target.continuous_eval
    (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
      n r 5 x y e j)
    (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
      n r 5 x y j)
    (by intro e i j; rfl)
    hrank G hG henergyFloor henergy htrace hT hsigmaSq ht hsigma

/-- For literal compactified chords, the common-energy ceiling supplies the
trace ceiling, leaving a two-sided scalar-energy event as the only input. -/
theorem measure_envFrozenCandidate_compactifiedChordVolumeAtlasBox_le_of_energy_bounds
    (n r M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (hrank : 2 * (M + 3) < r)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G)
    {energyFloor energyCeiling sigma t : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (hlower : ∀ ep ∈ G,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) ep)
    (hupper : ∀ ep ∈ G,
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) ep ≤
        energyCeiling)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) G t) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  exact measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_bounds
    n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    target.continuous_eval
    (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
      n r 5 x y e j)
    (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
    (by intro e i j; rfl)
    hrank G hG henergyFloor hlower hupper hT hsigmaSq ht hsigma

/-- The literal Borel common-energy band directly supplies the frozen
compactified-chord atlas hypotheses.  Its complement is the exact event for
which the remaining conditional concentration theorem must provide a tail. -/
theorem measure_envFrozenCandidate_compactifiedChordVolumeAtlasBox_le_of_energyBand
    (n r M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (hrank : 2 * (M + 3) < r)
    {energyFloor energyCeiling sigma t : ℝ}
    (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            energyFloor energyCeiling)
          t) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  apply measure_envFrozenCandidate_compactifiedChordVolumeAtlasBox_le_of_energy_bounds
    n r M target x y hrank
    (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      energyFloor energyCeiling)
  · exact measurableSet_initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
      energyFloor energyCeiling
  · exact henergyFloor
  · intro ep hep
    exact commonSectionEnergyFloor_of_mem_energyBand
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      energyFloor energyCeiling ep hep
  · intro ep hep
    exact commonSectionEnergyCeiling_of_mem_energyBand
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      energyFloor energyCeiling ep hep
  · exact hT
  · exact hsigmaSq
  · exact ht
  · exact hsigma

end

end MMNNTrain
