import
  MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionVolumeAtlasSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentActualNormalCoordinateAtlasSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialScoreComparisonErrorEnvelope
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialCauchyHiddenGoodEventFailure

/-!
Transfer of the common-section normal-volume atlas to the actual hidden score.

The frozen candidate is controlled on a scalar-energy good event and a
disjoint `1 / 32` normal-volume atlas.  The deterministic factorial Taylor
comparison transfers that adaptive box to the literal score, retaining only
the factorial-good-event complement.  The selected-row detector then bounds
the full hidden-score energy small ball on the same scalar-energy event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The actual adaptive five-score box on the common coefficient-energy good
event and the disjoint `1 / 32` normal-volume atlas. -/
def initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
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
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i| ≤ t}

/-- The common-section candidate atlas transfers to the actual adaptive box.
The scalar good event is retained in the event itself, so its complement is
not charged here; a later analytic tail supplies precisely that one charge. -/
theorem measure_envActual_commonSectionVolumeAtlasBox_le_of_energy_bounds
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hsections : ∀ e i j, v e i = v e j)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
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
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target v G t) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H R V)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V
  let actual := initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
    n r M target v G t
  let candidate :=
    initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
      n r M target v G (t + ε)
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5
  have hperturb : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r), ∀ i,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ ε := by
    intro z hz k i
    have hz' : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H := by
      simpa only [good] using hz
    simpa only [ε, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      (abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_candidate_le
        B A W H R V hcenter hW hR hz' M target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        htarget hvcont (hresidual z hz') (hsection z hz') i).trans
        (fullEntryEvent_initializationFullEntryHiddenTaylorScoreComparisonError_le
          B A W H R V hA hW hH hR hV z hz'.1 M)
  have hsubset : actual ⊆ goodᶜ ∪ candidate := by
    intro z hz
    by_cases hzgood : z ∈ good
    · apply Or.inr
      refine ⟨hz.1, ?_⟩
      intro k hk i
      let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
      let actualScore :=
        initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i
      let candidateScore :=
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v (outerWeightNormalCoordinateTuple r a) z i
      calc
        |candidateScore| = |actualScore - (actualScore - candidateScore)| := by
          congr 1
          ring
        _ ≤ |actualScore| + |actualScore - candidateScore| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le actualScore 0 (actualScore - candidateScore))
        _ ≤ t + ε :=
          add_le_add (by simpa only [a, actualScore] using hz.2 k hk i)
            (by simpa only [a, actualScore, candidateScore] using hperturb z hzgood k i)
    · exact Or.inl hzgood
  have hcandidate : μ candidate ≤ c := by
    simpa only [μ, candidate, c] using
      (measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_bounds
        n r M v htarget hvcont hvmeas hsections hrank G hG henergyFloor hlower hupper hT
        hsigmaSq hthreshold hsigma)
  calc
    μ actual ≤ μ goodᶜ + μ candidate :=
      (measure_mono hsubset).trans (measure_union_le _ _)
    _ ≤ μ goodᶜ + c := add_le_add_right hcandidate _
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
                n r M A W H R V)))) ^ 5 := by
      rfl

/-- The common-energy atlas only needs a good event and a uniform
coordinatewise exact-to-candidate error; the good-event construction is
independent of the Gaussian normal-volume estimate. -/
theorem measure_envActual_commonSectionVolumeAtlasBox_le_of_perturbation
    {n r M : ℕ} {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hsections : ∀ e i j, v e i = v e j)
    (hrank : 2 * (M + 3) < r)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G)
    (good : Set (InitializationCoordinate n r → ℝ)) {epsilon : ℝ}
    (hperturb : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r), ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
          initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target v
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤
          epsilon)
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
    (hthreshold : 0 ≤ t + epsilon) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target v G t) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        goodᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let actual := initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
    n r M target v G t
  let candidate :=
    initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
      n r M target v G (t + epsilon)
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5
  have hsubset : actual ⊆ goodᶜ ∪ candidate := by
    intro z hz
    by_cases hzgood : z ∈ good
    · apply Or.inr
      refine ⟨hz.1, ?_⟩
      intro k hk i
      let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
      let actualScore :=
        initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i
      let candidateScore :=
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v (outerWeightNormalCoordinateTuple r a) z i
      calc
        |candidateScore| = |actualScore - (actualScore - candidateScore)| := by
          congr 1
          ring
        _ ≤ |actualScore| + |actualScore - candidateScore| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le actualScore 0 (actualScore - candidateScore))
        _ ≤ t + epsilon :=
          add_le_add (by simpa only [a, actualScore] using hz.2 k hk i)
            (by simpa only [a, actualScore, candidateScore] using hperturb z hzgood k i)
    · exact Or.inl hzgood
  have hcandidate : μ candidate ≤ c := by
    simpa only [μ, candidate, c] using
      (measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_bounds
        n r M v htarget hvcont hvmeas hsections hrank G hG henergyFloor hlower hupper hT
        hsigmaSq hthreshold hsigma)
  exact (measure_mono hsubset).trans
    ((measure_union_le _ _).trans (add_le_add_right hcandidate _))

#print axioms measure_envActual_commonSectionVolumeAtlasBox_le_of_perturbation

/-- Keeping the common Taylor-good event inside the atlas box removes its
complement from the per-endpoint Gaussian charge. This is the form needed
before taking a union over an endpoint net. -/
theorem measure_envActual_commonSectionVolumeAtlasBox_inter_good_le_of_perturbation
    {n r M : ℕ} {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hsections : ∀ e i j, v e i = v e j)
    (hrank : 2 * (M + 3) < r)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hG : MeasurableSet G)
    (good : Set (InitializationCoordinate n r → ℝ)) {epsilon : ℝ}
    (hperturb : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r), ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
          initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target v
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤
          epsilon)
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
    (hthreshold : 0 ≤ t + epsilon) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target v G t ∩ good) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5 := by
  let candidate :=
    initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
      n r M target v G (t + epsilon)
  have hsubset :
      initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target v G t ∩ good ⊆ candidate := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    intro k hk i
    let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
    let actualScore := initializationEnvironmentDependentActualHiddenKickScoreFamily
      n r 5 target v a z i
    let candidateScore :=
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (outerWeightNormalCoordinateTuple r a) z i
    calc
      |candidateScore| = |actualScore - (actualScore - candidateScore)| := by
        congr 1
        ring
      _ ≤ |actualScore| + |actualScore - candidateScore| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le actualScore 0 (actualScore - candidateScore))
      _ ≤ t + epsilon :=
        add_le_add (by simpa only [a, actualScore] using hz.1.2 k hk i)
          (by simpa only [a, actualScore, candidateScore] using hperturb z hz.2 k i)
  exact (measure_mono hsubset).trans
    (measure_envFrozenCandidate_commonSectionVolumeAtlasBox_le_of_energy_bounds
      n r M v htarget hvcont hvmeas hsections hrank G hG henergyFloor hlower hupper hT
      hsigmaSq hthreshold hsigma)

#print axioms measure_envActual_commonSectionVolumeAtlasBox_inter_good_le_of_perturbation

/-- The calibrated factorial good event feeds the same common-energy atlas,
with its rescaled Taylor error and an explicit good-event complement. -/
theorem measure_envActual_commonSectionVolumeAtlasBox_le_of_energy_bounds_scaledFactorial
    {n r : ℕ} (B A W H R V : ℝ) {L : ℝ} (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hsections : ∀ e i j, v e i = v e j)
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual :
      ∀ z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L,
        ∀ y ∈ Icc (-1 : ℝ) 1,
          |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection :
      ∀ z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L,
        ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
          |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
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
    (hthreshold : 0 ≤
      t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A L W H R V)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target v G t) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H R V)))) ^ 5 := by
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let epsilon := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H R V
  have hperturb : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r), ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
          initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target v
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤
          epsilon := by
    intro z hz k i
    have hz' : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
        n r B A W H L := by simpa only [good] using hz
    simpa only [epsilon, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      (abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
        B A W H R V hL hcenter hW hR hz' M target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        htarget hvcont (hresidual z hz') (hsection z hz') i).trans
        (fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
          B A W H R V hA hW hH hR hV hL z hz'.1 M)
  exact measure_envActual_commonSectionVolumeAtlasBox_le_of_perturbation
    v htarget hvcont hvmeas hsections hrank G hG good hperturb
      henergyFloor hlower hupper hT hsigmaSq hthreshold hsigma

#print axioms measure_envActual_commonSectionVolumeAtlasBox_le_of_energy_bounds_scaledFactorial

/-- Calibrating the scaled factorial event replaces its whole complement by
the finite full-entry Gaussian budget and one allocated tail tolerance. -/
theorem measure_le_of_scaledFactorialGoodComplement_calibrated
    (n r : ℕ) (B A W H : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) {delta : ℝ}
    (hdelta : 0 < delta) (hsmall : delta ≤ 20 * (r : ℝ))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (S : Set (InitializationCoordinate n r → ℝ)) {c : ℝ≥0∞}
    (hS : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) S ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H
            (factorialCauchyAllOrderCalibrationAmplitude r delta))ᶜ + c) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) S ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) + c := by
  exact hS.trans (by
    simpa only [add_comm] using add_le_add_right
      (initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
        n r B A W H hn hr hdelta hsmall hB hA hW hH) c)

#print axioms measure_le_of_scaledFactorialGoodComplement_calibrated


/-- A full row-energy small ball forces the actual common-section atlas box
whenever the exposed conditioning pair lies in the scalar-energy good event. -/
theorem measure_sum_sq_inter_preimage_commonEnergyEvent_le_of_envActual_volumeAtlasBox
    {n r M : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i =
        F z (a i))
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
          n r M target v G t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G) ≤ c := by
  apply (measure_mono ?_).trans hbox
  intro z hz
  refine ⟨hz.2, ?_⟩
  intro k _ i
  let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
  have hselected := finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le F a ht hz.1
  rw [hscore z a i]
  exact hselected i

/-- The selected-row detector also preserves an arbitrary shared good event.
Combined with the restricted perturbation atlas, this leaves only the
fifth-power Gaussian term inside an endpoint union. -/
theorem measure_sum_sq_inter_energyEvent_inter_good_le_of_envActual_volumeAtlasBox
    {n r M : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i =
        F z (a i))
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (good : Set (InitializationCoordinate n r → ℝ))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
          n r M target v G t ∩ good) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G ∩ good) ≤ c := by
  apply (measure_mono ?_).trans hbox
  intro z hz
  refine ⟨⟨hz.1.2, ?_⟩, hz.2⟩
  intro k _ i
  let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
  have hselected := finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le F a ht hz.1.1
  rw [hscore z a i]
  exact hselected i

#print axioms measure_sum_sq_inter_energyEvent_inter_good_le_of_envActual_volumeAtlasBox

/-- Removing the scalar-energy conditioning event costs exactly its preimage
complement.  This is the sole probabilistic charge still needed from the
common-energy lower-tail argument. -/
theorem measure_sum_sq_le_add_preimage_compl_of_envActual_volumeAtlasBox
    {n r M : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i =
        F z (a i))
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
          n r M target v G t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ + c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let S : Set (InitializationCoordinate n r → ℝ) := {z | ∑ i, (F z i) ^ 2 ≤ t ^ 2}
  let E : Set (InitializationCoordinate n r → ℝ) :=
    (fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)) ⁻¹' G
  have hinter : μ (S ∩ E) ≤ c := by
    simpa only [μ, S, E] using
      (measure_sum_sq_inter_preimage_commonEnergyEvent_le_of_envActual_volumeAtlasBox
        target v F hscore G ht hbox)
  calc
    μ S ≤ μ (Eᶜ ∪ (S ∩ E)) := by
      apply measure_mono
      intro z hz
      by_cases hzE : z ∈ E
      · exact Or.inr ⟨hz, hzE⟩
      · exact Or.inl hzE
    _ ≤ μ Eᶜ + μ (S ∩ E) := measure_union_le _ _
    _ ≤ μ Eᶜ + c := add_le_add_right hinter _

/-- The conditional selected-row detector specializes to the literal
compactified chord score. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_inter_commonEnergyEvent_le
    {n r M : ℕ} (target : ℝ → ℝ) (x y : ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent n r M target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) G t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G) ≤ c := by
  apply measure_sum_sq_inter_preimage_commonEnergyEvent_le_of_envActual_volumeAtlasBox
    target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    (fun z i ↦ initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i)
  · intro z a i
    exact initializationEnvironmentDependentActualScore_eq_compactifiedChordScore target x y a z i
  · exact ht
  · exact hbox

/-- The literal compactified score inherits the shared-good-event detector.
The energy-band and Taylor-good restrictions can therefore be supplied by
one event for all endpoint-grid nodes. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_inter_energyEvent_inter_good_le
    {n r M : ℕ} (target : ℝ → ℝ) (x y : ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (good : Set (InitializationCoordinate n r → ℝ))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
          n r M target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
            n r 5 x y) G t ∩ good) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G ∩ good) ≤ c := by
  apply measure_sum_sq_inter_energyEvent_inter_good_le_of_envActual_volumeAtlasBox
    target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    (fun z i ↦ initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i)
  · intro z a i
    exact initializationEnvironmentDependentActualScore_eq_compactifiedChordScore
      target x y a z i
  · exact ht
  · exact hbox

#print axioms measure_initialHiddenKickCompactifiedChordScore_sum_sq_inter_energyEvent_inter_good_le

/-- The compactified selected-row detector charges the common-energy event
complement once and otherwise uses the adaptive actual atlas. -/
theorem
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_add_preimage_compl_of_volumeAtlas
    {n r M : ℕ} (target : ℝ → ℝ) (x y : ℝ)
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent n r M target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) G t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ + c := by
  apply measure_sum_sq_le_add_preimage_compl_of_envActual_volumeAtlasBox
    target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    (fun z i ↦ initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i)
  · intro z a i
    exact initializationEnvironmentDependentActualScore_eq_compactifiedChordScore target x y a z i
  · exact ht
  · exact hbox

/-- The common-energy band turns the adaptive volume atlas into one explicit
compactified-score lower-tail reduction.  Its first term is exactly the
common-energy-band preimage-complement tail still required from the analytic proof. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    {energyFloor energyCeiling sigma t : ℝ}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹'
          (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            energyFloor energyCeiling))ᶜ +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
            (B + target.coefficientSum) 1)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    n r M target.eval
    (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    energyFloor energyCeiling
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
        (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
          (B + target.coefficientSum) 1)))) ^ 5
  have hsection : ∀ z ∈ good, ∀ j : Fin 5, ∀ u ∈ Icc (-1 : ℝ) 1,
      |outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y
        (outerWeightMatrixEnvironmentTuple n r z) j u| ≤ 1 := by
    intro z hz j u _
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1
    simp only [outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1
      (Nat.pos_of_ne_zero hn) hfrequency x y u
  have hG : MeasurableSet G := by
    dsimp only [G]
    exact measurableSet_initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
      energyFloor energyCeiling
  have hbox : μ
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) G t) ≤
      μ goodᶜ + c := by
    simpa only [μ, good, c] using
      (measure_envActual_commonSectionVolumeAtlasBox_le_of_energy_bounds
        B A W H (B + target.coefficientSum) 1 M
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        target.continuous_eval
        (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y e j)
        (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y j)
        (by intro e i j; rfl)
        hcenter hA hW hH (add_nonneg hB target.coefficientSum_nonneg) (by norm_num)
        (fun z hz u _ ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hz.1 target.eval
            (fun s ↦ by
              simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
                target.norm_eval_le_coefficient_sum s) u)
        hsection hrank G hG henergyFloor
        (fun ep hep ↦ commonSectionEnergyFloor_of_mem_energyBand
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          energyFloor energyCeiling ep hep)
        (fun ep hep ↦ commonSectionEnergyCeiling_of_mem_energyBand
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          energyFloor energyCeiling ep hep)
        hT hsigmaSq hthreshold hsigma)
  have hdetector : μ
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      μ ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹' G)ᶜ + (μ goodᶜ + c) := by
    simpa only [μ, good] using
      (measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_add_preimage_compl_of_volumeAtlas
        target.eval x y G ht hbox)
  have hgood : μ goodᶜ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
      (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) := by
    simpa only [μ, good] using
      (initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
        n r B A W H hn hB hA hW hH)
  calc
    μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
        μ ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ + (μ goodᶜ + c) := hdetector
    _ ≤ μ ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) + c) :=
      calc
        μ ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ + (μ goodᶜ + c) =
            μ goodᶜ + (μ ((fun z ↦
              (outerWeightMatrixEnvironmentTuple n r z,
                (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                  n r M z).fst)) ⁻¹' G)ᶜ + c) := by ac_rfl
        _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
            (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
            (μ ((fun z ↦
              (outerWeightMatrixEnvironmentTuple n r z,
                (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                  n r M z).fst)) ⁻¹' G)ᶜ + c) := by
          exact add_le_add_left hgood _
        _ = μ ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ +
            (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
              (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) + c) := by
          ac_rfl
    _ = μ ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) + c := by
      rw [add_assoc]
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) ⁻¹'
            (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
              n r M target.eval
              (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
              energyFloor energyCeiling))ᶜ +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
      rfl

/-- The scaled factorial event gives a rank-calibrated common-energy atlas
bound for the literal compactified chord score.  The energy-band complement
remains a separate charge. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_scaled
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    {delta energyFloor energyCeiling sigma t : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta)
    (hsmall : delta ≤ 20 * (r : ℝ))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹'
          (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            energyFloor energyCeiling))ᶜ +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    n r M target.eval
    (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    energyFloor energyCeiling
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
        (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M A L W H (B + target.coefficientSum) 1)))) ^ 5
  have hL : 1 ≤ L := one_le_factorialCauchyAllOrderCalibrationAmplitude hr hdelta hsmall
  have hsection : ∀ z ∈ good, ∀ j : Fin 5, ∀ u ∈ Icc (-1 : ℝ) 1,
      |outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y
        (outerWeightMatrixEnvironmentTuple n r z) j u| ≤ 1 := by
    intro z hz j u _
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1
    simp only [outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1
      (Nat.pos_of_ne_zero hn) hfrequency x y u
  have hG : MeasurableSet G := by
    dsimp only [G]
    exact measurableSet_initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
      energyFloor energyCeiling
  have hbox : μ
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) G t) ≤
      μ goodᶜ + c := by
    simpa only [μ, good, L, c] using
      (measure_envActual_commonSectionVolumeAtlasBox_le_of_energy_bounds_scaledFactorial
        B A W H (B + target.coefficientSum) 1 M
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        target.continuous_eval
        (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y e j)
        (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y j)
        (by intro e i j; rfl)
        hL hcenter hA hW hH (add_nonneg hB target.coefficientSum_nonneg) (by norm_num)
        (fun z hz u _ ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hz.1 target.eval
            (fun s ↦ by
              simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
                target.norm_eval_le_coefficient_sum s) u)
        hsection hrank G hG henergyFloor
        (fun ep hep ↦ commonSectionEnergyFloor_of_mem_energyBand
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          energyFloor energyCeiling ep hep)
        (fun ep hep ↦ commonSectionEnergyCeiling_of_mem_energyBand
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          energyFloor energyCeiling ep hep)
        hT hsigmaSq hthreshold hsigma)
  have hdetector : μ
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      μ ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹' G)ᶜ + (μ goodᶜ + c) := by
    simpa only [μ, good] using
      (measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_add_preimage_compl_of_volumeAtlas
        target.eval x y G ht hbox)
  have hgood : μ goodᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) := by
    simpa only [μ, good, L] using
      (initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
        n r B A W H hn hr hdelta hsmall hB hA hW hH)
  calc
    μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      μ ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹' G)ᶜ + (μ goodᶜ + c) := hdetector
    _ ≤ μ ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹' G)ᶜ +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) + c) := by
      gcongr
    _ = _ := by simp only [μ, G, c, L, add_assoc]

#print axioms measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_scaled

end

end MMNNTrain
