import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorNormalCoordinateAtlasSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorEigenfamilySmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentScoreFamilyComparison
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateVolumePartition
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedActualScoreSharedEnergyUpperBound
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionNormalGram
import MMNNTrain.Initialization.Trajectory.InitializationSelectedScoreEnergyAntiConcentration
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialScoreComparisonErrorEnvelope

/-!
The adaptive normal-coordinate small-ball bound for the actual hidden score.

The coordinate tuple is chosen only from the exposed outer environment and is
then held fixed on its disjoint stratum.  This transfers the weighted frozen
candidate atlas bound through the deterministic Taylor comparison without a
union bound over coordinate tuples.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The usual selected-coordinate covectors agree with the standard basis
covectors used by the normal-coordinate atlas. -/
theorem initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple
    (r : ℕ) (a : Fin 5 → Fin r) :
    initializationCoordinateCovectorFamily a = outerWeightNormalCoordinateTuple r a := by
  funext i j
  by_cases h : j = a i
  · subst j
    simp [initializationCoordinateCovectorFamily, outerWeightNormalCoordinateTuple]
  · simp [initializationCoordinateCovectorFamily, outerWeightNormalCoordinateTuple, h]

/-- The actual five-score box associated with the fixed normal-coordinate
tuple on the stratum containing the exposed environment. -/
def initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (t : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
        ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift n r M k →
      ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i| ≤ t}

/-- The corresponding actual-score box for the determinant-volume atlas.
Unlike the mass atlas, each selected stratum carries a quantitative lower
bound on the full normal-coordinate Gram determinant. -/
def initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (t : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
        ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
          n r M (1 / 32) k →
      ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i| ≤ t}

/-- A volume stratum restricted to the measurable determinant/trace chart
for its corresponding conditional covariance matrix. -/
def initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r))
    (d T : ℝ) : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
      n r M (1 / 32) k ∩
    initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent n r M target v
      (outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) d T

/-- The localized covariance charts are measurable and remain in their
assigned disjoint normal-volume strata. -/
theorem measurableSet_initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r))
    (d T : ℝ) :
    MeasurableSet (initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M target v k d T) := by
  unfold initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
  exact MeasurableSet.inter
    (measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
      n r M (1 / 32) k)
    (measurableSet_initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
      n r M v htarget hvmeas
      (outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) d T)

theorem initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart_subset
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r))
    (d T : ℝ) :
    initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M target v k d T ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M (1 / 32) k :=
  fun _ h ↦ h.1

theorem pairwiseDisjoint_initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (d T : ℝ) :
    Pairwise (fun k l ↦ Disjoint
      (initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
        n r M target v k d T)
      (initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
        n r M target v l d T)) := by
  intro k l hkl
  apply Disjoint.mono
    (initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart_subset
      n r M target v k d T)
    (initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart_subset
      n r M target v l d T)
  exact pairwiseDisjoint_normalVolumeFiniteStratumLift n r M (1 / 32) hkl

theorem hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_normalVolumeCovarianceChart
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r))
    {sigma d T : ℝ} (hT : 0 < T) (hsigmaSq : sigma ^ 2 ≤ d / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn n r M target v
      htarget hvmeas
      (outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
      sigma (initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
        n r M target v k d T) := by
  apply hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_det_trace_margin
    n r M v htarget hvmeas
    (outerWeightNormalCoordinateTuple r
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
    (initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M target v k d T)
  · intro ep hep
    exact hep.2.1
  · intro ep hep
    exact hep.2.2
  · exact hT
  · exact hsigmaSq

/-- A pathwise shared-energy band selects one normal-volume chart for a fixed
compactified endpoint, with both a covariance determinant floor and a trace
ceiling. The two scalar estimates are reused directly. -/
theorem exists_initializationFrozenCandidateNormalVolumeCovarianceChart_of_sharedEnergyBounds
    {n r M : ℕ} (hn : n ≠ 0) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial) (p : CompactifiedChordEndpoint)
    (z : InitializationCoordinate n r → ℝ)
    {lambda amplitudeCap residualCap : ℝ} (hlambda : 0 ≤ lambda)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (henergy : ∀ q : CompactifiedChordEndpoint,
      lambda ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 q.1.1 q.1.2)
        (adaptiveCompactifiedCandidateExposedPair n r M z))
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hamplitude : ∀ k, |EuclideanSpace.equiv (Fin n) ℝ
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k| ≤ amplitudeCap)
    (hresidual : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap) :
    ∃ k,
      adaptiveCompactifiedCandidateExposedPair n r M z ∈
        initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart n r M
          target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2) k
          (((outerWeightVariance r : ℝ) * lambda) ^ 5 * (1 / 32 : ℝ))
          (1 + 5 * (outerWeightVariance r : ℝ) * (amplitudeCap ^ 2 * residualCap ^ 2)) ∧
      ((outerWeightVariance r : ℝ) * lambda) ^ 5 * (1 / 32 : ℝ) ≤
        (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
          (adaptiveCompactifiedCandidateExposedPair n r M z)).det ∧
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
        (adaptiveCompactifiedCandidateExposedPair n r M z)).trace ≤
          1 + 5 * (outerWeightVariance r : ℝ) * (amplitudeCap ^ 2 * residualCap ^ 2) := by
  let ep := adaptiveCompactifiedCandidateExposedPair n r M z
  let d := ((outerWeightVariance r : ℝ) * lambda) ^ 5 * (1 / 32 : ℝ)
  let T := 1 + 5 * (outerWeightVariance r : ℝ) * (amplitudeCap ^ 2 * residualCap ^ 2)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1
    (univ_subset_iUnion_normalVolumeFiniteStratumLift_one_div_32 n r M hrank
      (Set.mem_univ ep))
  have hvolume : ep.1 ∈
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
        n r M (1 / 32) k := by
    change ep.1 ∈
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
        n r M (1 / 32) k at hk
    exact hk
  have hunit : ∀ i, ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      (outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) i)‖ ^ 2 = 1 := by
    intro i
    have hcovector :=
      congrFun (initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) i
    rw [← hcovector]
    exact norm_sq_initializationCoordinateCovectorFamily _ i
  have hvolumeChart :=
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum_subset_volumeChart
      n r M (1 / 32) k hvolume
  have hnormal : (1 / 32 : ℝ) ≤
      (Matrix.gram ℝ
        (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) ep)).det := by
    rw [← outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram_eq_candidateNormalGram
      n r M ep.1 ep.2
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)]
    exact hvolumeChart
  have hdetBase := envFrozenCandidateCovariance_det_lower_of_commonEnergy
    n r M target.eval
    (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
    (outerWeightNormalCoordinateTuple r
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
    (by intro e i j; rfl) ep (gamma := 1 / 32) hnormal
  have hdet :
      ((outerWeightVariance r : ℝ) * lambda) ^ 5 * (1 / 32 : ℝ) ≤
        (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
          ep).det := by
    have hbase :
        (outerWeightVariance r : ℝ) * lambda ≤
          (outerWeightVariance r : ℝ) *
            initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
              target.eval
              (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
              ep :=
      mul_le_mul_of_nonneg_left (henergy p) (by positivity)
    calc
      _ ≤ ((outerWeightVariance r : ℝ) *
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
          ep) ^ 5 * (1 / 32 : ℝ) := by
        gcongr
      _ ≤ _ := hdetBase
  have hupper := initializationCommonSectionEnergy_compactifiedChord_le_of_shared_caps
    hn z target hamplitudeCap hfrequency hamplitude hresidual
  have htrace :
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) ep).trace ≤ T := by
    have htrace' := envFrozenCandidateCovariance_trace_le_five_mul_commonEnergy_of_unit_covectors
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
      (outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
      (by intro e i j; rfl) ep hunit
    calc
      _ ≤ 5 * (outerWeightVariance r : ℝ) *
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2) ep :=
        htrace'
      _ ≤ 5 * (outerWeightVariance r : ℝ) * (amplitudeCap ^ 2 * residualCap ^ 2) :=
        mul_le_mul_of_nonneg_left (hupper p) (by positivity)
      _ ≤ T := by dsimp only [T]; linarith
  refine ⟨k, ?_, ?_⟩
  · change ep ∈ _
    refine ⟨hk, ?_⟩
    exact ⟨by simpa only [d, ep] using hdet,
      by simpa only [T, ep] using htrace⟩
  · constructor
    · simpa only [d, ep] using hdet
    · simpa only [T, ep] using htrace

/-- The disjoint normal-coordinate candidate atlas transfers to the literal
actual hidden score.  The only added charge is the factorial comparison-good
event complement; the coordinate atlas remains weighted and hence has no
`r^5` factor. -/
theorem measure_envActual_normalCoordinateAtlasBox_le_of_coeff_det_trace
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    (hrank : 2 * (M + 3) < r) {sigma d D T t : ℝ}
    (hd : 0 ≤ d)
    (hdet : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k →
      d ≤ (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).det)
    (htrace : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k →
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).trace ≤
        D)
    (hD : 0 < D)
    (henergy : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k → ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ q, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i q ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) i)‖ ^ 2 ≤
          T / 5)
    (hT : 0 < T)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (d / D ^ 4) * (1 / 2 : ℝ)) ^ 5 / T ^ 4)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
        n r M target v t) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H R V)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V
  let actual := initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
    n r M target v t
  let candidate :=
    initializationEnvironmentDependentFrozenCandidateNormalCoordinateAtlasSmallBoxEvent
      n r M target v (t + ε)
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
      intro k hk i
      let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
      let actualScore :=
        initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i
      let candidateScore :=
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v (outerWeightNormalCoordinateTuple r a) z i
      calc
        |candidateScore| = |actualScore - (actualScore - candidateScore)| := by ring
        _ ≤ |actualScore - 0| + |0 - (actualScore - candidateScore)| :=
          abs_sub_le _ _ _
        _ = |actualScore| + |actualScore - candidateScore| := by
          rw [sub_zero, zero_sub, abs_neg]
        _ ≤ t + ε :=
          add_le_add (by simpa only [a, actualScore] using hz k hk i)
            (by simpa only [a, actualScore, candidateScore] using hperturb z hzgood k i)
    · exact Or.inl hzgood
  have hcandidate : μ candidate ≤ c := by
    simpa only [μ, candidate, c] using
      (measure_envFrozenCandidate_normalCoordinateAtlasBox_le_of_coeff_det_trace
        n r M v htarget hvcont hvmeas hrank hd hdet htrace hD henergy hT hsigmaSq
        (by simpa only [ε] using hthreshold) hsigma)
  calc
    μ actual ≤ μ goodᶜ + μ candidate :=
      (measure_mono hsubset).trans (measure_union_le _ _)
    _ ≤ μ goodᶜ + c := add_le_add le_rfl hcandidate
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
                n r M A W H R V)))) ^ 5 := by
      rfl

/-- The covariance-chart transfer core, parameterized by its good event and
deterministic score-comparison error. -/
theorem measure_envActual_normalVolumeAtlasBox_le_of_covariance_cover_core
    {n r M : ℕ} {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (good : Set (InitializationCoordinate n r → ℝ)) (ε sigma t0 : ℝ)
    (hperturb : ∀ z ∈ good, ∀ k i,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ ε)
    (E : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r) →
      Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : ∀ k, MeasurableSet (E k))
    (hEsub : ∀ k, E k ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M (1 / 32) k)
    (hEdisjoint : ∀ ⦃k l⦄, k ≠ l → Disjoint (E k) (E l))
    (hcertificate : ∀ k,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target v htarget hvmeas
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
        sigma (E k))
    (bad : Set (InitializationCoordinate n r → ℝ))
    (hchart : ∀ z ∈ good, z ∉ bad → ∃ k,
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E k)
    (ht0 : 0 ≤ t0) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
        n r M target v (t0 - ε)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        goodᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t0))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let badTotal := goodᶜ ∪ bad
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  have hcover :
      initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
          n r M target v (t0 - ε) ⊆
        badTotal ∪ ⋃ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
          ({z | ∀ i,
            |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
              n r M 5 target v
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤
                t0} ∩ X ⁻¹' E k) := by
    intro z hz
    by_cases hg : z ∈ good
    · by_cases hb : z ∈ bad
      · exact Or.inl (Or.inr hb)
      · obtain ⟨k, hk⟩ := hchart z hg hb
        apply Or.inr
        apply Set.mem_iUnion.2
        refine ⟨k, ⟨?_, ?_⟩⟩
        · intro i
          have hstratum := hEsub k hk
          have hactual :
              |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i| ≤
                t0 - ε := by
            have hz' := hz
            change ∀ k', X z ∈
              outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
                n r M (1 / 32) k' → ∀ i,
              |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k') z i| ≤
                t0 - ε at hz'
            exact hz' k (by simpa only [X] using hstratum) i
          let actualScore :=
            initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
              (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i
          let candidateScore :=
            initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
              n r M 5 target v
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i
          calc
            |candidateScore| = |actualScore - (actualScore - candidateScore)| := by ring
            _ ≤ |actualScore| + |actualScore - candidateScore| := by
              calc
                |actualScore - (actualScore - candidateScore)| = |candidateScore| := by
                  congr 1 <;> ring
                _ ≤ |candidateScore - actualScore| + |actualScore| := by
                  simpa using abs_sub_le candidateScore actualScore (0 : ℝ)
                _ = |actualScore - candidateScore| + |actualScore| := by
                  rw [abs_sub_comm]
                _ = |actualScore| + |actualScore - candidateScore| := by
                  rw [add_comm]
            _ ≤ (t0 - ε) + ε := add_le_add hactual (hperturb z hg k i)
            _ = t0 := by ring
        · change X z ∈ E k
          exact hk
    · exact Or.inl (Or.inl (by simpa only [Set.mem_compl_iff] using hg))
  have hbound :=
    measure_le_of_covariance_weighted_disjoint_chart_cover n r M v htarget hvcont hvmeas
      (A := initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
        n r M target v (t0 - ε)) (bad := badTotal) E hE hEdisjoint hcertificate hcover ht0 hsigma
  calc
    μ (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
        n r M target v (t0 - ε)) ≤ μ badTotal +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t0))) ^ 5 := by
      simpa only [μ, badTotal] using hbound
    _ ≤ μ goodᶜ + μ bad +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t0))) ^ 5 := by
      dsimp only [badTotal]
      have hunion : μ (goodᶜ ∪ bad) ≤ μ goodᶜ + μ bad := measure_union_le _ _
      exact add_le_add_left hunion _
    _ = _ := by rfl

/-- The actual-score transfer with covariance charts localized to the good
environment. This is the version used when a determinant margin is available
only outside a scheduled exceptional event, rather than on every point of a
normal-coordinate stratum. -/
theorem measure_envActual_normalVolumeAtlasBox_le_of_covariance_cover
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    {sigma t : ℝ}
    (E : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r) →
      Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : ∀ k, MeasurableSet (E k))
    (hEsub : ∀ k, E k ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M (1 / 32) k)
    (hEdisjoint : ∀ ⦃k l⦄, k ≠ l → Disjoint (E k) (E l))
    (hcertificate : ∀ k,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target v htarget hvmeas
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
        sigma (E k))
    (bad : Set (InitializationCoordinate n r → ℝ))
    (hchart : ∀ z ∈
      initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      z ∉ bad → ∃ k,
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E k)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
        n r M target v (t0 -
          initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t0))) ^ 5 := by
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V
  have hperturb : ∀ z ∈ good, ∀ k i,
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
  have hchart' : ∀ z ∈ good, z ∉ bad → ∃ k,
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E k := by
    intro z hz hb
    exact hchart z (by simpa only [good] using hz) hb
  simpa only [good, ε] using
    measure_envActual_normalVolumeAtlasBox_le_of_covariance_cover_core
      v htarget hvcont hvmeas good ε sigma t0 hperturb E hE hEsub hEdisjoint
      hcertificate bad hchart' ht0 hsigma

/-- The scaled-factorial event version of the localized covariance-chart
transfer. It reuses the weighted atlas proof and keeps the calibrated Taylor
comparison envelope explicit. -/
theorem measure_envActual_normalVolumeAtlasBox_le_of_covariance_cover_scaledFactorial
    {n r : ℕ} (B A W H R V : ℝ) {L : ℝ} (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
      n r B A W H L, ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
      n r B A W H L, ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    (E : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r) →
      Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : ∀ k, MeasurableSet (E k))
    (hEsub : ∀ k, E k ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M (1 / 32) k)
    (hEdisjoint : ∀ ⦃k l⦄, k ≠ l → Disjoint (E k) (E l))
    {sigma : ℝ}
    (hcertificate : ∀ k,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target v htarget hvmeas
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
        sigma (E k))
    (bad : Set (InitializationCoordinate n r → ℝ))
    (hchart : ∀ z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
      n r B A W H L, z ∉ bad → ∃ k,
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E k)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
        n r M target v (t0 -
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H R V)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t0))) ^ 5 := by
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let ε := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H R V
  have hperturb : ∀ z ∈ good, ∀ k i,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ ε := by
    intro z hz k i
    have hz' : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
        n r B A W H L := by simpa only [good] using hz
    simpa only [ε, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      (abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
        B A W H R V hL hcenter hW hR hz' M target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        htarget hvcont (hresidual z hz') (hsection z hz') i).trans
        (fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
          B A W H R V hA hW hH hR hV hL z hz'.1 M)
  have hchart' : ∀ z ∈ good, z ∉ bad → ∃ k,
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E k := by
    intro z hz hb
    exact hchart z (by simpa only [good] using hz) hb
  simpa only [good, ε] using
    measure_envActual_normalVolumeAtlasBox_le_of_covariance_cover_core
      v htarget hvcont hvmeas good ε sigma t0 hperturb E hE hEsub hEdisjoint
      hcertificate bad hchart' ht0 hsigma

/-- Convenience form of the localized actual-score transfer: it suffices to
exhibit one volume stratum with the full covariance determinant and trace
margins at every good sample outside `bad`. -/
theorem measure_envActual_normalVolumeAtlasBox_le_of_detTrace_margin_cover
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    {sigma d T : ℝ} (hT : 0 < T) (hsigmaSq : sigma ^ 2 ≤ d / T ^ 4)
    (bad : Set (InitializationCoordinate n r → ℝ))
    (hchart : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      z ∉ bad → ∃ k,
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ∈
          outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
            n r M (1 / 32) k ∧
        d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)).det ∧
        (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)).trace ≤ T)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
        n r M target v (t0 -
          initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t0))) ^ 5 := by
  let E := fun k ↦
    initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M target v k d T
  have hE : ∀ k, MeasurableSet (E k) := by
    intro k
    exact measurableSet_initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M v htarget hvmeas k d T
  have hEsub : ∀ k, E k ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M (1 / 32) k := by
    intro k
    exact initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart_subset
      n r M target v k d T
  have hEdisjoint : ∀ ⦃k l⦄, k ≠ l → Disjoint (E k) (E l) := by
    intro k l hkl
    exact pairwiseDisjoint_initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M target v d T hkl
  have hcertificate : ∀ k,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn n r M target v
        htarget hvmeas
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
        sigma (E k) := by
    intro k
    exact hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_normalVolumeCovarianceChart
      n r M v htarget hvmeas k hT hsigmaSq
  have hchart' : ∀ z ∈
      initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      z ∉ bad → ∃ k,
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ∈ E k := by
    intro z hz hbad
    obtain ⟨k, hvolume, hdet, htrace⟩ := hchart z hz hbad
    refine ⟨k, ?_⟩
    refine ⟨hvolume, ?_⟩
    exact ⟨hdet, htrace⟩
  exact measure_envActual_normalVolumeAtlasBox_le_of_covariance_cover
    B A W H R V M v htarget hvcont hvmeas hcenter hA hW hH hR hV hresidual hsection
    (t := t0 - initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V)
    E hE hEsub hEdisjoint hcertificate bad hchart' ht0 hsigma

/-- A small ball for the full `r`-coordinate score energy forces the actual
normal-coordinate atlas box, even though its five coordinates vary from one
exposed-environment stratum to another. -/
theorem measure_sum_sq_le_of_envActual_normalCoordinateAtlasBox
    {n r M : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i =
        F z (a i))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
          n r M target v t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ≤ c := by
  apply (measure_mono ?_).trans hbox
  intro z henergy k _ i
  let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
  have hselected := finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le F a ht henergy
  rw [hscore z a i]
  exact hselected i

/-- The determinant-volume version also controls the full score energy: the
finite volume strata cover the conditioning environment and share the same
fixed five-coordinate tuple on each stratum. -/
theorem measure_sum_sq_le_of_envActual_normalVolumeAtlasBox
    {n r M : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i =
        F z (a i))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
          n r M target v t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ≤ c := by
  apply (measure_mono ?_).trans hbox
  intro z henergy k _ i
  let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
  have hselected := finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le F a ht henergy
  rw [hscore z a i]
  exact hselected i

/-- The preceding adaptive detector specializes to the literal diagonal-aware
compactified chord score. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_normalCoordinateAtlas
    {n r M : ℕ} (target : ℝ → ℝ) (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent n r M target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤ c := by
  apply measure_sum_sq_le_of_envActual_normalCoordinateAtlasBox
    target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    (fun z i ↦ initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i)
  · intro z a i
    exact initializationEnvironmentDependentActualScore_eq_compactifiedChordScore target x y a z i
  · exact ht
  · exact hbox

/-- The literal compactified chord score can be discharged through the
determinant-volume atlas, so the same adaptive frame supplies both covariance
nondegeneracy and the final five-row energy detector. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_normalVolumeAtlas
    {n r M : ℕ} (target : ℝ → ℝ) (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent n r M target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤ c := by
  apply measure_sum_sq_le_of_envActual_normalVolumeAtlasBox
    target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    (fun z i ↦ initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i)
  · intro z a i
    exact initializationEnvironmentDependentActualScore_eq_compactifiedChordScore target x y a z i
  · exact ht
  · exact hbox

end

end MMNNTrain
