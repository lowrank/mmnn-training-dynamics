import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorWeightedSmallBall
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateChartStratumSchurMargin

/-!
The economical adaptive normal-coordinate small-ball route.

Each exposed environment belongs to one disjoint finite coordinate stratum.
The candidate uses that stratum's fixed five coordinate covectors.  The
chart-mass weighted small-ball bound then sums without an `r^5` loss.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The conditioning pair exposed at an initialized sample: its environment
selects the normal-coordinate stratum, while its projection pair is held fixed
on that stratum. -/
def adaptiveCompactifiedCandidateExposedPair (n r M : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
  (outerWeightMatrixEnvironmentTuple n r z,
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).fst)

/-- The frozen five-score box associated with the fixed normal-coordinate
tuple selected by the stratum containing the exposed environment. -/
def initializationEnvironmentDependentFrozenCandidateNormalCoordinateAtlasSmallBoxEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (t : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
        ∈
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift n r M k →
      ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ t}

/-- Coefficient determinant/trace data on every disjoint normal-coordinate
stratum gives one adaptive frozen five-score small-ball charge.  The charge
does not grow with the number of coordinate tuples. -/
theorem measure_envFrozenCandidate_normalCoordinateAtlasBox_le_of_coeff_det_trace
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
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
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentFrozenCandidateNormalCoordinateAtlasSmallBoxEvent
        n r M target v t) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let I := Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
  let E : I → Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift n r M
  let u : I → Fin 5 → Fin r → ℝ := fun k ↦
    outerWeightNormalCoordinateTuple r
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
  let S : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦ X ⁻¹' E k
  let L : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦
    {z | ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (u k) z i| ≤ t} ∩ S k
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5
  let A := initializationEnvironmentDependentFrozenCandidateNormalCoordinateAtlasSmallBoxEvent
    n r M target v t
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hE : ∀ k : I, MeasurableSet (E k) := by
    intro k
    exact
      measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
      n r M k
  have hS : ∀ k : I, MeasurableSet (S k) := by
    intro k
    exact (hE k).preimage hX
  have hEdisjoint : ∀ ⦃k l : I⦄, k ≠ l → Disjoint (E k) (E l) := by
    intro k l hkl
    apply Disjoint.preimage Prod.fst
    exact
      pairwiseDisjoint_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum
        n r M hkl
  have hSdisjoint : ∀ ⦃k l : I⦄, k ≠ l → Disjoint (S k) (S l) := by
    intro k l hkl
    exact Disjoint.preimage X (hEdisjoint hkl)
  have hcertificate : ∀ k : I,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target v htarget hvmeas (u k) sigma (E k) := by
    intro k
    have hcertificate' := hasEnvFrozenCandidateCert_normalChartStratum_of_coeff_det_trace
      n r M k.1 v htarget hvmeas k.2 hd
      (fun ep hep ↦ hdet k ep (by simpa only [E,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift] using hep))
      (fun ep hep ↦ htrace k ep (by simpa only [E,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift] using hep))
      hD
      (fun ep hep i ↦ henergy k ep (by simpa only [E,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift] using hep) i)
      hT hsigmaSq
    simpa only [u, E,
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift,
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum,
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift] using
      hcertificate'
  have hlocal : ∀ k : I, μ (L k) ≤ c * μ (S k) := by
    intro k
    dsimp only [L, S]
    have hbound :=
      measure_environmentDependentFrozenCandidate_finFive_abs_inter_chart_le_mul_of_covariance
        n r M v htarget hvcont hvmeas (u k) (E k) (hE k) ht hsigma (hcertificate k)
    have hmap :
        (μ.map X) (E k) = μ (X ⁻¹' E k) := by
      exact Measure.map_apply hX (hE k)
    simpa only [μ, X, E, u, c, hmap] using hbound
  have hcover : A ⊆ (∅ : Set (InitializationCoordinate n r → ℝ)) ∪ ⋃ k : I, L k := by
    intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1
      (univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateFiniteStratum
        n r M hrank (Set.mem_univ (X z).1))
    apply Or.inr
    apply Set.mem_iUnion.2
    refine ⟨k, ?_⟩
    have hstratum : X z ∈ E k := by
      change (X z).1 ∈
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum n r M k
      exact hk
    refine ⟨?_, hstratum⟩
    change ∀ k : I, X z ∈ E k → ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (u k) z i| ≤ t at hz
    exact hz k hstratum
  have htail := measure_le_measure_bad_add_uniform_weighted_disjoint_cover
    A (∅ : Set (InitializationCoordinate n r → ℝ)) S L hS hSdisjoint hlocal hcover
  change μ A ≤ c
  simpa only [measure_empty, zero_add] using htail

/-- The same disjoint atlas estimate can use the full conditional covariance
matrix directly. This avoids the coefficient-Gram determinant, which can
vanish for replicated score sections even when the five-dimensional Gaussian
covariance is nondegenerate. -/
theorem measure_envFrozenCandidate_normalCoordinateAtlasBox_le_of_covariance_det_trace
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hrank : 2 * (M + 3) < r) {sigma d T t : ℝ}
    (hdet : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k →
      d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) ep).det)
    (htrace : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k →
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) ep).trace ≤
        T)
    (hT : 0 < T) (hsigmaSq : sigma ^ 2 ≤ d / T ^ 4)
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentFrozenCandidateNormalCoordinateAtlasSmallBoxEvent
        n r M target v t) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let I := Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let E : I → Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift n r M
  let u : I → Fin 5 → Fin r → ℝ := fun k ↦
    outerWeightNormalCoordinateTuple r
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
  let S : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦ X ⁻¹' E k
  let L : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦
    {z | ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (u k) z i| ≤ t} ∩ S k
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5
  let A := initializationEnvironmentDependentFrozenCandidateNormalCoordinateAtlasSmallBoxEvent
    n r M target v t
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hE : ∀ k : I, MeasurableSet (E k) := by
    intro k
    exact
      measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k
  have hS : ∀ k : I, MeasurableSet (S k) := by
    intro k
    exact (hE k).preimage hX
  have hEdisjoint : ∀ ⦃k l : I⦄, k ≠ l → Disjoint (E k) (E l) := by
    intro k l hkl
    apply Disjoint.preimage Prod.fst
    exact
      pairwiseDisjoint_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum
        n r M hkl
  have hSdisjoint : ∀ ⦃k l : I⦄, k ≠ l → Disjoint (S k) (S l) := by
    intro k l hkl
    exact Disjoint.preimage X (hEdisjoint hkl)
  have hcertificate : ∀ k : I,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target v htarget hvmeas (u k) sigma (E k) := by
    intro k
    exact hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_det_trace_margin
      n r M v htarget hvmeas (u k) (E k)
      (fun ep hep ↦ hdet k ep (by simpa only [E] using hep))
      (fun ep hep ↦ htrace k ep (by simpa only [E] using hep)) hT hsigmaSq
  have hlocal : ∀ k : I, μ (L k) ≤ c * μ (S k) := by
    intro k
    dsimp only [L, S]
    have hbound :=
      measure_environmentDependentFrozenCandidate_finFive_abs_inter_chart_le_mul_of_covariance
        n r M v htarget hvcont hvmeas (u k) (E k) (hE k) ht hsigma (hcertificate k)
    have hmap : (μ.map X) (E k) = μ (X ⁻¹' E k) :=
      Measure.map_apply hX (hE k)
    simpa only [μ, X, E, u, c, hmap] using hbound
  have hcover : A ⊆ (∅ : Set (InitializationCoordinate n r → ℝ)) ∪ ⋃ k : I, L k := by
    intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1
      (univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateFiniteStratum
        n r M hrank (Set.mem_univ (X z).1))
    apply Or.inr
    apply Set.mem_iUnion.2
    refine ⟨k, ?_⟩
    have hstratum : X z ∈ E k := by
      change (X z).1 ∈
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum n r M k
      exact hk
    refine ⟨?_, hstratum⟩
    change ∀ k : I, X z ∈ E k → ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (u k) z i| ≤ t at hz
    exact hz k hstratum
  have htail := measure_le_measure_bad_add_uniform_weighted_disjoint_cover
    A (∅ : Set (InitializationCoordinate n r → ℝ)) S L hS hSdisjoint hlocal hcover
  change μ A ≤ c
  simpa only [measure_empty, zero_add] using htail

/-- A localized covariance small-ball estimate for any event covered by
disjoint chartwise candidate boxes. The chart may be restricted to a
measurable good-environment subset; uncovered samples are charged once. -/
theorem measure_le_of_covariance_weighted_disjoint_chart_cover
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    {sigma t : ℝ} (A bad : Set (InitializationCoordinate n r → ℝ))
    (E : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r) →
      Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : ∀ k, MeasurableSet (E k))
    (hEdisjoint : ∀ ⦃k l⦄, k ≠ l → Disjoint (E k) (E l))
    (hcertificate : ∀ k,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target v htarget hvmeas
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
        sigma (E k))
    (hcover : A ⊆ bad ∪ ⋃ k : Fin
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
        ({z | ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target v
            (outerWeightNormalCoordinateTuple r
              (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ t} ∩
          (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' E k))
    (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      A ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let I := Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let u : I → Fin 5 → Fin r → ℝ := fun k ↦
    outerWeightNormalCoordinateTuple r
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
  let S : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦ X ⁻¹' E k
  let L : I → Set (InitializationCoordinate n r → ℝ) := fun k ↦
    {z | ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (u k) z i| ≤ t} ∩ S k
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hS : ∀ k : I, MeasurableSet (S k) := by
    intro k
    exact (hE k).preimage hX
  have hSdisjoint : ∀ ⦃k l : I⦄, k ≠ l → Disjoint (S k) (S l) := by
    intro k l hkl
    exact Disjoint.preimage X (hEdisjoint hkl)
  have hlocal : ∀ k : I, μ (L k) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 * μ (S k) := by
    intro k
    dsimp only [L, S]
    have hbound :=
      measure_environmentDependentFrozenCandidate_finFive_abs_inter_chart_le_mul_of_covariance
        n r M v htarget hvcont hvmeas (u k) (E k) (hE k) ht hsigma (hcertificate k)
    have hmap : (μ.map X) (E k) = μ (X ⁻¹' E k) :=
      Measure.map_apply hX (hE k)
    simpa only [μ, X, u, hmap] using hbound
  have hcover' : A ⊆ bad ∪ ⋃ k : I, L k := by
    simpa only [L, S, X, u, I] using hcover
  have htail := measure_le_measure_bad_add_uniform_weighted_disjoint_cover
    A bad S L hS hSdisjoint hlocal hcover'
  change μ A ≤ μ bad + c
  simpa only [c] using htail

end

end MMNNTrain
