import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorEigenfamilySmallBall

/-!
Weighted conditional small-ball transport for a measurable covariance chart.

Unlike the complement-charge interface, these bounds retain the mass of the
chart.  They are intended for a disjoint finite chart partition, where the
chart masses sum to at most one.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A disjoint chart partition turns a uniform chart-mass weighted fiber
bound into one global charge, with no factor for the number of charts. -/
theorem measure_le_measure_bad_add_uniform_weighted_disjoint_cover
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A bad : Set Ω) (stratum localSet : I → Set Ω)
    (hstratumMeas : ∀ i, MeasurableSet (stratum i))
    (hstratumDisjoint : ∀ ⦃i j : I⦄, i ≠ j → Disjoint (stratum i) (stratum j))
      {c : ℝ≥0∞}
    (hlocal : ∀ i, μ (localSet i) ≤ c * μ (stratum i))
    (hcover : A ⊆ bad ∪ ⋃ i, localSet i) :
    μ A ≤ μ bad + c := by
  calc
    μ A ≤ μ (bad ∪ ⋃ i, localSet i) := measure_mono hcover
    _ ≤ μ bad + μ (⋃ i, localSet i) := measure_union_le _ _
    _ ≤ μ bad + ∑' i, μ (localSet i) :=
      add_le_add_right (measure_iUnion_le _) _
    _ ≤ μ bad + ∑' i, c * μ (stratum i) :=
      add_le_add_right (ENNReal.tsum_le_tsum hlocal) _
    _ = μ bad + c * ∑' i, μ (stratum i) := by
      rw [ENNReal.tsum_mul_left]
    _ = μ bad + c * μ (⋃ i, stratum i) := by
      rw [measure_iUnion hstratumDisjoint hstratumMeas]
    _ ≤ μ bad + c * μ Set.univ := by
      have hμ : μ (⋃ i, stratum i) ≤ μ Set.univ :=
        measure_mono (subset_univ _)
      exact add_le_add_right (mul_le_mul_of_nonneg_left hμ (by exact bot_le)) _
    _ = μ bad + c := by simp

/-- A covariance-certified chart pays its Euclidean Gaussian small-ball
charge times the mass of that chart. -/
theorem
    measure_environmentDependentFrozenCandidateEuclidean_norm_inter_chart_le_mul
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {sigma t : ℝ} (hsigma : 0 < sigma)
    (hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
        n r M target v u z‖ ≤ t} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' E) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 *
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) E := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean n r M target v u
  let κ := initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
    n r M target v htarget hvmeas u
  let B : Set (EuclideanSpace ℝ (Fin 5)) := {x | ‖x‖ ≤ t}
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ :=
    initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_isMarkovKernel
      n r M target v htarget hvmeas u
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initializationEnvironmentDependentFrozenCandidateEuclidean_hasCondDistrib
        n r M v htarget hvcont hvmeas u)
  have hB : MeasurableSet B := by
    exact measurableSet_le continuous_norm.measurable measurable_const
  have hkernel : ∀ ep ∈ E, κ ep B ≤ c := by
    intro ep hep
    obtain ⟨K, b, lambda, hcovariance, hb, heigen, hlower⟩ :=
      hcertificate.covariance_eigenfamily ep hep
    simpa only [κ, B, c, zero_add, id_eq] using
      measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
        (0 : EuclideanSpace ℝ (Fin 5))
        (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_hasGaussianLaw
          n r M v htarget hvmeas u ep)
        K hcovariance b hb lambda heigen hsigma hlower
  change μ (Y ⁻¹' B ∩ X ⁻¹' E) ≤ c * μ.map X E
  have hmeasure := HasCondDistrib.measure_inter_preimage_le_mul hcond hE hB hkernel
  rw [show Y ⁻¹' B ∩ X ⁻¹' E = {ω | X ω ∈ E ∧ Y ω ∈ B} by
    ext z
    simp [and_comm]]
  exact hmeasure

/-- The coordinatewise five-score small box inherits the chart-mass weighted
Euclidean small-ball bound. -/
theorem
    measure_environmentDependentFrozenCandidate_finFive_abs_inter_chart_le_mul_of_covariance
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {sigma t : ℝ} (ht : 0 ≤ t) (hsigma : 0 < sigma)
    (hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' E) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 *
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) E := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean n r M target v u
  have hsubset :
      ({z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ∩ X ⁻¹' E) ⊆
        ({z | ‖Y z‖ ≤ Real.sqrt (5 : ℝ) * t} ∩ X ⁻¹' E) := by
    intro z hz
    refine ⟨?_, hz.2⟩
    exact initializationEnvironmentDependentFrozenCandidateEuclidean_norm_le_sqrt_five_mul_of_abs_le
      n r M target v u z ht hz.1
  calc
    μ ({z | ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v u z i| ≤ t} ∩ X ⁻¹' E) ≤
        μ ({z | ‖Y z‖ ≤ Real.sqrt (5 : ℝ) * t} ∩ X ⁻¹' E) := measure_mono hsubset
    _ ≤ (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 * μ.map X E := by
          simpa only [μ, X, Y] using
            (measure_environmentDependentFrozenCandidateEuclidean_norm_inter_chart_le_mul
              n r M v htarget hvcont hvmeas u E hE hsigma hcertificate
              (t := Real.sqrt (5 : ℝ) * t))

end

end MMNNTrain
