import MMNNTrain.InitializationFrozenCandidateFiveEventIntersectionSmallBall
import MMNNTrain.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.InitializationCompactifiedFrozenScoreFamilyLipschitz

/-!
# Event-restricted dependent frozen five-score small balls

The source section may read the exposed environment. The conditional
Gaussian box estimate is integrated on a shared measurable event without
charging that event's complement at each chart node.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The environment-dependent compactified frozen candidate inherits the
explicit full-score chart modulus at each raw initialization sample. -/
theorem initializationCompactifiedChordFrozenCandidate_lipschitz_of_caps
    {n r M : ℕ} (hn : 0 < n) {target : ℝ → ℝ} (htarget : Continuous target)
    (uvec : Fin 5 → Fin r → ℝ) (z : InitializationCoordinate n r → ℝ)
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
      target (fun _ ↦ 1) htarget continuous_const‖ ≤ R)
    (hrow : ∀ j : Fin 5,
      (∑ k, |∑ i, uvec j i * initializationOuterWeightMatrix n r z k i|) ≤ U)
    (p q : CompactifiedChordEndpoint) :
    ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
        uvec z -
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 q.1.1 q.1.2)
        uvec z‖ ≤
      (U * (B * R)) * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by
  change ‖(fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (outerWeightMatrixEnvironmentTuple n r z)) (uvec j)) -
      (fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r q.1.1 q.1.2
          (outerWeightMatrixEnvironmentTuple n r z)) (uvec j))‖ ≤ _
  exact norm_sub_frozenHiddenTaylorScoreFamily_compactifiedChord_le hn
    (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
    htarget uvec hfrequency hB hU hamp hresidual hrow p q

/-- An environment-dependent frozen five-score family has its Gaussian box
charge on the selected exposed good event, with no complement term. -/
theorem initializationEnvironmentDependentFrozenCandidate_finFive_inter_event_le
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasEnvironmentDependentFrozenCandidateFiveFactorCertificateOn
      n r M target v u s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ∈ E ∧
        ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target v u z i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
    n r M 5 target v u
  let κ :=
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 v htarget hvmeas u)).snd
  let B : Set (Fin 5 → ℝ) := {x | ∀ i, |x i| ≤ t}
  let c : ℝ≥0∞ := (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    exact initializationEnvironmentDependentFrozenCandidate_hasCondDistrib
      n r M 5 v htarget hvcont hvmeas u
  have hbox : MeasurableSet B := by
    rw [show B = ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
      ext x
      simp only [B, mem_iInter, Set.mem_ofPred_eq]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i))
      measurable_const
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_eq_frozen
      n r M 5 v htarget hvcont hvmeas u e]
    simpa only [B, c] using
      (initializationFrozenHiddenTaylorParametricScoreFamily_finFive_abs_le_of_explicit_factors
        n r M htarget (hvcont e.1) u e hs (hfactor e he).1 (hfactor e he).2)
  have hbound := HasCondDistrib.measure_inter_preimage_le_mul hcond hE hbox hkernel
  change μ {z | X z ∈ E ∧ Y z ∈ B} ≤ c
  calc
    μ {z | X z ∈ E ∧ Y z ∈ B} ≤ c * μ.map X E := hbound
    _ ≤ c * 1 := by
      gcongr
      exact prob_le_one
    _ = c := by simp

/-- At one compactified endpoint, the literal environment-selected section
inherits the event-restricted five-coordinate Gaussian box bound. -/
theorem initializationCompactifiedChordFrozenCandidate_finFive_inter_event_le
    (n r M : ℕ) {target : ℝ → ℝ} (htarget : Continuous target)
    (u : Fin 5 → Fin r → ℝ) (x y : ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasEnvironmentDependentFrozenCandidateFiveFactorCertificateOn
      n r M target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        u s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ∈ E ∧
        ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target
              (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
              u z i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  exact initializationEnvironmentDependentFrozenCandidate_finFive_inter_event_le
    n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      htarget
      (continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      (measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      u E hE hs hfactor

/-- One shared exposed event and event-restricted fifth-power node estimates
give a compactified-chart tail without multiplying the complement by the net size. -/
theorem initializationCompactifiedChordFrozenCandidate_uniformSmallBall_le_of_event
    (n r M : ℕ) {target : ℝ → ℝ} (htarget : Continuous target)
    (uvec : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) (G : Set (InitializationCoordinate n r → ℝ))
    (hG : G ⊆ {z | (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈ E})
    {N : ℕ} (hN : 0 < N) {radius L s : ℝ}
    (hL : 0 ≤ L) (hmesh : L * (4 / (N : ℝ)) ≤ radius / 2) (hs : 0 < s)
    (hfactor : ∀ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      HasEnvironmentDependentFrozenCandidateFiveFactorCertificateOn n r M target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5
          (compactifiedChordEndpointGridPoint hN i).1.1
          (compactifiedChordEndpointGridPoint hN i).1.2) uvec s E)
    (hLip : ∀ z ∈ G, ∀ p q : CompactifiedChordEndpoint,
      ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
          uvec z -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 q.1.1 q.1.2)
          uvec z‖ ≤ L * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
          uvec z‖ ≤ radius} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) *
            ENNReal.ofReal (2 * (3 * radius / 2))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Y : (InitializationCoordinate n r → ℝ) → CompactifiedChordEndpoint → (Fin 5 → ℝ) :=
    fun z p ↦ initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
      n r M 5 target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
        uvec z
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) *
      ENNReal.ofReal (2 * (3 * radius / 2))) ^ 5
  have hnode (i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N}) :
      μ (G ∩ {z | ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤
        3 * radius / 2}) ≤ c := by
    let p := compactifiedChordEndpointGridPoint hN i
    have hsubset : G ∩ {z | ‖Y z p‖ ≤ 3 * radius / 2} ⊆
        {z | (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) ∈ E ∧ ∀ j, |Y z p j| ≤ 3 * radius / 2} := by
      intro z hz
      refine ⟨hG hz.1, ?_⟩
      intro j
      exact (norm_le_pi_norm (Y z p) j).trans hz.2
    calc
      μ (G ∩ {z | ‖Y z p‖ ≤ 3 * radius / 2}) ≤
          μ {z | (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst) ∈ E ∧ ∀ j, |Y z p j| ≤ 3 * radius / 2} :=
        measure_mono hsubset
      _ ≤ c := by
        exact initializationCompactifiedChordFrozenCandidate_finFive_inter_event_le
          n r M htarget uvec p.1.1 p.1.2 E hE hs (hfactor i)
  exact measure_compactifiedChordEndpointSmallBall_le_of_inter_lipschitz_grid
    μ hN Y G hL hmesh hLip c hnode

/-- The chart-net bound with its Lipschitz premise discharged by concrete
frequency, amplitude, residual-norm, and outer-row caps on the shared event. -/
theorem initializationCompactifiedChordFrozenCandidate_uniformSmallBall_le_of_caps
    {n r M : ℕ} (hn : 0 < n) {target : ℝ → ℝ} (htarget : Continuous target)
    (uvec : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) (G : Set (InitializationCoordinate n r → ℝ))
    (hG : G ⊆ {z | (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈ E})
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
        target (fun _ ↦ 1) htarget continuous_const‖ ≤ R ∧
      (∀ j : Fin 5,
        (∑ k, |∑ i, uvec j i * initializationOuterWeightMatrix n r z k i|) ≤ U))
    {N : ℕ} (hN : 0 < N) {radius s : ℝ}
    (hmesh : (U * (B * R)) * (4 / (N : ℝ)) ≤ radius / 2) (hs : 0 < s)
    (hfactor : ∀ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      HasEnvironmentDependentFrozenCandidateFiveFactorCertificateOn n r M target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5
          (compactifiedChordEndpointGridPoint hN i).1.1
          (compactifiedChordEndpointGridPoint hN i).1.2) uvec s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
          uvec z‖ ≤ radius} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) *
            ENNReal.ofReal (2 * (3 * radius / 2))) ^ 5 := by
  apply initializationCompactifiedChordFrozenCandidate_uniformSmallBall_le_of_event
    n r M htarget uvec E hE G hG hN (by positivity : 0 ≤ U * (B * R))
      hmesh hs hfactor
  intro z hz p q
  rcases hcaps z hz with ⟨hfreq, hamp, hres, hrow⟩
  exact initializationCompactifiedChordFrozenCandidate_lipschitz_of_caps hn htarget
    uvec z hfreq hB hU hamp hres hrow p q

#print axioms initializationEnvironmentDependentFrozenCandidate_finFive_inter_event_le
#print axioms initializationCompactifiedChordFrozenCandidate_lipschitz_of_caps
#print axioms initializationCompactifiedChordFrozenCandidate_finFive_inter_event_le
#print axioms initializationCompactifiedChordFrozenCandidate_uniformSmallBall_le_of_event
#print axioms initializationCompactifiedChordFrozenCandidate_uniformSmallBall_le_of_caps

end

end MMNNTrain
