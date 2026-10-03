import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPointNormalScoreVector
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyIntegrable
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialHiddenTaylorCandidateScoreFamilyComparison
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetNodeNormTail
import MMNNTrain.Initialization.Fields.Score.InitializationPointKernelExposedMeasurability
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreNormalBasisConditionalTail

/-!
# Exact point-score transfer to the frozen normal response

On the factorial Taylor-good event, a small decoded point-score vector forces
the normal projection of its frozen Taylor candidate to be small.  The
projection removes the exposed tangential component; its remaining norm is the
one to which the normal-basis conditional Gaussian tail applies.  The Taylor
error is retained explicitly, with the Euclidean `sqrt r` factor.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Finite many target tails under one conditional kernel are integrated over
one shared good environment event.  The environment complement and a separate
outer good-event failure are each paid once; only the conditional tail is
summed over the finite family. -/
theorem measure_biUnion_le_goodFailure_add_environmentFailure_add_fiberCharges
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ]
    (hcond : HasCondDistrib Y X κ P)
    {G : Set 𝓧} (hG : MeasurableSet G)
    {m : ℕ} (T : Fin m → Set 𝓨) (hT : ∀ j, MeasurableSet (T j))
    {c : ℝ≥0∞} (hκ : ∀ x ∈ G, ∀ j, κ x (T j) ≤ c)
    (good : Set Ω) (bad : Fin m → Set Ω)
    (htransfer : ∀ j ω, ω ∈ bad j → ω ∈ goodᶜ ∨ Y ω ∈ T j) :
    P (⋃ j, bad j) ≤ P goodᶜ + P.map X Gᶜ + ∑ j : Fin m, c := by
  let Tall : Set 𝓨 := ⋃ j, T j
  have hTall : MeasurableSet Tall := MeasurableSet.iUnion hT
  have hκall : ∀ x ∈ G, κ x Tall ≤ ∑ j : Fin m, c := by
    intro x hx
    calc
      κ x Tall ≤ ∑ j : Fin m, κ x (T j) := by
        simpa only [Tall] using measure_iUnion_fintype_le (κ x) T
      _ ≤ ∑ j : Fin m, c := by
        apply Finset.sum_le_sum
        intro j hj
        exact hκ x hx j
      _ = ∑ j : Fin m, c := rfl
  have hcover : ∀ ω ∈ good, ω ∈ X ⁻¹' Gᶜ ∨ X ω ∈ G := by
    intro ω hω
    by_cases hX : X ω ∈ G
    · exact Or.inr hX
    · exact Or.inl hX
  have hintegrated :=
    HasCondDistrib.measure_preimage_inter_le_measure_add_of_cover_on
      hcond hG hTall hκall hcover
  have hintegrated' : P (Y ⁻¹' Tall ∩ good) ≤
      P.map X Gᶜ + ∑ j : Fin m, c := by
    simpa only [← Measure.map_apply_of_aemeasurable hcond.aemeasurable_fst hG.compl]
      using hintegrated
  have hsubset : (⋃ j, bad j) ⊆ goodᶜ ∪ (Y ⁻¹' Tall ∩ good) := by
    intro ω hω
    rcases Set.mem_iUnion.mp hω with ⟨j, hj⟩
    by_cases hgood : ω ∈ good
    · right
      refine ⟨Set.mem_iUnion.mpr ⟨j, ?_⟩, hgood⟩
      exact (htransfer j ω hj).resolve_left (by simpa using hgood)
    · exact Or.inl hgood
  calc
    P (⋃ j, bad j) ≤ P (goodᶜ ∪ (Y ⁻¹' Tall ∩ good)) := measure_mono hsubset
    _ ≤ P goodᶜ + P (Y ⁻¹' Tall ∩ good) := measure_union_le _ _
    _ ≤ P goodᶜ + (P.map X Gᶜ + ∑ j : Fin m, c) :=
      add_le_add le_rfl hintegrated'
    _ = P goodᶜ + P.map X Gᶜ + ∑ j : Fin m, c := by rw [add_assoc]

private theorem norm_initializationActualPointScore_sub_taylorCandidate_le_scaledFactorial
    {n r : ℕ} (B A W H R V : ℝ) {L : ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (target : RealTrigPolynomial) (fixed : FixedParameters n r) (x : ℝ)
    (hresidual : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval y| ≤ R)
    (hsection : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |innerKernel fixed x y| ≤ V) :
    ‖initialHiddenKickPointScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) fixed x -
      WithLp.toLp 2 (initializationFullEntryHiddenTaylorKickScoreFamily n r M r target.eval
        (fun _ ↦ innerKernel fixed x) (fun i ↦ i) z)‖ ≤
      Real.sqrt (r : ℝ) * initializationScoreComparisonErrorOfTail
        (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
        (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) := by
  let v : Fin r → ℝ → ℝ := fun _ y ↦ innerKernel fixed x y
  let amp : ℝ := ∑ k, |(decodeInitialization z).2.outputAmplitude k|
  let phaseTail := initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
    n r L W H M
  let ε := initializationScoreComparisonErrorOfTail amp W R V phaseTail
  have hv : ∀ i, Continuous (v i) := by
    intro i
    exact continuous_innerKernel_right fixed x
  have hintegrable :=
    initializationFrozenHiddenTaylorCandidateScoreFamilyComparison_integrable_of_continuous
      z M target.eval v (fun i ↦ i) target.continuous_eval hv
  have hamp : 0 ≤ amp := by
    dsimp only [amp]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have htail : 0 ≤ phaseTail := by
    dsimp only [phaseTail,
      initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail]
    have hL0 : 0 ≤ L := le_trans (by norm_num) hL
    have hcenter0 : 0 ≤ ((n : ℝ) + 1) * H := le_trans (by norm_num) hcenter
    unfold initializationFullEntryHiddenTaylorPhaseTail
    positivity
  have hV : 0 ≤ V := by
    have h := hsection 0 (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    exact le_trans (abs_nonneg _) h
  have hε : 0 ≤ ε := by
    dsimp only [ε, initializationScoreComparisonErrorOfTail]
    exact mul_nonneg hV (add_nonneg
      (mul_nonneg (mul_nonneg hamp htail) (add_nonneg
        (mul_nonneg hamp hW) (mul_nonneg (mul_nonneg hamp hW) htail)))
      (mul_nonneg (add_nonneg hR hamp) (mul_nonneg (mul_nonneg hamp hW) htail)))
  have hfamily :=
    abs_initializationActualHiddenKickScoreFamily_sub_scaledFactorialHiddenTaylorKickScoreFamily_le
      B A W H R V hL hcenter hW hR hz M target.eval v (fun i ↦ i)
      hresidual (fun _ ↦ hsection) hintegrable.1 hintegrable.2
  have hsq :
      ‖initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) fixed x -
        WithLp.toLp 2 (initializationFullEntryHiddenTaylorKickScoreFamily n r M r
          target.eval v (fun i ↦ i) z)‖ ^ 2 ≤ (r : ℝ) * ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i, ‖(initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) fixed x -
        WithLp.toLp 2 (initializationFullEntryHiddenTaylorKickScoreFamily n r M r
          target.eval v (fun i ↦ i) z)) i‖ ^ 2 ≤ ∑ _i : Fin r, ε ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        have hi := hfamily i
        simpa only [initialHiddenKickPointScoreEuclideanVector, PiLp.sub_apply,
          PiLp.toLp_apply, initialHiddenKickPointScore,
          initializationActualHiddenKickScoreFamily,
          initializationFullEntryHiddenTaylorKickScoreFamily, v, amp, phaseTail, ε] using
          pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (r : ℝ) * ε ^ 2 := by simp
  have hright : 0 ≤ Real.sqrt (r : ℝ) * ε :=
    mul_nonneg (Real.sqrt_nonneg _) hε
  change _ ≤ Real.sqrt (r : ℝ) * ε
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  calc
    ‖initialHiddenKickPointScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) fixed x -
      WithLp.toLp 2 (initializationFullEntryHiddenTaylorKickScoreFamily n r M r
        target.eval v (fun i ↦ i) z)‖ ^ 2 ≤ (r : ℝ) * ε ^ 2 := hsq
    _ = (Real.sqrt (r : ℝ) * ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]

/-- If the literal decoded point score is small, then its frozen Taylor
candidate has a small normal projection.  The right side exposes the exact
Taylor comparison budget instead of absorbing it into a new small-ball term.
-/
theorem norm_outerWeightNormalProjection_frozenPointScoreVector_le_of_small_decodedPointScore
    {n r : ℕ} (B A W H R V : ℝ)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) (target : RealTrigPolynomial) (fixed : FixedParameters n r) (x : ℝ)
    (hresidual : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval y| ≤ R)
    (hsection : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |innerKernel fixed x y| ≤ V)
    {t : ℝ}
    (hscore : ‖initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) fixed x‖ ≤ t) :
    ‖outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
        (outerWeightMatrixEnvironmentTuple n r z))
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target.eval (innerKernel fixed x))‖ ≤
      t + Real.sqrt (r : ℝ) *
        initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M := by
  let v : Fin r → ℝ → ℝ := fun _ y ↦ innerKernel fixed x y
  let candidate : OuterWeightRowEuclideanSpace r :=
    WithLp.toLp 2 (initializationFullEntryHiddenTaylorKickScoreFamily n r M r target.eval
      v (fun i ↦ i) z)
  let exact : OuterWeightRowEuclideanSpace r :=
    initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
      target.eval (initializationOutputAmplitudeVector n r z) fixed x
  let frozen : OuterWeightRowEuclideanSpace r :=
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
      target.eval (innerKernel fixed x)
  have hv : ∀ i, Continuous (v i) := by
    intro i
    exact continuous_innerKernel_right fixed x
  have hintegrable :=
    initializationFrozenHiddenTaylorCandidateScoreFamilyComparison_integrable_of_continuous
      z M target.eval v (fun i ↦ i) target.continuous_eval hv
  have hcomparison :=
    norm_initialHiddenKickPointScoreEuclideanVector_sub_fullEntryHiddenTaylorCandidateVector_le
      B A W H R V hcenter hW hR hz M target.eval fixed x hresidual hsection
      hintegrable.1 hintegrable.2
  have hcandidate : candidate = frozen := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    ext i
    simp only [candidate, frozen, v,
      initializationFullEntryHiddenTaylorKickScoreFamily,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector,
      LinearEquiv.apply_symm_apply, frozenHiddenTaylorCoordinateCovector]
    exact initializationFullEntryHiddenTaylorKickScore_eq_frozenHiddenTaylorScore
      z target.eval (innerKernel fixed x) M i
  have hprojection := norm_outerWeightNormalProjection_frozenHiddenTaylorScoreVector_le
    n r M (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
    target.continuous_eval (continuous_innerKernel_right fixed x)
  change ‖outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
        (outerWeightMatrixEnvironmentTuple n r z)) frozen‖ ≤ _
  calc
    ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
          (outerWeightMatrixEnvironmentTuple n r z)) frozen‖ ≤ ‖frozen‖ := hprojection
    _ = ‖candidate‖ := by rw [hcandidate]
    _ ≤ ‖exact‖ + ‖exact - candidate‖ := by
      calc
        ‖candidate‖ = ‖exact + (candidate - exact)‖ := by congr 1 <;> abel
        _ ≤ ‖exact‖ + ‖candidate - exact‖ := norm_add_le _ _
        _ = ‖exact‖ + ‖exact - candidate‖ := by rw [norm_sub_rev]
    _ ≤ t + Real.sqrt (r : ℝ) *
        initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M :=
      add_le_add hscore hcomparison

/-- The same projection transfer using the manuscript's rescaled factorial
Taylor-good event and its calibrated scalar error. -/
theorem norm_outerWeightNormalProjection_frozenPointScoreVector_le_of_small_decodedPointScore_scaledFactorial
    {n r : ℕ} (B A W H R V : ℝ) {L : ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (target : RealTrigPolynomial) (fixed : FixedParameters n r) (x : ℝ)
    (hresidual : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval y| ≤ R)
    (hsection : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |innerKernel fixed x y| ≤ V)
    {t : ℝ}
    (hscore : ‖initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) fixed x‖ ≤ t) :
    ‖outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
        (outerWeightMatrixEnvironmentTuple n r z))
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target.eval (innerKernel fixed x))‖ ≤
      t + Real.sqrt (r : ℝ) * initializationScoreComparisonErrorOfTail
        (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
        (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) := by
  let candidate : OuterWeightRowEuclideanSpace r :=
    WithLp.toLp 2 (initializationFullEntryHiddenTaylorKickScoreFamily n r M r target.eval
      (fun _ ↦ innerKernel fixed x) (fun i ↦ i) z)
  let exact : OuterWeightRowEuclideanSpace r :=
    initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
      target.eval (initializationOutputAmplitudeVector n r z) fixed x
  let frozen : OuterWeightRowEuclideanSpace r :=
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
      target.eval (innerKernel fixed x)
  have hcomparison :=
    norm_initializationActualPointScore_sub_taylorCandidate_le_scaledFactorial
      B A W H R V hL hcenter hW hR hz M target fixed x hresidual hsection
  have hcandidate : candidate = frozen := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    ext i
    simp only [candidate, frozen,
      initializationFullEntryHiddenTaylorKickScoreFamily,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector,
      LinearEquiv.apply_symm_apply, frozenHiddenTaylorCoordinateCovector]
    exact initializationFullEntryHiddenTaylorKickScore_eq_frozenHiddenTaylorScore
      z target.eval (innerKernel fixed x) M i
  have hprojection := norm_outerWeightNormalProjection_frozenHiddenTaylorScoreVector_le
    n r M (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
    target.continuous_eval (continuous_innerKernel_right fixed x)
  change ‖outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
        (outerWeightMatrixEnvironmentTuple n r z)) frozen‖ ≤ _
  calc
    ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
          (outerWeightMatrixEnvironmentTuple n r z)) frozen‖ ≤ ‖frozen‖ := hprojection
    _ = ‖candidate‖ := by rw [hcandidate]
    _ ≤ ‖exact‖ + ‖exact - candidate‖ := by
      calc
        ‖candidate‖ = ‖exact + (candidate - exact)‖ := by congr 1 <;> abel
        _ ≤ ‖exact‖ + ‖candidate - exact‖ := norm_add_le _ _
        _ = ‖exact‖ + ‖exact - candidate‖ := by rw [norm_sub_rev]
    _ ≤ t + Real.sqrt (r : ℝ) *
        initializationScoreComparisonErrorOfTail
          (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
          (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) :=
      add_le_add hscore hcomparison

/-- Coordinate covectors used to expose the complete ambient normal response
in a fixed `Fin r → ℝ` output space. -/
def initializationActualPointKernelCoordinateCovectors (r : ℕ) :
    Fin r → Fin r → ℝ :=
  fun i j ↦ if j = i then 1 else 0

/-- Repeat the point-kernel source section in the fixed-r response family.
This keeps the conditional response target independent of the random
dimension of the hidden-Taylor normal complement. -/
def initializationActualPointKernelFixedRSectionFamily
    (n r : ℕ) (x : ℝ) : OuterWeightMatrixEnvironment n r → Fin r → ℝ → ℝ :=
  fun e _ y ↦ initializationActualPointKernelSectionFamily n r x e 0 y

/-- The fixed-r response before the final measurable coordinate projection.
Its law is supplied by the environment-dependent conditional-family API. -/
def initializationActualPointKernelFixedRRawNormalResponse
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) : Fin r → ℝ :=
  outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
    n r M r target.eval (initializationActualPointKernelFixedRSectionFamily n r x)
    (initializationActualPointKernelCoordinateCovectors r) ean

/-- The coordinate map after projecting the fixed-r response onto the actual
hidden-Taylor normal complement. -/
def initializationActualPointKernelFixedRProjectedNormalResponse
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) : Fin r → ℝ :=
  (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M ean.1.1).mulVec
    (initializationActualPointKernelFixedRRawNormalResponse n r M target x ean)

/-- The canonical fixed block underlying the literal point-kernel section at
an all-outer-weight-free environment. -/
def initializationActualPointKernelFixedFromEnvironment
    (n r : ℕ) (e : OuterWeightMatrixEnvironment n r) : FixedParameters n r :=
  fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)

/-- The atlas point section is precisely the kernel from the selected
environment-fixed block. -/
theorem initializationActualPointKernelSectionFamily_eq_environmentKernel
    (n r : ℕ) (x : ℝ) (e : OuterWeightMatrixEnvironment n r) :
    initializationActualPointKernelSectionFamily n r x e =
      fun _ y ↦ innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x y := by
  rfl

/-- The selected environment-fixed block and the decoded record give the
same literal point kernel. -/
theorem innerKernel_decoded_eq_actualPointKernelEnvironment
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    innerKernel (decodeInitialization z).1 x y =
      innerKernel (initializationActualPointKernelFixedFromEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z)) x y := by
  simp [innerKernel, innerKernelNumerator, innerFeature,
    initializationActualPointKernelFixedFromEnvironment,
    fixedParametersOfUniformFixedBlock,
    uniformFixedBlockFromOuterWeightMatrixEnvironment,
    outerWeightMatrixEnvironmentTuple, decodeInitialization]

/-- Hence the point-score vector appearing in the literal grid event is the
exact-score vector to which the frozen Taylor transfer applies. -/
theorem initialHiddenKickPointScoreEuclideanVector_decoded_eq_actualPointKernelEnvironment
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (x : ℝ) :
    initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
      target (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x =
    initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
      target (initializationOutputAmplitudeVector n r z)
      (initializationActualPointKernelFixedFromEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z)) x := by
  have hkernel : innerKernel (decodeInitialization z).1 x =
      innerKernel (initializationActualPointKernelFixedFromEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z)) x := by
    funext y
    exact innerKernel_decoded_eq_actualPointKernelEnvironment z x y
  apply (EuclideanSpace.equiv (Fin r) ℝ).injective
  ext i
  simp only [initialHiddenKickPointScoreEuclideanVector, PiLp.toLp_apply,
    initialHiddenKickPointScore, hkernel]

private theorem measurable_uncurry_initializationActualPointKernelFixedRSection
    (n r : ℕ) (x : ℝ) (j : Fin r) :
    Measurable (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
      initializationActualPointKernelFixedRSectionFamily n r x ey.1 j ey.2) := by
  have hEq : (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
      initializationActualPointKernelFixedRSectionFamily n r x ey.1 j ey.2) =
      (fun ey ↦ innerKernel
        (initializationActualPointKernelFixedFromEnvironment n r ey.1) x ey.2) := by
    funext ey
    exact congrArg (fun g : Fin 5 → ℝ → ℝ ↦ g 0 ey.2)
      (initializationActualPointKernelSectionFamily_eq_environmentKernel n r x ey.1)
  rw [hEq]
  have hfixed : Measurable (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
      uniformFixedBlockFromOuterWeightMatrixEnvironment n r ey.1) :=
    (measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp measurable_fst
  have hfrequency (k : Fin n) : Measurable (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ey.1).1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp hfixed)
  have hphase (k : Fin n) : Measurable (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ey.1).2.1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp hfixed))
  have hfeature (k : Fin n) : Measurable (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
      innerFeature (initializationActualPointKernelFixedFromEnvironment n r ey.1) k ey.2) := by
    simpa [initializationActualPointKernelFixedFromEnvironment] using
      measurable_uncurry_outerWeightMatrixEnvironmentInnerFeature n r k
  have hfeatureAt (k : Fin n) (y : ℝ) :
      Measurable (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
        innerFeature (initializationActualPointKernelFixedFromEnvironment n r ey.1) k y) := by
    change Measurable (fun ey : OuterWeightMatrixEnvironment n r × ℝ ↦
      Real.sin ((uniformFixedBlockFromOuterWeightMatrixEnvironment n r ey.1).1 k * y +
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ey.1).2.1 k))
    exact Real.continuous_sin.measurable.comp
      ((hfrequency k).mul measurable_const |>.add (hphase k))
  unfold innerKernel innerKernelNumerator
  apply Measurable.mul measurable_const
  apply Measurable.add measurable_const
  apply Finset.measurable_sum
  intro k hk
  exact (hfeatureAt k x).mul (hfeature k)

/-- The fixed-r source-specific normal response inherits the already proved
conditional law after exposing environment and Taylor phase. -/
theorem initializationActualPointKernelFixedRRawNormalResponse_hasCondDistrib
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ) :
    HasCondDistrib
      (fun z ↦ initializationActualPointKernelFixedRRawNormalResponse n r M target x
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd))
      (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst))
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M) ⊗ₖ Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M r target.eval
            (initializationActualPointKernelFixedRSectionFamily n r x)
            (initializationActualPointKernelCoordinateCovectors r))
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M r
            (initializationActualPointKernelFixedRSectionFamily n r x)
            target.continuous_eval
            (fun j ↦ measurable_uncurry_initializationActualPointKernelFixedRSection
              n r x j)
            (initializationActualPointKernelCoordinateCovectors r))).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  exact initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily_hasCondDistrib
    n r M r (initializationActualPointKernelFixedRSectionFamily n r x)
    target.continuous_eval
    (fun j ↦ measurable_uncurry_initializationActualPointKernelFixedRSection n r x j)
    (initializationActualPointKernelCoordinateCovectors r)

private theorem measurable_initializationActualPointKernelFixedRProjectedNormalResponse
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ) :
    Measurable (fun p :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ) ↦
      initializationActualPointKernelFixedRProjectedNormalResponse n r M target x p) := by
  have hraw : Measurable
      (initializationActualPointKernelFixedRRawNormalResponse n r M target x) :=
    measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
      n r M r (initializationActualPointKernelFixedRSectionFamily n r x)
      target.continuous_eval
      (fun j ↦ measurable_uncurry_initializationActualPointKernelFixedRSection n r x j)
      (initializationActualPointKernelCoordinateCovectors r)
  have hmatrix := measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
  unfold initializationActualPointKernelFixedRProjectedNormalResponse
  refine measurable_pi_lambda _ fun i ↦ ?_
  change Measurable (fun p :
    (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ) ↦
    ∑ j, outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M p.1.1 i j *
      initializationActualPointKernelFixedRRawNormalResponse n r M target x p j)
  apply Finset.measurable_sum
  intro j hj
  exact ((hmatrix.eval_matrix.comp (measurable_fst.comp measurable_fst)).mul
    ((measurable_pi_apply j).comp hraw))

/-- The projected fixed-r response has a fixed-dimensional conditional
distribution.  This is the measurable output map needed to integrate its
conditional tail over the common energy band. -/
theorem initializationActualPointKernelFixedRProjectedNormalResponse_hasCondDistrib
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ) :
    HasCondDistrib
      (fun z ↦ initializationActualPointKernelFixedRProjectedNormalResponse n r M target x
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd))
      (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst))
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M) ⊗ₖ Kernel.deterministic
          (initializationActualPointKernelFixedRProjectedNormalResponse n r M target x)
          (measurable_initializationActualPointKernelFixedRProjectedNormalResponse
            n r M target x)).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have : IsFiniteKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun ep ↦ ?_⟩⟩
    simp
  exact (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
    n r M).parametric_map
      (initializationActualPointKernelFixedRProjectedNormalResponse n r M target x)
      (measurable_initializationActualPointKernelFixedRProjectedNormalResponse n r M target x)

/-- An ambient coordinate response followed by the normal projection is the
normal projection of its coefficient-weighted outer row. -/
private theorem outerWeightMatrixEnvironmentNormalProjectionMatrix_mulVec_coordinateResponse
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (d : Fin n → ℝ) (A : Fin n → Fin r → ℝ) :
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
        (outerWeightMatrixNormalResponseAction n r r (fun _ ↦ d)
          (initializationActualPointKernelCoordinateCovectors r) A) =
      (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
          (∑ k, d k • (EuclideanSpace.equiv (Fin r) ℝ).symm (A k))) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let response := outerWeightMatrixNormalResponseAction n r r (fun _ ↦ d)
    (initializationActualPointKernelCoordinateCovectors r) A
  let W : OuterWeightRowEuclideanSpace r :=
    ∑ k, d k • (EuclideanSpace.equiv (Fin r) ℝ).symm (A k)
  have hresponse : (EuclideanSpace.equiv (Fin r) ℝ).symm response = W := by
    have hcoord : response = (EuclideanSpace.equiv (Fin r) ℝ) W := by
      ext i
      simp [response, W, initializationActualPointKernelCoordinateCovectors,
        outerWeightMatrixNormalResponseAction_apply, EuclideanSpace.equiv,
        PiLp.coe_continuousLinearEquiv, PiLp.coe_symm_continuousLinearEquiv,
        PiLp.toLp_apply]
    calc
      (EuclideanSpace.equiv (Fin r) ℝ).symm response =
          (EuclideanSpace.equiv (Fin r) ℝ).symm
            ((EuclideanSpace.equiv (Fin r) ℝ) W) := congrArg _ hcoord
      _ = W := (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply W
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix,
    outerWeightNormalProjectionMatrix_mulVec]
  rw [hresponse]

private theorem sum_sq_equiv_eq_norm_sq {r : ℕ}
    (Y : OuterWeightRowEuclideanSpace r) :
    ∑ i, ((EuclideanSpace.equiv (Fin r) ℝ) Y i) ^ 2 = ‖Y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv,
    Real.norm_eq_abs, sq_abs]

/-- The projected fixed-r output and the normal-basis response have the same
squared norm for every input matrix.  This is the needed fiberwise equality
between the fixed target response event and the variable-rank basis event. -/
theorem outerWeightMatrixEnvironmentProjectedCoordinateResponse_sq_sum_eq_normalBasisResponse_sq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (d : Fin n → ℝ) (A : Fin n → Fin r → ℝ) :
    ∑ i, ((outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
      (outerWeightMatrixNormalResponseAction n r r (fun _ ↦ d)
        (initializationActualPointKernelCoordinateCovectors r) A) i) ^ 2 =
    ∑ i, (outerWeightMatrixNormalResponseAction n r
      (Module.finrank ℝ
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ)
      (fun _ ↦ d)
      (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        ((stdOrthonormalBasis ℝ
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ) j :
            OuterWeightRowEuclideanSpace r)) A i) ^ 2 := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let b : OrthonormalBasis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ
  let W : OuterWeightRowEuclideanSpace r :=
    ∑ k, d k • (EuclideanSpace.equiv (Fin r) ℝ).symm (A k)
  let Y := outerWeightNormalProjection r V W
  have hresponse (i : Fin (Module.finrank ℝ Vᗮ)) :
      outerWeightMatrixNormalResponseAction n r (Module.finrank ℝ Vᗮ)
        (fun _ ↦ d)
        (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ) (b j : OuterWeightRowEuclideanSpace r))
        A i = inner ℝ (b i : OuterWeightRowEuclideanSpace r) Y := by
    rw [outerWeightMatrixNormalResponseAction_apply]
    have hinner : inner ℝ (b i : OuterWeightRowEuclideanSpace r) Y =
        inner ℝ (b i : OuterWeightRowEuclideanSpace r) W := by
      change inner ℝ (b i : OuterWeightRowEuclideanSpace r) (Vᗮ.starProjection W) = _
      rw [Submodule.starProjection_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) W
    rw [hinner, inner_sum]
    simp only [outerWeightMatrixNormalResponseAction_apply, inner_smul_right]
    apply Finset.sum_congr rfl
    intro k hk
    rw [PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Real.inner_apply]
    simp
    ring
  calc
    _ = ‖Y‖ ^ 2 := by
      rw [outerWeightMatrixEnvironmentNormalProjectionMatrix_mulVec_coordinateResponse
        n r M e d A]
      exact sum_sq_equiv_eq_norm_sq Y
    _ = ∑ i, (inner ℝ (b i : OuterWeightRowEuclideanSpace r) Y) ^ 2 := by
      symm
      exact chordNode_normalBasis_projected_norm_sq n r M e d A
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hresponse i]

/-- The dependent point-source coefficient selected by the fixed-r family is
definitionally the coefficient used by the existing normal-basis tail file. -/
theorem initializationActualPointKernelFixedRProjectedNormalResponse_eq_pointKernelNormalAction
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (A : Fin n → Fin r → ℝ) :
    initializationActualPointKernelFixedRProjectedNormalResponse n r M target x (ep, A) =
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M ep.1).mulVec
        (outerWeightMatrixNormalResponseAction n r r
          (fun _ ↦ initializationActualPointKernelFrozenCoefficient n r M target x ep)
          (initializationActualPointKernelCoordinateCovectors r) A) := by
  have hraw : initializationActualPointKernelFixedRRawNormalResponse n r M target x
      (ep, A) =
    outerWeightMatrixNormalResponseAction n r r
      (fun _ ↦ initializationActualPointKernelFrozenCoefficient n r M target x ep)
      (initializationActualPointKernelCoordinateCovectors r) A := by
    ext i
    rw [outerWeightMatrixNormalResponseAction_apply]
    simp only [initializationActualPointKernelFixedRRawNormalResponse,
      outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily,
      outerWeightMatrixNormalResponseAction_apply]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    rw [outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient_eq]
    rfl
  rw [initializationActualPointKernelFixedRProjectedNormalResponse, hraw]

/-- The source-specific fixed-r response kernel and the existing variable-rank
normal-basis kernel assign equal mass to corresponding squared-norm events. -/
theorem initializationActualPointKernelFixedRProjectedResponseKernel_event_eq_normalBasisKernel
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (threshold : ℝ) :
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (initializationActualPointKernelFixedRProjectedNormalResponse n r M target x)
        (measurable_initializationActualPointKernelFixedRProjectedNormalResponse
          n r M target x)).snd) ep)
        {y | ∑ i, y i ^ 2 ≤ threshold} =
    (initializationActualPointKernelNormalBasisKernel n r M target x ep ep)
        {y | ∑ i, y i ^ 2 ≤ threshold} := by
  let F := initializationActualPointKernelFixedRProjectedNormalResponse n r M target x
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let d := initializationActualPointKernelFrozenCoefficient n r M target x ep
  let basis := stdOrthonormalBasis ℝ Vᗮ
  let basisResponse := outerWeightMatrixNormalResponseAction n r
    (Module.finrank ℝ Vᗮ) (fun _ ↦ d)
    (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ)
      (basis j : OuterWeightRowEuclideanSpace r))
  let base := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  let projectedResponse : (Fin n → Fin r → ℝ) → Fin r → ℝ :=
    fun A ↦ (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M ep.1).mulVec
      (outerWeightMatrixNormalResponseAction n r r (fun _ ↦ d)
        (initializationActualPointKernelCoordinateCovectors r) A)
  letI : IsMarkovKernel base :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have hsetFixed : MeasurableSet {y : Fin r → ℝ | ∑ i, y i ^ 2 ≤ threshold} := by
    exact measurableSet_le (by fun_prop) measurable_const
  have hsetBasis : MeasurableSet
      {y : Fin (Module.finrank ℝ Vᗮ) → ℝ | ∑ i, y i ^ 2 ≤ threshold} := by
    exact measurableSet_le (by fun_prop) measurable_const
  have hFglobal := measurable_initializationActualPointKernelFixedRProjectedNormalResponse
    n r M target x
  have hF : Measurable (fun A : Fin n → Fin r → ℝ ↦ F (ep, A)) :=
    hFglobal.comp (measurable_const.prodMk measurable_id)
  have hBasis : Measurable basisResponse := by
    exact (outerWeightMatrixNormalResponseAction n r (Module.finrank ℝ Vᗮ)
      (fun _ ↦ d)
      (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ) (basis j : OuterWeightRowEuclideanSpace r))).measurable
  have hkernelF :
      (((base ⊗ₖ Kernel.deterministic F hFglobal).snd) ep)
        {y | ∑ i, y i ^ 2 ≤ threshold} =
      (base ep).map (fun A ↦ F (ep, A)) {y | ∑ i, y i ^ 2 ≤ threshold} := by
    rw [Kernel.compProd_deterministic_snd_apply]
  have hkernelBasis :
      (initializationActualPointKernelNormalBasisKernel n r M target x ep ep)
        {y | ∑ i, y i ^ 2 ≤ threshold} =
      (base ep).map basisResponse
        {y | ∑ i, y i ^ 2 ≤ threshold} := by
    change (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
      n r M (Module.finrank ℝ Vᗮ) (fun _ ↦ d)
      (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        (basis j : OuterWeightRowEuclideanSpace r)) ep)
      {y | ∑ i, y i ^ 2 ≤ threshold} = _
    rw [initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel,
      Kernel.map_apply _ hBasis]
  have hevents :
      (base ep).map (fun A ↦ F (ep, A)) {y | ∑ i, y i ^ 2 ≤ threshold} =
      (base ep).map basisResponse {y | ∑ i, y i ^ 2 ≤ threshold} := by
    rw [Measure.map_apply hF hsetFixed, Measure.map_apply hBasis hsetBasis]
    congr 1
    ext A
    change (∑ i, F (ep, A) i ^ 2 ≤ threshold) ↔
      (∑ i, basisResponse A i ^ 2 ≤ threshold)
    apply Iff.of_eq
    have hpoint := initializationActualPointKernelFixedRProjectedNormalResponse_eq_pointKernelNormalAction
      n r M target x ep A
    change F (ep, A) = projectedResponse A at hpoint
    exact congrArg (fun q : ℝ ↦ q ≤ threshold) <| by
      calc
        ∑ i, F (ep, A) i ^ 2 = ∑ i, projectedResponse A i ^ 2 := by
          rw [hpoint]
        _ = ∑ i, basisResponse A i ^ 2 := by
          simpa only [basisResponse, projectedResponse, basis, V, d] using
            outerWeightMatrixEnvironmentProjectedCoordinateResponse_sq_sum_eq_normalBasisResponse_sq
              n r M ep.1 d A
  exact hkernelF.trans (hevents.trans hkernelBasis.symm)

/-- The fixed-r conditional response inherits the established Gaussian
small-ball bound on the shared point-kernel energy band. -/
theorem measureReal_initializationActualPointKernelFixedRProjectedResponse_energyFloor_le_of_sharedBand
    {n r m M : ℕ} (target : RealTrigPolynomial) (grid : Fin m → ℝ) (j : Fin m)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {energyFloor energyCeiling : ℝ} (hrank : 2 * (M + 3) < r)
    (henergyFloor : 0 < energyFloor)
    (hband : ep ∈ initializationActualPointScoreCommonSectionEnergyBandEvent
      (n := n) (r := r) (m := m) (M := M) target grid energyFloor energyCeiling) :
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (initializationActualPointKernelFixedRProjectedNormalResponse n r M target (grid j))
        (measurable_initializationActualPointKernelFixedRProjectedNormalResponse
          n r M target (grid j))).snd) ep).real
      {y | ∑ i, y i ^ 2 ≤ energyFloor / 100} ≤ Real.exp (-(r : ℝ) / 32) := by
  have hevent := initializationActualPointKernelFixedRProjectedResponseKernel_event_eq_normalBasisKernel
    n r M target (grid j) ep (energyFloor / 100)
  change (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
    Kernel.deterministic
      (initializationActualPointKernelFixedRProjectedNormalResponse n r M target (grid j))
      (measurable_initializationActualPointKernelFixedRProjectedNormalResponse
        n r M target (grid j))).snd) ep)
    {y | ∑ i, y i ^ 2 ≤ energyFloor / 100}).toReal ≤ _
  rw [hevent]
  exact measureReal_initializationActualPointKernelNormalBasis_energyFloor_le_of_sharedBand
    target grid j ep hrank henergyFloor hband

/-- On every raw initialization sample, the fixed-r response is exactly the
normal projection of the frozen point-score vector used by the Taylor transfer
lemma.  This is the source-specific interface between the decoded point score
and the fixed-target conditional Gaussian response. -/
theorem initializationActualPointKernelFixedRProjectedNormalResponse_eq_decodedFrozenProjection
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationActualPointKernelFixedRProjectedNormalResponse n r M target x
      ((outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst),
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd) =
      (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
            (outerWeightMatrixEnvironmentTuple n r z))
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M
            (outerWeightMatrixEnvironmentTuple n r z)
            (initializationOuterWeightMatrix n r z) target.eval
            (innerKernel (initializationActualPointKernelFixedFromEnvironment n r
              (outerWeightMatrixEnvironmentTuple n r z)) x))) := by
  let e := outerWeightMatrixEnvironmentTuple n r z
  let A := initializationOuterWeightMatrix n r z
  let phase :=
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).fst
  let d : Fin n → ℝ := fun k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e phase target.eval
      (innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x) k
  have hsection : initializationActualPointKernelSectionFamily n r x e =
      fun _ y ↦ innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x y :=
    initializationActualPointKernelSectionFamily_eq_environmentKernel n r x e
  have hsectionFixed (i : Fin r) :
      initializationActualPointKernelFixedRSectionFamily n r x e i =
        fun y ↦ innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x y := by
    change initializationActualPointKernelSectionFamily n r x e 0 = _
    exact congrFun hsection 0
  have hd (i : Fin r) (k : Fin n) :
      outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M r e phase
        target.eval (initializationActualPointKernelFixedRSectionFamily n r x) i k = d k := by
    rw [outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient_eq]
    rw [hsectionFixed i]
  have hdraw (k : Fin n) : d k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target.eval
        (innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x) k := by
    dsimp [d, phase]
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient_tangential_eq
      n r M e A target.eval
        (innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x) k
  have hresponse :
      initializationActualPointKernelFixedRRawNormalResponse n r M target x
        ((e, phase),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd) =
      outerWeightMatrixNormalResponseAction n r r (fun _ ↦ d)
        (initializationActualPointKernelCoordinateCovectors r)
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd := by
    ext i
    simp only [initializationActualPointKernelFixedRRawNormalResponse,
      outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily,
      outerWeightMatrixNormalResponseAction_apply]
    have hcoeff (k : Fin n) :
        outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M r e
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst target.eval
          (initializationActualPointKernelFixedRSectionFamily n r x) i k = d k := by
      exact hd i k
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcoeff]
  have hcoefVector :
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector n r M e A target.eval
        (innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x) =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M e A target.eval
        (innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x) := by
    symm
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector_eq_coefficientVector
      n r M e A target.continuous_eval (continuous_innerKernel_right
        (initializationActualPointKernelFixedFromEnvironment n r e) x)
  have hsum :
      (∑ k, d k • (EuclideanSpace.equiv (Fin r) ℝ).symm (A k)) =
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector n r M e A
          target.eval
          (innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x) := by
    simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hdraw]
  rw [initializationActualPointKernelFixedRProjectedNormalResponse, hresponse]
  rw [outerWeightMatrixEnvironmentNormalProjectionMatrix_mulVec_coordinateResponse
    n r M e d ((initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).snd)]
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let E := EuclideanSpace.equiv (Fin r) ℝ
  let N := outerWeightNormalProjection r V
  have hpairRow (k : Fin n) :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd k =
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec (A k) := by
    funext i
    simp [initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional,
      outerWeightMatrixParametricMatrixPairFunctional, e, A, Matrix.mulVec, dotProduct]
  have hpairProjection (k : Fin n) :
      E.symm ((initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd k) = N (E.symm (A k)) := by
    rw [hpairRow k, outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix]
    exact (outerWeightNormalProjection_eq_equiv_symm_mulVec r V (A k)).symm
  have hsumProjection :
      (∑ k, d k • E.symm ((initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd k)) = N (∑ k, d k • E.symm (A k)) := by
    calc
      _ = ∑ k, d k • N (E.symm (A k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hpairProjection]
      _ = N (∑ k, d k • E.symm (A k)) := by
        simp_rw [← map_smul]
        rw [← map_sum]
  have hNid (y : OuterWeightRowEuclideanSpace r) : N (N y) = N y := by
    change (Vᗮ).starProjection ((Vᗮ).starProjection y) = _
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  change E (N (∑ k, d k • E.symm ((initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).snd k))) =
    E (N (outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M e A target.eval
      (innerKernel (initializationActualPointKernelFixedFromEnvironment n r e) x)))
  rw [hsumProjection, hNid]
  exact congrArg E (congrArg N (hsum.trans hcoefVector))

/-- A small literal decoded point score forces the fixed-r normal response
energy below the square of the Taylor-shifted threshold.  Together with the
fiberwise Parseval lemma above, this is the exact event transfer needed to
reuse the point-kernel normal-basis Gaussian tail. -/
theorem initializationActualPointKernelFixedRProjectedResponse_sq_sum_le_of_small_decodedPointScore_scaledFactorial
    {n r : ℕ} (B A W H R V : ℝ) {L : ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (hresidual : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval y| ≤ R)
    (hsection : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |innerKernel (initializationActualPointKernelFixedFromEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z)) x y| ≤ V)
    {t : ℝ}
    (hscore : ‖initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x‖ ≤ t) :
    ∑ i, (initializationActualPointKernelFixedRProjectedNormalResponse n r M target x
      ((outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst),
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd) i) ^ 2 ≤
      (t + Real.sqrt (r : ℝ) * initializationScoreComparisonErrorOfTail
        (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
        (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M)) ^ 2 := by
  have hscoreEnvironment :
      ‖initialHiddenKickPointScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z)
        (initializationActualPointKernelFixedFromEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z)) x‖ ≤ t := by
    rw [← initialHiddenKickPointScoreEuclideanVector_decoded_eq_actualPointKernelEnvironment]
    exact hscore
  have hprojected :=
    norm_outerWeightNormalProjection_frozenPointScoreVector_le_of_small_decodedPointScore_scaledFactorial
      B A W H R V hL hcenter hW hR hz M target
      (initializationActualPointKernelFixedFromEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r z)) x hresidual hsection hscoreEnvironment
  have hresponse := initializationActualPointKernelFixedRProjectedNormalResponse_eq_decodedFrozenProjection
    n r M target x z
  have hnormsq :
      ∑ i, (initializationActualPointKernelFixedRProjectedNormalResponse n r M target x
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd) i) ^ 2 =
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M
            (outerWeightMatrixEnvironmentTuple n r z))
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M
            (outerWeightMatrixEnvironmentTuple n r z)
            (initializationOuterWeightMatrix n r z) target.eval
            (innerKernel (initializationActualPointKernelFixedFromEnvironment n r
              (outerWeightMatrixEnvironmentTuple n r z)) x))‖ ^ 2 := by
    rw [hresponse]
    exact sum_sq_equiv_eq_norm_sq _
  have hboundNonneg : 0 ≤ t + Real.sqrt (r : ℝ) *
      initializationScoreComparisonErrorOfTail
        (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
        (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) :=
    le_trans (norm_nonneg _) hprojected
  rw [hnormsq]
  exact (sq_le_sq₀ (norm_nonneg _) hboundNonneg).mpr hprojected

/-- Integrate the source-specific normal-response tail over the shared
point-energy band.  Unlike the common-section volume atlas, the only
nodewise charge here is the rank tail `exp (-r/32)`; the Taylor-good and
shared-band complements remain explicit inputs.  The threshold hypothesis is
the exact budget needed to absorb the scaled-factorial Taylor error into the
normal response's energy-floor ball.
-/
theorem measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_sharedNormalEnergyBand
    {n r m M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (grid : Fin m → ℝ)
    {B A W H targetCap L t energyFloor energyCeiling : ℝ}
    (htargetBound : ∀ y, |target.eval y| ≤ targetCap)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (htargetCap : 0 ≤ targetCap) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (ht : 0 ≤ t)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 < energyFloor)
    (hTaylorBudget :
      (t + Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M A L W H (B + targetCap) 2) ^ 2 ≤ energyFloor / 100)
    {goodFailure bandFailure : ℝ≥0∞}
    (hgoodFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ ≤
        goodFailure)
    (hbandFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹'
          initializationActualPointScoreCommonSectionEnergyBandEvent
            (n := n) (r := r) (m := m) (M := M) target grid energyFloor energyCeiling)ᶜ ≤
        bandFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent target.eval grid (t ^ 2))ᶜ ≤
      goodFailure + bandFailure +
        ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let band := initializationActualPointScoreCommonSectionEnergyBandEvent
    (n := n) (r := r) (m := m) (M := M) target grid energyFloor energyCeiling
  let exposed : (InitializationCoordinate n r → ℝ) →
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let normal : (InitializationCoordinate n r → ℝ) → Fin n → Fin r → ℝ := fun z ↦
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
      n r M z).snd
  let bad (j : Fin m) : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z)
      target.eval (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        (grid j) i) ^ 2 ≤ t ^ 2}
  let node (j : Fin m) : Set
      ((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ)) :=
    {p | ∑ i, (initializationActualPointKernelFixedRProjectedNormalResponse
      n r M target (grid j) p i) ^ 2 ≤ energyFloor / 100}
  let event : Set
      (((OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin n → Fin r → ℝ))) := ⋃ j, node j
  let κ : Kernel (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (Fin n → Fin r → ℝ) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  have hG : MeasurableSet band :=
    measurableSet_initializationActualPointScoreCommonSectionEnergyBandEvent
      (n := n) (r := r) (m := m) (M := M) target grid energyFloor energyCeiling
  have hcond : HasCondDistrib normal exposed κ μ := by
    simpa only [normal, exposed, κ, μ] using
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
        n r M
  haveI : IsMarkovKernel κ :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have hnodeMeas (j : Fin m) : MeasurableSet (node j) := by
    have hF := measurable_initializationActualPointKernelFixedRProjectedNormalResponse
      n r M target (grid j)
    have hcoord (i : Fin r) : Measurable (fun p =>
        initializationActualPointKernelFixedRProjectedNormalResponse
          n r M target (grid j) p i) :=
      (measurable_pi_apply i).comp hF
    have hsum : Measurable (fun p => ∑ i,
        (initializationActualPointKernelFixedRProjectedNormalResponse
          n r M target (grid j) p i) ^ 2) := by
      apply Finset.measurable_sum
      intro i hi
      exact (hcoord i).pow_const 2
    exact measurableSet_le hsum measurable_const
  have hEventMeas : MeasurableSet event := MeasurableSet.iUnion hnodeMeas
  have hnodeTail (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (hep : ep ∈ band) (j : Fin m) :
      κ ep (Prod.mk ep ⁻¹' node j) ≤ ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    let F := initializationActualPointKernelFixedRProjectedNormalResponse n r M
      target (grid j)
    let ball : Set (Fin r → ℝ) := {y | ∑ i, y i ^ 2 ≤ energyFloor / 100}
    let κF := ((κ) ⊗ₖ Kernel.deterministic F
      (measurable_initializationActualPointKernelFixedRProjectedNormalResponse
        n r M target (grid j))).snd
    have htail :=
      measureReal_initializationActualPointKernelFixedRProjectedResponse_energyFloor_le_of_sharedBand
        target grid j ep hrank henergyFloor hep
    have hball : MeasurableSet ball := measurableSet_le (by fun_prop) measurable_const
    have hFmeas : Measurable (fun A : Fin n → Fin r → ℝ ↦ F (ep, A)) :=
      (measurable_initializationActualPointKernelFixedRProjectedNormalResponse
        n r M target (grid j)).comp (measurable_const.prodMk measurable_id)
    have hpre : (fun A : Fin n → Fin r → ℝ ↦ F (ep, A)) ⁻¹' ball =
        Prod.mk ep ⁻¹' node j := by
      ext A
      simp [F, ball, node]
    have heq : κF ep ball = κ ep (Prod.mk ep ⁻¹' node j) := by
      dsimp only [κF, F, κ]
      rw [Kernel.compProd_deterministic_snd_apply]
      change (κ ep).map (fun A ↦
        initializationActualPointKernelFixedRProjectedNormalResponse
          n r M target (grid j) (ep, A)) ball = _
      rw [Measure.map_apply hFmeas hball, hpre]
    have htail' : (κF ep ball).toReal ≤ Real.exp (-(r : ℝ) / 32) := by
      change (κF ep ball).toReal ≤ _
      exact htail
    have htailBase : (κ ep (Prod.mk ep ⁻¹' node j)).toReal ≤
        Real.exp (-(r : ℝ) / 32) := by
      rw [← heq]
      exact htail'
    have hfinite : κ ep (Prod.mk ep ⁻¹' node j) ≠ ∞ := measure_ne_top _ _
    have htailBase' : (κ ep (Prod.mk ep ⁻¹' node j)).toReal ≤
        (ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal := by
      simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using htailBase
    exact (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mp htailBase'
  have hκevent (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (hep : ep ∈ band) :
      κ ep (Prod.mk ep ⁻¹' event) ≤
        ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    have hpre : Prod.mk ep ⁻¹' event = ⋃ j, Prod.mk ep ⁻¹' node j := by
      ext A
      simp [event]
    rw [hpre]
    calc
      κ ep (⋃ j, Prod.mk ep ⁻¹' node j) ≤
          ∑ j : Fin m, κ ep (Prod.mk ep ⁻¹' node j) :=
        measure_iUnion_fintype_le (κ ep) (fun j ↦ Prod.mk ep ⁻¹' node j)
      _ ≤ ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hnodeTail ep hep j
  have hκeventAE : ∀ᵐ ep ∂μ.map exposed,
      ep ∈ band → κ ep (Prod.mk ep ⁻¹' event) ≤
        ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
    filter_upwards [] with ep
    exact hκevent ep
  have hjoint :=
    HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
      hcond hG hEventMeas hκeventAE
  let pairBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | (exposed z, normal z) ∈ event}
  have htransfer : (⋃ j, bad j) ⊆ goodᶜ ∪ pairBad := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    by_cases hgood : z ∈ good
    · right
      have hpointNorm :
          ‖initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
            target.eval (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
              (grid j)‖ ≤ t := by
        have hnormsq :
            ‖initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
              target.eval (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                (grid j)‖ ^ 2 =
              ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z)
                target.eval (initializationOutputAmplitudeVector n r z)
                (decodeInitialization z).1 (grid j) i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [initialHiddenKickPointScoreEuclideanVector, Real.norm_eq_abs, sq_abs]
        apply (sq_le_sq₀ (norm_nonneg _) ht).mp
        rw [hnormsq]
        exact hj
      have hResidual : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval y| ≤
            B + targetCap := by
        intro y hy
        exact fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hgood.1
          target.eval htargetBound y
      have hSection : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          |innerKernel (initializationActualPointKernelFixedFromEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z)) (grid j) y| ≤ 2 := by
        intro y hy
        exact abs_innerKernel_le_two
          (initializationActualPointKernelFixedFromEnvironment n r
            (outerWeightMatrixEnvironmentTuple n r z)) (Nat.pos_of_ne_zero hn) (grid j) y
      have hresponseSq :=
        initializationActualPointKernelFixedRProjectedResponse_sq_sum_le_of_small_decodedPointScore_scaledFactorial
          B A W H (B + targetCap) 2 hL hcenter hW
          (add_nonneg hB htargetCap) hgood M target (grid j) hResidual hSection hpointNorm
      have herror :
          initializationScoreComparisonErrorOfTail
              (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W
              (B + targetCap) 2
              (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) ≤
            initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A L W H (B + targetCap) 2 := by
        exact fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
          B A W H (B + targetCap) 2 hA hW hH (add_nonneg hB htargetCap) (by norm_num)
          hL z hgood.1 M
      have hcenterNonneg : 0 ≤ ((n : ℝ) + 1) * H := le_trans (by norm_num) hcenter
      have hphaseTailNonneg :
          0 ≤ initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
            n r L W H M := by
        unfold initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
          initializationFullEntryHiddenTaylorPhaseTail
        positivity
      have herrorNonneg :
          0 ≤ initializationScoreComparisonErrorOfTail
            (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W (B + targetCap) 2
            (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) := by
        unfold initializationScoreComparisonErrorOfTail
        positivity
      have hshiftNonneg : 0 ≤ t + Real.sqrt (r : ℝ) *
          initializationScoreComparisonErrorOfTail
            (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W (B + targetCap) 2
            (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) :=
        add_nonneg ht (mul_nonneg (Real.sqrt_nonneg _) herrorNonneg)
      have hshiftLe : t + Real.sqrt (r : ℝ) *
          initializationScoreComparisonErrorOfTail
            (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W (B + targetCap) 2
            (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) ≤
          t + Real.sqrt (r : ℝ) *
            initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A L W H (B + targetCap) 2 := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left herror (Real.sqrt_nonneg _))
      have hshiftEnvelopeNonneg : 0 ≤ t + Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + targetCap) 2 :=
        le_trans hshiftNonneg hshiftLe
      have hshiftSq := (sq_le_sq₀ hshiftNonneg hshiftEnvelopeNonneg).mpr hshiftLe
      have hbudget := hshiftSq.trans hTaylorBudget
      have hnode : z ∈ pairBad := by
        change (exposed z, normal z) ∈ event
        simp only [event, Set.mem_iUnion]
        refine ⟨j, ?_⟩
        change ∑ i, (initializationActualPointKernelFixedRProjectedNormalResponse
          n r M target (grid j) (exposed z, normal z) i) ^ 2 ≤ energyFloor / 100
        simpa only [exposed, normal] using hresponseSq.trans hbudget
      exact hnode
    · exact Or.inl hgood
  have hbadUnion :
      (initializationActualPointScoreFiniteGridLowerEvent target.eval grid (t ^ 2))ᶜ =
        ⋃ j, bad j := by
    ext z
    simp [initializationActualPointScoreFiniteGridLowerEvent, bad, not_lt]
  have hbandFailure' : (μ.map exposed) bandᶜ ≤ bandFailure := by
    have hmap : (μ.map exposed) bandᶜ = μ (exposed ⁻¹' bandᶜ) :=
      Measure.map_apply_of_aemeasurable hcond.aemeasurable_fst hG.compl
    rw [hmap]
    simpa only [Set.preimage_compl, Set.mem_compl_iff] using hbandFailure
  have hbandCharge : (μ.map exposed) bandᶜ ≤ bandFailure := by
    exact hbandFailure'
  have hbadMeasure : μ (⋃ j, bad j) ≤ μ goodᶜ + μ pairBad := by
    calc
      μ (⋃ j, bad j) ≤ μ (goodᶜ ∪ pairBad) := measure_mono htransfer
      _ ≤ μ goodᶜ + μ pairBad := measure_union_le _ _
  calc
    μ (initializationActualPointScoreFiniteGridLowerEvent target.eval grid (t ^ 2))ᶜ ≤
        μ goodᶜ + (μ.map exposed) bandᶜ +
          ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
      rw [hbadUnion]
      calc
        μ (⋃ j, bad j) ≤ μ goodᶜ + μ pairBad := hbadMeasure
        _ ≤ μ goodᶜ + ((μ.map exposed) bandᶜ +
            ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := by
          exact add_le_add le_rfl (by simpa only [pairBad, exposed, normal, μ] using hjoint)
        _ = μ goodᶜ + (μ.map exposed) bandᶜ +
            ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by rw [add_assoc]
    _ ≤ goodFailure + bandFailure +
          ∑ j : Fin m, ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
      exact add_le_add (add_le_add hgoodFailure hbandCharge) le_rfl

end

end MMNNTrain
