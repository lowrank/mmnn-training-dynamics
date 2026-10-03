import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceEnergyBridge
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceFiniteUnionChernoffEnergy
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceNetAmplitudeBadEvent
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceSubspaceApproximation

/-!
The fixed-environment reindexing of the finite-net frozen covariance tail.

After the non-amplitude environment is frozen, the standard raw Chernoff
event is exactly a set of Euclidean standardized amplitude coordinates.  This
module transports that existing bound without treating the residual section
as independent of those amplitudes.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

universe u

/-- A lower form at the normalized copy of one nonzero vector rescales to
that vector. -/
theorem quadratic_lower_of_normalized_vector_lower
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : E →L[ℝ] E) (kappa : ℝ) (f : E) (hf : f ≠ 0)
    (hunit : kappa ≤ inner ℝ (C ((‖f‖⁻¹ : ℝ) • f)) ((‖f‖⁻¹ : ℝ) • f)) :
    kappa * ‖f‖ ^ 2 ≤ inner ℝ (C f) f := by
  let g : E := (‖f‖⁻¹ : ℝ) • f
  have hunitg : kappa ≤ inner ℝ (C g) g := by
    simpa only [g] using hunit
  have hscale : f = ‖f‖ • g := by
    dsimp only [g]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf), one_smul]
  have hquadratic : inner ℝ (C f) f = ‖f‖ ^ 2 * inner ℝ (C g) g := by
    calc
      inner ℝ (C f) f = inner ℝ (C (‖f‖ • g)) (‖f‖ • g) :=
        congrArg (fun x : E ↦ inner ℝ (C x) x) hscale
      _ = ‖f‖ ^ 2 * inner ℝ (C g) g := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
  calc
    kappa * ‖f‖ ^ 2 = ‖f‖ ^ 2 * kappa := by ring
    _ ≤ ‖f‖ ^ 2 * inner ℝ (C g) g :=
      mul_le_mul_of_nonneg_left hunitg (sq_nonneg _)
    _ = inner ℝ (C f) f := hquadratic.symm

/-- A real quadratic lower form on the unit sphere extends homogeneously to
every vector.  This is the normalization step that converts a frozen net
lower form into the `κ ‖f‖²` comparison used by the energy-tail reduction. -/
theorem quadratic_lower_of_unit_sphere_lower
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : E →L[ℝ] E) (kappa : ℝ)
    (hunit : ∀ g : E, ‖g‖ = 1 → kappa ≤ inner ℝ (C g) g) (f : E) :
    kappa * ‖f‖ ^ 2 ≤ inner ℝ (C f) f := by
  by_cases hf : f = 0
  · subst f
    simp
  apply quadratic_lower_of_normalized_vector_lower C kappa f hf
  exact hunit _ (norm_smul_inv_norm hf)

/-- The finite covariance-net failure event in a frozen non-amplitude fibre.
The cosine rows are fixed by `e`; only the standardized amplitude `xi`
remains random. -/
def frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (threshold : ℝ) :
    Set (InitialAmplitudeEuclideanSpace n) :=
  ⋃ i, {xi | (n : ℝ) *
    inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi (f i))
      (f i) ≤ threshold}

/-- The Euclidean standardized amplitude coordinate is measurable. -/
theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical)

/-- One coordinate of the Euclidean standardized amplitude is measurable. -/
theorem measurable_euclideanInitialAmplitude_coordinate
    {n : ℕ} (k : Fin n) :
    Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦
      EuclideanSpace.equiv (Fin n) ℝ xi k) :=
  (measurable_pi_apply k).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.continuous.measurable

/-- The fibre finite-net covariance failure event is measurable. -/
theorem measurableSet_frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (threshold : ℝ) :
    MeasurableSet
      (frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
        n r M e f threshold) := by
  have henergy (i : ι) : Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦
      (n : ℝ) *
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi (f i))
          (f i)) := by
    have hformula :
        (fun xi : InitialAmplitudeEuclideanSpace n ↦
          (n : ℝ) *
            inner ℝ
              (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi (f i))
              (f i)) =
          fun xi ↦ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k,
            (EuclideanSpace.equiv (Fin n) ℝ xi k *
              inner ℝ
                (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
                  (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
                  (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
                (f i)) ^ 2) := by
      funext xi
      unfold frozenHiddenTaylorConditionalStandardizedCosineCovariance
      rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_apply]
    rw [hformula]
    apply measurable_const.mul
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro k _
    exact ((measurable_euclideanInitialAmplitude_coordinate k).mul measurable_const).pow_const 2
  unfold frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_le (henergy i) measurable_const

/-- Pulling the fibre finite-net event back along the initialized Euclidean
amplitude coordinate recovers the existing raw-coordinate finite-net event
at the canonical non-amplitude representative. -/
theorem preimage_frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (threshold : ℝ) :
    (initializationStandardizedOutputAmplitudeEuclideanVector n r) ⁻¹'
      frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
        n r M e f threshold =
      initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) f threshold := by
  ext z
  have hcoordinates :
      EuclideanSpace.equiv (Fin n) ℝ
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationStandardizedOutputAmplitudeVector n r z := rfl
  simp only [Set.mem_preimage,
    frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent,
    initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [show frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) by rfl]
  rw [hcoordinates]

/-- The existing finite-net Chernoff product bound holds in every frozen
non-amplitude fibre after Euclidean reindexing.  Measurability of the concrete
finite event is retained as an explicit, elementary side condition. -/
theorem measureReal_frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent_le
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold c : ℝ) (hc : 0 ≤ c) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)).real
      (frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
        n r M e f threshold) ≤
      ∑ i, Real.exp (c * threshold / 2) * ∏ k,
        (Real.sqrt (1 + c *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
              (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
              (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
            (f i)) ^ 2 * (1 / 3 : ℝ)))⁻¹ := by
  rw [map_measureReal_apply
    (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)
    (measurableSet_frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
      n r M e f threshold),
    preimage_frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent]
  exact initialization_frozenHiddenTaylor_standardizedCosineCovariance_finiteBadEvent_measureReal_le
    n r M hn
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) f threshold c hc

/-- Under a fixed finite-net overlap certificate, the fibre finite-bad event
has the existing compressed Chernoff charge.  The overlap data are frozen
with `e`; no condition is imposed on the amplitude-dependent residual. -/
theorem measureReal_conditionalCosineCovarianceFiniteBadEvent_chernoff_of_sum_lower
    {ι : Type u} [Fintype ι] (n r M m : ℕ) (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold c lower mass : ℝ) (hc : 0 ≤ c) (hlower : 0 ≤ lower)
    (hnorm : ∀ i, ‖f i‖ ≤ 1)
    (hmass : ∀ i, mass ≤ ∑ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
        (f i)) ^ 2)
    (hseparation : (m : ℝ) + (n : ℝ) * lower < mass)
    :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)).real
      (frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
        n r M e f threshold) ≤
      ∑ _i : ι, Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m := by
  rw [map_measureReal_apply
    (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)
    (measurableSet_frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
      n r M e f threshold),
    preimage_frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent]
  exact initialization_frozenCosineCovariance_finiteBadEvent_chernoff_of_sum_lower
    n r M m hn
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    f threshold c lower mass hc hlower hnorm hmass hseparation

/-- The joint frozen covariance-net and coordinate-cap failure event in one
non-amplitude fibre. -/
def frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (threshold B : ℝ) :
    Set (InitialAmplitudeEuclideanSpace n) :=
  frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent
    n r M e f threshold ∪ ⋃ k, {xi | B ≤ |EuclideanSpace.equiv (Fin n) ℝ xi k|}

/-- The joint conditional event has exactly the raw net-and-amplitude event
as its preimage under the initialized Euclidean amplitude coordinate. -/
theorem preimage_frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (threshold B : ℝ) :
    (initializationStandardizedOutputAmplitudeEuclideanVector n r) ⁻¹'
      frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
        n r M e f threshold B =
      initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        f threshold B := by
  ext z
  have hcoordinates :
      EuclideanSpace.equiv (Fin n) ℝ
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationStandardizedOutputAmplitudeVector n r z := rfl
  simp only [Set.mem_preimage,
    frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent,
    initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent,
    frozenHiddenTaylorConditionalStandardizedCosineCovarianceFiniteBadEvent,
    initializationFrozenHiddenTaylorStandardizedCosineCovarianceFiniteBadEvent,
    initializationAllStandardizedOutputAmplitudeAbsTailEvent,
    initializationStandardizedOutputAmplitudeAbsTailEvent, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [show frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) by rfl]
  rw [hcoordinates]

/-- The frozen conditional joint bad event has the existing covariance-net
Chernoff charge plus the literal standardized-coordinate cap charge. -/
theorem measureReal_conditionalCosineCovarianceNetAmplitudeBadEvent_chernoff_of_sum_lower
    {ι : Type u} [Fintype ι] (n r M m : ℕ) (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold B c lower mass : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hlower : 0 ≤ lower)
    (hnorm : ∀ i, ‖f i‖ ≤ 1)
    (hmass : ∀ i, mass ≤ ∑ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
        (f i)) ^ 2)
    (hseparation : (m : ℝ) + (n : ℝ) * lower < mass)
    (hbad : MeasurableSet
      (frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
        n r M e f threshold B)) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)).real
      (frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
        n r M e f threshold B) ≤
      (∑ _i : ι, Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m) +
        ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  rw [map_measureReal_apply
    (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r) hbad,
    preimage_frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent]
  exact initialization_frozenCosineCovariance_netAmplitudeBadEvent_chernoff_of_sum_lower
    n r M m hn
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    f threshold B c lower mass hB hc hlower hnorm hmass hseparation

/-- Reconstructing a sample from a non-amplitude fibre and its Euclidean
standardized amplitude recovers that Euclidean amplitude coordinate. -/
theorem initializationStandardizedOutputAmplitudeEuclideanVector_amplitudeLift
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    initializationStandardizedOutputAmplitudeEuclideanVector n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e
        (physicalInitialAmplitudeOfEuclidean xi)) = xi := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  change initializationStandardizedOutputAmplitudeVector n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)) =
        EuclideanSpace.equiv (Fin n) ℝ xi
  rw [initializationStandardizedOutputAmplitudeVector_nonAmplitudeEnvironmentAmplitudeLift]
  funext k
  change Real.sqrt (n : ℝ) * physicalInitialAmplitudeOfEuclidean xi k =
    EuclideanSpace.equiv (Fin n) ℝ xi k
  exact congrFun (euclideanAmplitude_eq_sqrt_physicalInitialAmplitudeOfEuclidean hn xi).symm k

/-- Membership in the fibre joint bad event is equivalent to membership in
the raw joint event after reconstructing the same frozen environment. -/
theorem mem_frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent_iff
    {ι : Type u} [Fintype ι] {n r M : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (threshold B : ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    xi ∈ frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
      n r M e f threshold B ↔
      nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi) ∈
        initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
          f threshold B := by
  rw [← preimage_frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent]
  change xi ∈ frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
      n r M e f threshold B ↔
      initializationStandardizedOutputAmplitudeEuclideanVector n r
        (nonAmplitudeEnvironmentAmplitudeLift n r e
          (physicalInitialAmplitudeOfEuclidean xi)) ∈
        frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent n r M e f threshold B
  rw [initializationStandardizedOutputAmplitudeEuclideanVector_amplitudeLift hn]

/-- The existing deterministic finite-net lower form applies pointwise in a
frozen non-amplitude fibre on the complement of its joint bad event. -/
theorem conditionalCosineCovariance_quadratic_lower_of_not_mem_netAmplitudeBadEvent
    {ι : Type u} [Fintype ι] (n r M : ℕ) (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (f : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (B kappa delta : ℝ) (hB : 0 ≤ B) (xi : InitialAmplitudeEuclideanSpace n)
    (hunit : ∀ i, ‖f i‖ = 1)
    (hcover : ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 → ∃ i, ‖g - f i‖ ≤ delta)
    (hgood : xi ∉ frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
      n r M e f ((n : ℝ) * kappa) B) :
    ∀ g : Lp ℝ 2 normalizedIntervalMeasure, ‖g‖ = 1 →
      kappa - 2 * B ^ 2 * delta ≤
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi g) g := by
  let z : InitializationCoordinate n r → ℝ :=
    nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)
  have hstandardized : initializationStandardizedOutputAmplitudeEuclideanVector n r z = xi := by
    dsimp only [z]
    exact initializationStandardizedOutputAmplitudeEuclideanVector_amplitudeLift hn e xi
  have hcoordinates : initializationStandardizedOutputAmplitudeVector n r z =
      EuclideanSpace.equiv (Fin n) ℝ xi := by
    have h := congrArg (EuclideanSpace.equiv (Fin n) ℝ) hstandardized
    change EuclideanSpace.equiv (Fin n) ℝ
      ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (initializationStandardizedOutputAmplitudeVector n r z)) =
      EuclideanSpace.equiv (Fin n) ℝ xi
    exact h
  have hgoodRaw : z ∉
      initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        f ((n : ℝ) * kappa) B := by
    intro hz
    apply hgood
    exact (mem_frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent_iff
      hn e f ((n : ℝ) * kappa) B xi).mpr hz
  have hresult := frozenCosineCovariance_quadratic_lower_of_not_mem_netAmplitudeBadEvent
    n r M hn
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    f B kappa delta hB z hunit hcover hgoodRaw
  rw [hcoordinates] at hresult
  simpa only [frozenHiddenTaylorConditionalStandardizedCosineCovariance] using hresult

/-- The existing subspace-net approximation lower form transports to a frozen
non-amplitude fibre.  Its approximable set is fixed before the amplitude is
sampled, so the conclusion may subsequently be evaluated at the literal
amplitude-dependent residual section. -/
theorem conditionalCosineCovariance_quadratic_lower_on_set_of_not_mem_netAmplitudeBadEvent
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure))
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (net : ι → U)
    (B kappa delta epsilon : ℝ) (hB : 0 ≤ B) (xi : InitialAmplitudeEuclideanSpace n)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (happrox : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤ epsilon)
    (hgood : xi ∉ frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
      n r M e (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B) :
    ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      (kappa - 2 * B ^ 2 * delta) - 2 * B ^ 2 * epsilon ≤
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi f) f := by
  let z : InitializationCoordinate n r → ℝ :=
    nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)
  have hstandardized : initializationStandardizedOutputAmplitudeEuclideanVector n r z = xi := by
    dsimp only [z]
    exact initializationStandardizedOutputAmplitudeEuclideanVector_amplitudeLift hn e xi
  have hcoordinates : initializationStandardizedOutputAmplitudeVector n r z =
      EuclideanSpace.equiv (Fin n) ℝ xi := by
    have h := congrArg (EuclideanSpace.equiv (Fin n) ℝ) hstandardized
    change EuclideanSpace.equiv (Fin n) ℝ
      ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (initializationStandardizedOutputAmplitudeVector n r z)) =
      EuclideanSpace.equiv (Fin n) ℝ xi
    exact h
  have hgoodRaw : z ∉
      initializationFrozenHiddenTaylorStandardizedCosineCovarianceNetAmplitudeBadEvent n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B := by
    intro hz
    apply hgood
    exact (mem_frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent_iff
      hn e (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B xi).mpr hz
  have hresult := frozenCosineCovariance_quadratic_lower_on_set_of_not_mem_netAmplitudeBadEvent
    U S n r M hn
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    net B kappa delta epsilon hB z hunit hcover happrox hgoodRaw
  rw [hcoordinates] at hresult
  simpa only [frozenHiddenTaylorConditionalStandardizedCosineCovariance] using hresult

/-- A vector whose normalized copy lies in the frozen approximable class has
the corresponding homogeneous covariance lower form on the joint good event. -/
theorem conditionalCosineCovariance_quadratic_lower_at_of_normalized_mem_set
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure))
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (net : ι → U)
    (B kappa delta epsilon : ℝ) (hB : 0 ≤ B) (xi : InitialAmplitudeEuclideanSpace n)
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (happrox : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤ epsilon)
    (hgood : xi ∉ frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
      n r M e (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B)
    (f : Lp ℝ 2 normalizedIntervalMeasure)
    (hnormalized : (‖f‖⁻¹ : ℝ) • f ∈ S) :
    ((kappa - 2 * B ^ 2 * delta) - 2 * B ^ 2 * epsilon) * ‖f‖ ^ 2 ≤
      inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi f) f := by
  by_cases hf : f = 0
  · subst f
    simp
  apply quadratic_lower_of_normalized_vector_lower
    (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi)
    ((kappa - 2 * B ^ 2 * delta) - 2 * B ^ 2 * epsilon) f hf
  apply conditionalCosineCovariance_quadratic_lower_on_set_of_not_mem_netAmplitudeBadEvent
    U S n r M hn e net B kappa delta epsilon hB xi hunit hcover happrox hgood
  · exact hnormalized
  · exact norm_smul_inv_norm hf

/-- A frozen subspace-net certificate gives the exact conditional
coefficient-energy lower-tail split.  The only remaining term is the
small-ball probability of the literal residual section, and all dependence on
the shared amplitude is retained there. -/
theorem measure_conditionalCoefficientEnergy_le_of_netSubspaceLower_on
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure))
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) {ι : Type u} [Fintype ι]
    (n r M : ℕ) (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (net : ι → U)
    (B kappa delta epsilon : ℝ) (hB : 0 ≤ B)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (μ : Measure (InitialAmplitudeEuclideanSpace n)) (G : Set (InitialAmplitudeEuclideanSpace n))
    (hunit : ∀ i, ‖net i‖ = 1)
    (hcover : ∀ g : U, ‖g‖ = 1 → ∃ i, ‖g - net i‖ ≤ delta)
    (happrox : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤ epsilon)
    (hgood : ∀ xi ∈ G,
      xi ∉ frozenHiddenTaylorConditionalCosineCovarianceNetAmplitudeBadEvent
        n r M e (fun i ↦ (net i : Lp ℝ 2 normalizedIntervalMeasure)) ((n : ℝ) * kappa) B)
    (hnormalized : ∀ xi ∈ G,
      (‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖⁻¹ : ℝ) •
        frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv ∈ S)
    {u : ℝ} :
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
      μ Gᶜ + μ {xi |
        ((kappa - 2 * B ^ 2 * delta) - 2 * B ^ 2 * epsilon) *
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
          u} := by
  apply measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_residual_norm_sq_lower_on
    hn e target v htarget hv μ G ((kappa - 2 * B ^ 2 * delta) - 2 * B ^ 2 * epsilon)
  intro xi hxi
  exact conditionalCosineCovariance_quadratic_lower_at_of_normalized_mem_set
    U S n r M hn e net B kappa delta epsilon hB xi hunit hcover happrox
    (hgood xi hxi)
    (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)
    (hnormalized xi hxi)

end

end MMNNTrain
