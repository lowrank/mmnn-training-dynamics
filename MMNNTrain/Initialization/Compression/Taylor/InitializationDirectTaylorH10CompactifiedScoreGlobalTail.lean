import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedScoreMeasurability
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationCauchyEnvironmentInvariance
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10CauchyEnvelope
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10SourceL2ScoreTail
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10StrictComplementSourceGlobalTail
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10StrictHighSourceTail
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport
import MMNNTrain.Initialization.ProbabilityBounds.InitializationOutputBlockGoodEvent
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualOffsetL2Measurable
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability

/-!
Global transport of the direct-Taylor compactified-score complement tail.

The conditional score estimate is uniform on the measurable event that the
exposed strict-high source field has radius at most `H` and the exposed
residual offset has radius at most `D`. This file defines the exact events
needed to transport that fiberwise estimate without treating either radius as
environment-independent.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The exposed direct-Taylor strict-high block has the prescribed literal
source `L²` radius. -/
def initializationDirectTaylorH10StrictHighSourceBoundEvent
    (n r : ℕ) (H : ℝ) : Set (NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n) :=
  {p | ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1 p.2‖ ≤ H}

/-- The exposed non-amplitude environment has the prescribed literal residual
offset radius. -/
def initializationDirectTaylorH10StrictResidualBoundEvent
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (D : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {p | ‖initialResidualOffsetL2 p.1 target htarget‖ ≤ D}

/-- The exposed strict-high source-radius event is measurable. -/
theorem measurableSet_initializationDirectTaylorH10StrictHighSourceBoundEvent
    (n r : ℕ) (H : ℝ) :
  MeasurableSet (initializationDirectTaylorH10StrictHighSourceBoundEvent n r H) :=
  measurableSet_le
    measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.norm
    measurable_const

/-- The full source-field tail of the exposed direct-Taylor strict-high block. -/
def initializationDirectTaylorH10StrictHighSourceHilbertTailEvent
    (n r M : ℕ) (tau radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖}

/-- The exposed residual-offset radius event is measurable. -/
theorem measurableSet_initializationDirectTaylorH10StrictResidualBoundEvent
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (D : ℝ) :
    MeasurableSet
      (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D) :=
  measurableSet_le
    ((measurable_initialResidualOffsetL2_norm target htarget).comp measurable_fst)
    measurable_const

/-- The exposed direct-Taylor strict-high source and residual conditions
needed by the compactified-score tail. -/
def initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (D H : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  initializationDirectTaylorH10StrictHighSourceBoundEvent n r H ∩
    initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D

/-- The high-source/residual condition is measurable on the exposed
environment/high space. -/
theorem measurableSet_initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (D H : ℝ) :
    MeasurableSet
      (initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent
        n r target htarget D H) := by
  unfold initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent
  exact (measurableSet_initializationDirectTaylorH10StrictHighSourceBoundEvent n r H).inter
    (measurableSet_initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D)

/-- The environment and direct-Taylor strict-high amplitude are jointly
measurable in the raw initialization coordinates. -/
theorem measurable_initializationDirectTaylorH10StrictEnvironmentHigh
    (n r M : ℕ) (tau : ℝ) :
    Measurable (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    exact measurable_pi_lambda _ fun k ↦
      measurable_pi_apply (InitializationCoordinate.outputAmplitude k)
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  have heuclidean : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
    (nonAmplitudeEnvironmentTuple n r z,
      (sourceDirectTaylorH10StrictProjectedAmplitudePair
        (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst))
  exact henvironment.prodMk
    (((measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau).comp
      (henvironment.prodMk heuclidean)).fst)

/-- The pulled-back Cauchy environment event viewed on the exposed
environment/high product space. -/
def initializationDirectTaylorH10CauchyEnvironmentPairEvent
    (n r N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {p | p.1 ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
    n r N nodeBound energyBound biasBound ε W}

/-- The exposed Cauchy environment event is measurable. -/
theorem measurableSet_initializationDirectTaylorH10CauchyEnvironmentPairEvent
    (n r N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    MeasurableSet
      (initializationDirectTaylorH10CauchyEnvironmentPairEvent
        n r N nodeBound energyBound biasBound ε W) :=
  (measurableSet_initializationDirectTaylorH10CauchyEnvironmentEvent
    n r N nodeBound energyBound biasBound ε W).preimage measurable_fst

/-- The failure of the exposed Cauchy-environment event is charged by the
failure of the existing raw Cauchy-good event.  This uses only that the latter
is invariant under changing output amplitudes before taking the canonical
zero-amplitude representative. -/
theorem measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_rawGoodEvent
    {n r M : ℕ} (tau : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10CauchyEnvironmentPairEvent
        n r N nodeBound energyBound biasBound ε W)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound ε W)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationDirectTaylorH10StrictEnvironmentHigh n r M tau
  let E := initializationDirectTaylorH10CauchyEnvironmentPairEvent
    n r N nodeBound energyBound biasBound ε W
  have hE : MeasurableSet E :=
    measurableSet_initializationDirectTaylorH10CauchyEnvironmentPairEvent
      n r N nodeBound energyBound biasBound ε W
  rw [Measure.map_apply (measurable_initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
    hE.compl]
  apply measure_mono
  intro z hz hgood
  apply hz
  change nonAmplitudeEnvironmentTuple n r z ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
    n r N nodeBound energyBound biasBound ε W
  exact mem_initializationDirectTaylorH10CauchyEnvironmentEvent_of_rawGoodEvent
    N nodeBound energyBound biasBound ε W z hgood

/-- Any established real lower bound for the raw Cauchy-good event yields
the corresponding explicit ENNReal charge for the exposed Cauchy condition. -/
theorem measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_of_rawGoodEvent_lower
    {n r M : ℕ} (tau : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W b : ℝ)
    (hlower : 1 - b ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound ε W)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10CauchyEnvironmentPairEvent
        n r N nodeBound energyBound biasBound ε W)ᶜ ≤ ENNReal.ofReal b := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let G := initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound ε W
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hG : MeasurableSet G :=
    measurableSet_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε W
  have hsum : μ.real G + μ.real Gᶜ = 1 := probReal_add_probReal_compl hG
  have hcomplement : μ.real Gᶜ ≤ b := by linarith
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10CauchyEnvironmentPairEvent
          n r N nodeBound energyBound biasBound ε W)ᶜ ≤ μ Gᶜ :=
      measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_rawGoodEvent
        tau N nodeBound energyBound biasBound ε W
    _ = ENNReal.ofReal (μ Gᶜ).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hcomplement

/-- The common exposed event combining the Cauchy environment certificate
with the high-source and residual-radius conditions. -/
def initializationDirectTaylorH10StrictCauchyScoreConditionEvent
    (n r N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (D H : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  initializationDirectTaylorH10CauchyEnvironmentPairEvent
    n r N nodeBound energyBound biasBound ε W ∩
    initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent
      n r target htarget D H

/-- The common Cauchy/high-source/residual condition is measurable. -/
theorem measurableSet_initializationDirectTaylorH10StrictCauchyScoreConditionEvent
    (n r N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (D H : ℝ) :
    MeasurableSet
      (initializationDirectTaylorH10StrictCauchyScoreConditionEvent
        n r N nodeBound energyBound biasBound ε W target htarget D H) := by
  unfold initializationDirectTaylorH10StrictCauchyScoreConditionEvent
  apply MeasurableSet.inter
  · exact measurableSet_initializationDirectTaylorH10CauchyEnvironmentPairEvent
      n r N nodeBound energyBound biasBound ε W
  · exact measurableSet_initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent
      n r target htarget D H

/-- The complement of the common condition is bounded by the three named
component failures. This is purely a finite union bound. -/
theorem measure_initializationDirectTaylorH10StrictCauchyScoreConditionEvent_compl_le
    {n r : ℕ} (ν : Measure (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (D H : ℝ) :
    ν (initializationDirectTaylorH10StrictCauchyScoreConditionEvent
      n r N nodeBound energyBound biasBound ε W target htarget D H)ᶜ ≤
      ν (initializationDirectTaylorH10CauchyEnvironmentPairEvent
        n r N nodeBound energyBound biasBound ε W)ᶜ +
      ν (initializationDirectTaylorH10StrictHighSourceBoundEvent n r H)ᶜ +
      ν (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D)ᶜ := by
  calc
    ν (initializationDirectTaylorH10StrictCauchyScoreConditionEvent
        n r N nodeBound energyBound biasBound ε W target htarget D H)ᶜ ≤
        ν ((initializationDirectTaylorH10CauchyEnvironmentPairEvent
          n r N nodeBound energyBound biasBound ε W)ᶜ ∪
          (initializationDirectTaylorH10StrictHighSourceBoundEvent n r H)ᶜ ∪
          (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D)ᶜ) :=
      measure_mono (by
        intro p hp
        simp only [initializationDirectTaylorH10StrictCauchyScoreConditionEvent,
          initializationDirectTaylorH10CauchyEnvironmentPairEvent,
          initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent,
          initializationDirectTaylorH10StrictHighSourceBoundEvent,
          initializationDirectTaylorH10StrictResidualBoundEvent, Set.mem_compl_iff,
          Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union] at hp ⊢
        tauto)
    _ ≤ ν ((initializationDirectTaylorH10CauchyEnvironmentPairEvent
        n r N nodeBound energyBound biasBound ε W)ᶜ ∪
        (initializationDirectTaylorH10StrictHighSourceBoundEvent n r H)ᶜ) +
        ν (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D)ᶜ :=
      measure_union_le _ _
    _ ≤ ν (initializationDirectTaylorH10CauchyEnvironmentPairEvent
        n r N nodeBound energyBound biasBound ε W)ᶜ +
        ν (initializationDirectTaylorH10StrictHighSourceBoundEvent n r H)ᶜ +
        ν (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D)ᶜ :=
      add_le_add_left (measure_union_le _ _)
        (ν (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D)ᶜ)

/-- The residual-offset failure on the exposed law is charged by the usual
raw output-bias Gaussian tail at the corresponding affine `L²` radius. -/
theorem measure_map_directTaylorH10StrictResidualBoundEvent_compl_le_outputBiasTail
    {n r M : ℕ} (tau : ℝ) (target : ℝ → ℝ) (htarget : Continuous target) (B : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget
        (B + ‖continuousTargetL2 target htarget‖))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (outputBiasAbsTailEvent n r B) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationDirectTaylorH10StrictEnvironmentHigh n r M tau
  let E := initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget
    (B + ‖continuousTargetL2 target htarget‖)
  have hE : MeasurableSet E :=
    measurableSet_initializationDirectTaylorH10StrictResidualBoundEvent
      n r target htarget (B + ‖continuousTargetL2 target htarget‖)
  rw [Measure.map_apply (measurable_initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
    hE.compl]
  apply measure_mono
  intro z hz
  by_contra htail
  change ¬ B ≤ |z (.outputBias : InitializationCoordinate n r)| at htail
  have hB : |initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r z)| ≤ B := by
    rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple,
      decodeInitialization_outputBias]
    exact (lt_of_not_ge htail).le
  apply hz
  change ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target htarget‖ ≤
    B + ‖continuousTargetL2 target htarget‖
  exact norm_initialResidualOffsetL2_le_of_abs_bias_le
    (nonAmplitudeEnvironmentTuple n r z) target htarget hB

/-- The high-source failure on the exposed environment/high law is bounded by
the literal direct-Taylor strict-high source tail at the same radius. -/
theorem measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le
    {n r M : ℕ} (tau H : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10StrictHighSourceBoundEvent n r H)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictHighSourceHilbertTailEvent n r M tau H) := by
  let X := initializationDirectTaylorH10StrictEnvironmentHigh n r M tau
  let E := initializationDirectTaylorH10StrictHighSourceBoundEvent n r H
  have hE : MeasurableSet E :=
    measurableSet_initializationDirectTaylorH10StrictHighSourceBoundEvent n r H
  rw [Measure.map_apply (measurable_initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
    hE.compl]
  apply measure_mono
  intro z hz
  change ¬ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ ≤ H at hz
  change H ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖
  exact (lt_of_not_ge hz).le

/-- The full source field of the direct-Taylor strict-high block is controlled
by the initialized full source field and the strict-complement source field. -/
theorem norm_sourceInitialAmplitude_directTaylorH10StrictHigh_full_le_add_complement
    {n r M : ℕ} (tau : ℝ) (z : InitializationCoordinate n r → ℝ) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ +
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationDirectTaylorH10StrictComplement n r M tau z)‖ := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2
  let complement : InitialAmplitudeEuclideanSpace n :=
    initializationDirectTaylorH10StrictComplement n r M tau z
  let L := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  have hsplit : high + complement = xi := by
    dsimp only [e, xi, high, complement,
      initializationDirectTaylorH10StrictEnvironmentHigh,
      initializationDirectTaylorH10StrictComplement,
      sourceDirectTaylorH10StrictProjectedAmplitudePair]
    change
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin xi +
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi = xi
    exact sourceDirectTaylorH10StrictHighProjection_add_complement_apply e M tau xi
  have hmap : L high + L complement = L xi := by
    rw [← L.map_add, hsplit]
  have hsub : L high = L xi - L complement := eq_sub_iff_add_eq.mpr hmap
  change ‖L high‖ ≤ ‖L xi‖ + ‖L complement‖
  rw [hsub]
  exact norm_sub_le _ _

/-- The full-source strict-high tail is bounded by the ordinary full-source
tail and the direct-Taylor strict-complement source tail. -/
theorem measure_initializationDirectTaylorH10StrictHighSourceHilbertTailEvent_le
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictHighSourceHilbertTailEvent n r M tau
        (fullRadius + complementRadius)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) := by
  have hsubset :
      initializationDirectTaylorH10StrictHighSourceHilbertTailEvent n r M tau
          (fullRadius + complementRadius) ⊆
        initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius ∪
          initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius := by
    intro z hz
    by_contra htail
    rw [Set.mem_union] at htail
    rcases not_or.mp htail with ⟨hfullTail, hcomplementTail⟩
    change ¬ fullRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ at hfullTail
    change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictComplement n r M tau z)‖ at hcomplementTail
    change fullRadius + complementRadius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ at hz
    exact (not_lt_of_ge hz)
      ((norm_sourceInitialAmplitude_directTaylorH10StrictHigh_full_le_add_complement tau z).trans_lt
        (add_lt_add (lt_of_not_ge hfullTail) (lt_of_not_ge hcomplementTail)))
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictHighSourceHilbertTailEvent n r M tau
          (fullRadius + complementRadius)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius ∪
            initializationDirectTaylorH10StrictComplementSourceTailEvent
              n r M tau complementRadius) := measure_mono hsubset
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) := measure_union_le _ _

/-- At a radius split into full-source and direct-complement parts, the
exposed high-source failure has the corresponding two-tail bound. -/
theorem measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le_split
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10StrictHighSourceBoundEvent n r
        (fullRadius + complementRadius))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) :=
  (measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le
    tau (fullRadius + complementRadius)).trans
    (measure_initializationDirectTaylorH10StrictHighSourceHilbertTailEvent_le
      tau fullRadius complementRadius)

/-- The direct strict-high source failure at a split radius is controlled by
the ordinary full-source tail, the pulled-back Cauchy environment failure,
and the explicit direct-complement Cauchy Markov charge. -/
theorem measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le_of_cauchyEnvironment
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (fullRadius : ℝ) {complementRadius : ℝ} (hcomplementRadius : 0 < complementRadius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10StrictHighSourceBoundEvent n r
        (fullRadius + complementRadius))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10CauchyEnvironmentPairEvent
          n r N nodeBound energyBound biasBound ε W)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) := by
  have hpair : initializationDirectTaylorH10CauchyEnvironmentPairEvent
      n r N nodeBound energyBound biasBound ε W =
      (initializationDirectTaylorH10CauchyEnvironmentEvent
        n r N nodeBound energyBound biasBound ε W) ×ˢ Set.univ := by
    ext p
    simp only [initializationDirectTaylorH10CauchyEnvironmentPairEvent,
      Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10StrictHighSourceBoundEvent n r
          (fullRadius + complementRadius))ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictHighSourceHilbertTailEvent n r M tau
            (fullRadius + complementRadius)) :=
      measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le
        tau (fullRadius + complementRadius)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) :=
      measure_initializationDirectTaylorH10StrictHighSourceHilbertTailEvent_le
        tau fullRadius complementRadius
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
          ((initializationDirectTaylorH10CauchyEnvironmentEvent
            n r N nodeBound energyBound biasBound ε W) ×ˢ Set.univ)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) := by
      calc
        _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
              (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
            ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
              (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
              ((initializationDirectTaylorH10CauchyEnvironmentEvent
                n r N nodeBound energyBound biasBound ε W) ×ˢ Set.univ)ᶜ +
              ENNReal.ofReal ((1 / 3 : ℝ) *
                (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
                  initializationDirectTaylorH10CauchyRemainderEnvelope
                    n r N energyBound ε W M) ^ 2 / complementRadius ^ 2)) :=
          add_le_add_right
            (measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_of_cauchyEnvironment
              N nodeBound energyBound biasBound ε W tau hn hN hM htau hcomplementRadius)
            ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
              (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius))
        _ = _ := by ring
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
          (initializationDirectTaylorH10CauchyEnvironmentPairEvent
            n r N nodeBound energyBound biasBound ε W)ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope
                n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) := by
      rw [hpair]

/-- The direct strict-high source failure can use the calibrated raw Cauchy
event directly, rather than retaining an exposed-environment failure term. -/
theorem measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le_of_rawCauchyGoodEvent
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (fullRadius : ℝ) {complementRadius : ℝ} (hcomplementRadius : 0 < complementRadius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10StrictHighSourceBoundEvent n r
        (fullRadius + complementRadius))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound ε W)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10StrictHighSourceBoundEvent n r
          (fullRadius + complementRadius))ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
          (initializationDirectTaylorH10CauchyEnvironmentPairEvent
            n r N nodeBound energyBound biasBound ε W)ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope
                n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) :=
      measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le_of_cauchyEnvironment
        N nodeBound energyBound biasBound ε W tau hn hN hM htau fullRadius
        hcomplementRadius
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
            n r 7 N nodeBound energyBound biasBound ε W)ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope
                n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) :=
      add_le_add_left
        (add_le_add_right
          (measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_rawGoodEvent
            tau N nodeBound energyBound biasBound ε W)
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)))
        (ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / complementRadius ^ 2))

/-- The pair event that a direct-Taylor strict complement changes one literal
compactified score by more than its source-scale tolerance. -/
def initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (i : Fin r) (D H E : ℝ) :
    Set ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) :=
  {p | E * (D + 2 * H + E) <
    |initialHiddenKickCompactifiedChordScore p.1.1 target
        (physicalInitialAmplitudeOfEuclidean p.1.2 + physicalInitialAmplitudeOfEuclidean p.2)
        fixed x y i -
      initialHiddenKickCompactifiedChordScore p.1.1 target
        (physicalInitialAmplitudeOfEuclidean p.1.2) fixed x y i|}

/-- The literal initialization event corresponding to the direct-Taylor
strict-complement compactified-score tail. -/
def initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent
    (n r M : ℕ) (tau : ℝ) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) (D H E : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | E * (D + 2 * H + E) <
    |initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
        (physicalInitialAmplitudeOfEuclidean
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2 +
          physicalInitialAmplitudeOfEuclidean
            (initializationDirectTaylorH10StrictComplement n r M tau z))
        fixed x y i -
      initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
        (physicalInitialAmplitudeOfEuclidean
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2) fixed x y i|}

/-- A measurable exposed-environment/high condition which supplies uniform
residual and high-source radii, together with a uniform fiber-tail charge,
transports the direct-Taylor compactified-score tail to initialization. -/
theorem measure_initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent_le
    {n r M : ℕ} (hn : n ≠ 0) (tau : ℝ) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (D H E : ℝ) (htarget : Continuous target) (hE : 0 < E)
    (C : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hC : MeasurableSet C)
    (hcondition : ∀ p ∈ C,
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1 p.2‖ ≤ H ∧
        ‖initialResidualOffsetL2 p.1 target htarget‖ ≤ D)
    {c : ℝ≥0∞}
    (htail : ∀ p ∈ C,
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm p.1 M hM) ^ 2 /
          E ^ 2) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent
        n r M tau target fixed x y i D H E) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau) Cᶜ + c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationDirectTaylorH10StrictEnvironmentHigh n r M tau
  let Y := initializationDirectTaylorH10StrictComplement n r M tau
  let κ := initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau
  let S := initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
    n r target fixed x y i D H E
  let κsource := initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
    n r M tau
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel κsource := by
    change IsMarkovKernel
      (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
        n r M tau)
    rw [initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau)
  let _ : IsMarkovKernel κ := by
    dsimp only [κ, initializationDirectTaylorH10StrictEnvironmentHighComplementKernel]
    infer_instance
  have hconditional : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_directTaylorH10StrictComplement_hasCondDistrib_given_environment_high
        hn M tau
  have hscoreFull := measurable_initialHiddenKickCompactifiedChordScore_physicalHighComplement
    target fixed x y i htarget
  have hscoreHigh := measurable_initialHiddenKickCompactifiedChordScore_physicalHigh
    target fixed x y i htarget
  have hS : MeasurableSet S := by
    dsimp only [S, initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent]
    exact measurableSet_lt measurable_const (hscoreFull.sub hscoreHigh).norm
  have hkernel : ∀ p ∈ C, κ p {u | (p, u) ∈ S} ≤ c := by
    intro p hp
    rcases hcondition p hp with ⟨hsourceHigh, hresidual⟩
    calc
      κ p {u | (p, u) ∈ S} ≤
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm p.1 M hM) ^ 2 /
              E ^ 2) := by
        simpa only [κ, S,
          initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent,
          Set.mem_setOf_eq] using
          initialization_directTaylorH10StrictComplement_compactified_score_fiber_tail
            hn p.1 p.2 tau hM htau target fixed x y hfrequency i D H E htarget hresidual
            hsourceHigh hE
      _ ≤ c := htail p hp
  simpa only [μ, X, Y, S,
    initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent,
    initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent,
    initializationDirectTaylorH10StrictEnvironmentHigh,
    initializationDirectTaylorH10StrictComplement,
    Set.preimage_setOf_eq] using
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hconditional hC hS hkernel

/-- On any measurable exposed-environment/high condition contained in the
radius-seven Cauchy event, the global compactified-score tail uses the explicit
finite Cauchy remainder charge rather than an environment-dependent norm. -/
theorem measure_directTaylorH10CompactifiedScoreTail_le_of_cauchyEnvironment
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (D H E : ℝ) (htarget : Continuous target) (hE : 0 < E)
    (C : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hC : MeasurableSet C)
    (hcondition : ∀ p ∈ C,
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1 p.2‖ ≤ H ∧
        ‖initialResidualOffsetL2 p.1 target htarget‖ ≤ D)
    (hCauchy : ∀ p ∈ C,
      p.1 ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
        n r N nodeBound energyBound biasBound ε W) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent
        n r M tau target fixed x y i D H E) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau) Cᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / E ^ 2) :=
  measure_initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent_le
    hn tau hM htau target fixed x y hfrequency i D H E htarget hE C hC hcondition
    (fun p hp ↦
      initializationDirectTaylorH10CauchyEnvironmentEvent_markovCharge_le
        N nodeBound energyBound biasBound ε W tau p.1 hN (hCauchy p hp) hM htau hE)

/-- The literal common Cauchy/high-source/residual condition has the global
compactified-score tail with the explicit Cauchy remainder charge. -/
theorem measure_directTaylorH10ScoreTail_le_of_cauchyCondition
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (D H E : ℝ) (htarget : Continuous target) (hE : 0 < E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent
        n r M tau target fixed x y i D H E) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10StrictCauchyScoreConditionEvent
          n r N nodeBound energyBound biasBound ε W target htarget D H)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / E ^ 2) :=
  measure_directTaylorH10CompactifiedScoreTail_le_of_cauchyEnvironment
    N nodeBound energyBound biasBound ε W tau hn hN hM htau target fixed x y hfrequency i
    D H E htarget hE
    (initializationDirectTaylorH10StrictCauchyScoreConditionEvent
      n r N nodeBound energyBound biasBound ε W target htarget D H)
    (measurableSet_initializationDirectTaylorH10StrictCauchyScoreConditionEvent
      n r N nodeBound energyBound biasBound ε W target htarget D H)
    (fun p hp ↦ by
      simpa only [initializationDirectTaylorH10StrictCompactifiedScoreConditionEvent,
        initializationDirectTaylorH10StrictHighSourceBoundEvent,
        initializationDirectTaylorH10StrictResidualBoundEvent, Set.mem_inter_iff,
        Set.mem_setOf_eq] using hp.2)
    (fun p hp ↦ hp.1)

/-- The global compactified-score tail decomposes into the three independent
common-condition failures and the explicit conditional Cauchy charge. -/
theorem measure_directTaylorH10ScoreTail_le_of_cauchyCondition_split
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (D H E : ℝ) (htarget : Continuous target) (hE : 0 < E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent
        n r M tau target fixed x y i D H E) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10CauchyEnvironmentPairEvent
          n r N nodeBound energyBound biasBound ε W)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10StrictHighSourceBoundEvent n r H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10StrictResidualBoundEvent n r target htarget D)ᶜ +
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound ε W M) ^ 2 / E ^ 2) :=
  (measure_directTaylorH10ScoreTail_le_of_cauchyCondition
    N nodeBound energyBound biasBound ε W tau hn hN hM htau target fixed x y hfrequency i
    D H E htarget hE).trans
    (add_le_add_left
      (measure_initializationDirectTaylorH10StrictCauchyScoreConditionEvent_compl_le
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau))
        N nodeBound energyBound biasBound ε W target htarget D H)
      (ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound ε W M) ^ 2 / E ^ 2)))

end

end MMNNTrain
