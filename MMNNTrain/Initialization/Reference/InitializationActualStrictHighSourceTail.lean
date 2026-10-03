import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceFiberMarkovTail
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputConditionalTail
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHiddenResponseContraction
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionHilbertSchmidtTail
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
The strict-high source tail from the full source and strict-complement tails.

The actual strict cutoff is an orthogonal splitting of the standardized
amplitude.  Therefore the high source field needs no separate concentration
argument: it is bounded by the ordinary source field plus the already handled
strict-complement field.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private instance : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
  infer_instance

private instance {r : ℕ} : SecondCountableTopology (InitialAmplitudeL2HilbertField r) := by
  infer_instance

/-- The literal strict-high source-field upper-tail event. -/
def initializationActualStrictHighSourceTailEvent
    (n r M : ℕ) (tau radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖}

/-- The source-output norm is jointly measurable in its non-amplitude
environment and standardized Euclidean amplitude. -/
theorem measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
    {n r : ℕ} :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialAmplitudeOutputL2Norm ex.1 ex.2) := by
  have heq :
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2) =
        fun ex ↦ ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap ex.1 ex.2‖ := by
    funext ex
    exact sourceInitialAmplitudeOutputL2Norm_eq ex.1 ex.2
  rw [heq]
  let P : InitialAmplitudeL2HilbertField r →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    PiLp.proj 2 (fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) none
  have hprojection : Measurable (fun ex :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      P (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap ex.1 ex.2)) :=
    (P.continuous.measurable).comp
      measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
  exact hprojection.norm

/-- The raw full Hilbert source-field upper-tail event.  This is deliberately
distinct from the smaller output-projection tail. -/
def initializationSourceInitialAmplitudeL2HilbertTailEvent
    (n r : ℕ) (radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖}

/-- The environment event on which the full source map has controlled
coordinate Hilbert--Schmidt mass. -/
def initializationSourceInitialAmplitudeL2HilbertHSEvent
    (n r : ℕ) (rho : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  {e | euclideanBasisHilbertSchmidtNorm
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e) ≤ rho}

private theorem measurable_nonAmplitudeEnvironmentTuple_sourceHilbertTail
    (n r : ℕ) :
    Measurable (nonAmplitudeEnvironmentTuple n r) := by
  unfold nonAmplitudeEnvironmentTuple
  exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)

private theorem measurable_standardizedAmplitudeEuclidean_sourceHilbertTail
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    hstandardized

private theorem measurable_euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude
    {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      euclideanBasisHilbertSchmidtNorm
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)) := by
  unfold euclideanBasisHilbertSchmidtNorm
  apply continuous_norm.measurable.comp
  apply (PiLp.continuous_toLp (2 : ℝ≥0∞)
    (fun _ : Fin n ↦ InitialAmplitudeL2HilbertField r)).measurable.comp
  refine measurable_pi_lambda _ ?_
  intro k
  exact measurable_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun k

/-- The full source Hilbert--Schmidt environment event is measurable. -/
theorem measurableSet_initializationSourceInitialAmplitudeL2HilbertHSEvent
    (n r : ℕ) (rho : ℝ) :
    MeasurableSet (initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho) := by
  unfold initializationSourceInitialAmplitudeL2HilbertHSEvent
  exact measurableSet_le
    (measurable_euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude (n := n) (r := r))
    measurable_const

/-- The full source-field upper-tail event is measurable. -/
theorem measurableSet_initializationSourceInitialAmplitudeL2HilbertTailEvent
    (n r : ℕ) (radius : ℝ) :
    MeasurableSet (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius) := by
  unfold initializationSourceInitialAmplitudeL2HilbertTailEvent
  exact (measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.norm.comp
    ((measurable_nonAmplitudeEnvironmentTuple_sourceHilbertTail n r).prodMk
      (measurable_standardizedAmplitudeEuclidean_sourceHilbertTail n r)))
    measurableSet_Ici

/-- A uniform Hilbert--Schmidt bound on a measurable environment event gives
the full source-field tail, charging only the complement of that event. -/
theorem measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_hsEvent
    {n r : ℕ} (hn : n ≠ 0) (rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hhs : ∀ e ∈ E,
      euclideanBasisHilbertSchmidtNorm
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e) ≤ rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let A := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let Y := fun z ↦ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap (X z) (A z)‖
  let κ : Kernel (NonAmplitudeEnvironment n r) ℝ :=
    ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r) (μ.map A)).map
      (fun ea ↦ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap ea.1 ea.2‖))
  let B : Set ℝ := Set.Ici radius
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2)
  have hκdef : κ =
      ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r) (μ.map A)).map
        (fun ea ↦ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap ea.1 ea.2‖)) := rfl
  have hEnvironment : Measurable X := by
    simpa only [X] using measurable_nonAmplitudeEnvironmentTuple_sourceHilbertTail n r
  have hAmplitude : Measurable A := by
    simpa only [A] using
      measurable_standardizedAmplitudeEuclidean_sourceHilbertTail n r
  have hsource : Measurable (fun ea :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap ea.1 ea.2‖) :=
    measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.norm
  have hindependent :=
    initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
      n r
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure (μ.map A) :=
    Measure.isProbabilityMeasure_map hAmplitude.aemeasurable
  let _ : IsMarkovKernel κ := by
    dsimp only [κ]
    exact Kernel.IsMarkovKernel.map _ hsource
  let _ : IsSFiniteKernel κ := by infer_instance
  have hconditional : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, A, Y, κ] using
      IndepFun.hasCondDistrib_parametric_map
        hindependent
        hEnvironment hAmplitude
        (fun ea ↦ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap ea.1 ea.2‖)
        hsource
  have hB : MeasurableSet B := measurableSet_Ici
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    have hfixed : Measurable (fun a : InitialAmplitudeEuclideanSpace n ↦
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e a‖) :=
      (continuous_norm.comp
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).continuous).measurable
    change κ e B ≤ c
    rw [hκdef, Kernel.map_apply' _ hsource e hB,
      Kernel.id_prod_apply' _ e (hsource hB), Kernel.const_apply]
    change (μ.map A) ((fun a ↦
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e a‖) ⁻¹' Set.Ici radius) ≤ c
    rw [Measure.map_apply hAmplitude (hfixed measurableSet_Ici)]
    change μ {z | radius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e (A z)‖} ≤ c
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_norm_apply_initializationStandardizedOutputAmplitude_ge_le_markov_of_hs
        hn (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e) rho hradius (hhs e he))
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hconditional hE hB hkernel
  change μ (Y ⁻¹' B) ≤ μ.map X Eᶜ + c
  exact hmeasure

/-- The full source-field tail is controlled by the complement of its
canonical Hilbert--Schmidt environment event and the fiber Markov charge. -/
theorem measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent
    {n r : ℕ} (hn : n ≠ 0) (rho : ℝ) {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  apply measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_hsEvent
    hn rho hradius (initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho)
  · exact measurableSet_initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho
  · intro e he
    exact he

/- The real-probability form used by the strict-reference ledger.  The
environment-event failure remains a supplied input; this theorem performs
only the ENNReal-to-real conversion and the fiber Markov splice. -/
theorem measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_hsEvent
    {n r : ℕ} (hn : n ≠ 0) (rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hhs : ∀ e ∈ E,
      euclideanBasisHilbertSchmidtNorm
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e) ≤ rho)
    {failure : ℝ}
    (hfailure :
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real Eᶜ) ≤ failure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius) ≤
      failure + (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  have hENN := measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_hsEvent
    hn rho hradius E hE hhs
  have htail_top :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius) ≠ ∞ :=
    measure_ne_top _ _
  have hmap_top :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2)) ≠ ∞ := by
    exact (ENNReal.add_ne_top).2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
  have hc : 0 ≤ (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by positivity
  have hfailure' := hfailure
  change (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)) Eᶜ).toReal ≤ failure at hfailure'
  change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius)).toReal ≤ _
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius)).toReal ≤
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r) Eᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2)).toReal :=
      (ENNReal.toReal_le_toReal htail_top hmap_top).mpr hENN
    _ = ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Eᶜ).toReal +
        (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hc]
    _ ≤ failure + (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 :=
      by simpa only [add_comm] using
        (add_le_add_right hfailure' ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2))

/-- Specialize the real facade to the canonical Hilbert--Schmidt environment
event already exposed by the source-tail module. -/
theorem measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent
    {n r : ℕ} (hn : n ≠ 0) (rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    {failure : ℝ}
    (hfailure :
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
          (initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho)ᶜ) ≤ failure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius) ≤
      failure + (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  exact measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_hsEvent
    hn rho hradius (initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho)
    (measurableSet_initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho)
    (fun e he ↦ he) hfailure

/-- The actual strict-high source field is at most the sum of the full source
field and the strict-complement source field. -/
theorem norm_sourceInitialAmplitude_actualStrictHigh_le_add_complement
    {n r M : ℕ} (tau : ℝ) (z : InitializationCoordinate n r → ℝ) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ +
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let complement : InitialAmplitudeEuclideanSpace n :=
    initializationActualStrictComplement (n := n) (r := r) M tau z
  let L := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  have hsplit : high + complement = xi := by
    change (sourceActualCompressionStrictProjectedAmplitudePair e M tau xi).fst +
      (sourceActualCompressionStrictProjectedAmplitudePair e M tau xi).snd = xi
    rw [sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin]
    exact
      sourceActualCompressionStrictHighProjection_add_complement_apply (M := M) e tau xi
  have hmap : L high + L complement = L xi := by
    rw [← L.map_add, hsplit]
  have hsub : L high = L xi - L complement := eq_sub_iff_add_eq.mpr hmap
  change ‖L high‖ ≤ ‖L xi‖ + ‖L complement‖
  rw [hsub]
  exact norm_sub_le _ _

/-- Exceeding the sum of two source radii on the strict-high sector forces a
tail in either the full source field or the strict-complement source field. -/
theorem initializationActualStrictHighSourceTailEvent_subset_sourceHilbert_union_complement
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    initializationActualStrictHighSourceTailEvent n r M tau (fullRadius + complementRadius) ⊆
      initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius ∪
        initializationActualStrictComplementSourceTailEvent n r M tau complementRadius := by
  intro z hz
  by_contra htail
  rw [Set.mem_union] at htail
  rcases not_or.mp htail with ⟨hfullTail, hcomplementTail⟩
  change ¬ fullRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ at hfullTail
  change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at hcomplementTail
  change fullRadius + complementRadius ≤
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ at hz
  have hfull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ < fullRadius :=
    lt_of_not_ge hfullTail
  have hcomplement : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ < complementRadius :=
    lt_of_not_ge hcomplementTail
  exact (not_lt_of_ge hz)
    ((norm_sourceInitialAmplitude_actualStrictHigh_le_add_complement tau z).trans_lt
      (add_lt_add hfull hcomplement))

/-- Away from both constituent tails, the actual strict-high source field is
strictly below the sum of their radii. -/
theorem norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hfullTail : z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)
    (hcomplementTail : z ∉
      initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ <
      fullRadius + complementRadius := by
  change ¬ fullRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ at hfullTail
  change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at hcomplementTail
  exact (norm_sourceInitialAmplitude_actualStrictHigh_le_add_complement tau z).trans_lt
    (add_lt_add (lt_of_not_ge hfullTail) (lt_of_not_ge hcomplementTail))

/-- The strict-high source tail is bounded by the sum of the already existing
full-source and strict-complement tail charges. -/
theorem measure_initializationActualStrictHighSourceTailEvent_le
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictHighSourceTailEvent n r M tau
        (fullRadius + complementRadius)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau
          (fullRadius + complementRadius)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius ∪
            initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :=
      measure_mono
        (initializationActualStrictHighSourceTailEvent_subset_sourceHilbert_union_complement
          tau fullRadius complementRadius)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :=
      measure_union_le _ _

/- The full-entry event also controls the complete source Hilbert map, not
   only its hidden coordinates.  This is the deterministic envelope needed to
   turn the canonical Hilbert--Schmidt tail into a charge by full-entry
   failure. -/
theorem fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_le
    {n r : ℕ} (hn : n ≠ 0) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (ξ : InitialAmplitudeEuclideanSpace n) (hW : 0 ≤ W) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) ξ‖ ≤
      Real.sqrt (1 + (r : ℝ) * W ^ 2) * ‖ξ‖ := by
  let T := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
  have hnone : ‖T ξ none‖ ≤ ‖ξ‖ := by
    change ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z) ξ‖ ≤ ‖ξ‖
    exact norm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_le
      hn (nonAmplitudeEnvironmentTuple n r z) ξ
  have hsome (i : Fin r) : ‖T ξ (some i)‖ ≤ W * ‖ξ‖ := by
    exact fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply_some_le
      hn B A W H z hz ξ i hW
  have hnone_sq : ‖T ξ none‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnone
  have hsome_sq (i : Fin r) : ‖T ξ (some i)‖ ^ 2 ≤ (W * ‖ξ‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hW (norm_nonneg _))).mpr (hsome i)
  have hsq : ‖T ξ‖ ^ 2 ≤ (1 + (r : ℝ) * W ^ 2) * ‖ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fintype.sum_option]
    calc
      ‖T ξ none‖ ^ 2 + ∑ i : Fin r, ‖T ξ (some i)‖ ^ 2 ≤
          ‖ξ‖ ^ 2 + ∑ i : Fin r, (W * ‖ξ‖) ^ 2 := by
        exact add_le_add hnone_sq (Finset.sum_le_sum fun i _ ↦ hsome_sq i)
      _ = (1 + (r : ℝ) * W ^ 2) * ‖ξ‖ ^ 2 := by
        simp only [mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hroot : ‖T ξ‖ ≤ Real.sqrt (1 + (r : ℝ) * W ^ 2) * ‖ξ‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (norm_nonneg _))).mp
    calc
      ‖T ξ‖ ^ 2 ≤ (1 + (r : ℝ) * W ^ 2) * ‖ξ‖ ^ 2 := hsq
      _ = (Real.sqrt (1 + (r : ℝ) * W ^ 2) * ‖ξ‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt]
        positivity
  exact hroot

/-- Full entry places the non-amplitude environment in the canonical
Hilbert--Schmidt good event. -/
theorem fullEntryEvent_mem_initializationSourceInitialAmplitudeL2HilbertHSEvent
    {n r : ℕ} (hn : n ≠ 0) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (hW : 0 ≤ W) :
    nonAmplitudeEnvironmentTuple n r z ∈
      initializationSourceInitialAmplitudeL2HilbertHSEvent n r
        (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) := by
  change euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)) ≤
    Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)
  apply euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_card_of_forall_norm_le _
    (by positivity)
  intro ξ
  exact fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_le
    hn B A W H z hz ξ hW

/-- The complement of the canonical Hilbert--Schmidt event pulls back into
the complement of full entry, so its map charge can be paid by the existing
full-entry failure budget. -/
theorem measureReal_map_initializationSourceInitialAmplitudeL2HilbertHSEvent_compl_le_fullEntryEvent_compl
    {n r : ℕ} (hn : n ≠ 0) (B A W H : ℝ) (hW : 0 ≤ W) :
    (((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
        (initializationSourceInitialAmplitudeL2HilbertHSEvent n r
          (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)))ᶜ) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let E := initializationSourceInitialAmplitudeL2HilbertHSEvent n r
    (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ))
  have hX : Measurable X := by
    simpa only [X] using measurable_nonAmplitudeEnvironmentTuple_sourceHilbertTail n r
  have hE : MeasurableSet E := by
    simpa only [E] using
      measurableSet_initializationSourceInitialAmplitudeL2HilbertHSEvent n r
        (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ))
  have hsubset : X ⁻¹' Eᶜ ⊆ (fullEntryEvent n r B A W H)ᶜ := by
    intro z hz hzfull
    exact hz (fullEntryEvent_mem_initializationSourceInitialAmplitudeL2HilbertHSEvent
      hn B A W H z hzfull hW)
  have hmeasure : μ (X ⁻¹' Eᶜ) ≤ μ (fullEntryEvent n r B A W H)ᶜ :=
    measure_mono hsubset
  change (μ.map X Eᶜ).toReal ≤ (μ (fullEntryEvent n r B A W H)ᶜ).toReal
  rw [Measure.map_apply hX hE.compl]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hmeasure

end

end MMNNTrain
