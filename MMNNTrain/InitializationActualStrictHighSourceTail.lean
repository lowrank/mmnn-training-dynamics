import MMNNTrain.InitializationActualStrictComplementSourceFiberMarkovTail
import MMNNTrain.InitializationSourceHilbertJointMeasurability
import MMNNTrain.InitializationSourceOutputConditionalTail

/-!
The strict-high source tail from the full source and strict-complement tails.

The actual strict cutoff is an orthogonal splitting of the standardized
amplitude.  Therefore the high source field needs no separate concentration
argument: it is bounded by the ordinary source field plus the already handled
strict-complement field.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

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

end

end MMNNTrain
